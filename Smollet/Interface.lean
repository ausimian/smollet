import Smollet.Wire.ICMPv4
import Smollet.TCP.Dispatch
import Smollet.TCP.Isn

/-!
# The interface

smoltcp 0.14.0's `iface::Interface` for an IP medium with IPv4 and TCP
alone: the features `medium-ip`, `proto-ipv4`, `socket-tcp` and
`auto-icmp-echo-reply` (ADR 0001). It is the pure step the shell runs: an
arriving packet (`ingress`), a transmit opportunity (`egress`) or a user
call, each a function from the interface to a new one and the packets to
send.

## What smoltcp does here

- An arriving packet is dropped unless it is IPv4 with a valid header
  checksum, not a fragment, from a unicast or unspecified source, and for
  one of the interface's addresses, a broadcast address, or 224.0.0.1 (all
  systems, the one multicast group smoltcp joins without `multicast`).
- An ICMP echo request is answered. A request to a broadcast address is
  answered from the interface's first address; one to 224.0.0.1 is not.
  Other ICMP messages are ignored.
- A protocol other than ICMP and TCP is answered with an ICMP protocol
  unreachable message quoting at most 528 bytes of its payload, unless it
  came from or went to an address that is not unicast (RFC 1122 §3.2.2).
  Without `socket-udp`, that includes UDP.
- A TCP segment goes to the first socket that `accepts` it. Failing that, a
  segment that is not an RST is answered with one. smoltcp checks neither
  address for being unicast here, so a listener with no address accepts a
  SYN sent to a broadcast address.
- A packet longer than the IP MTU is dropped when sent, without telling
  the socket: smoltcp reports success when it cannot fragment.

## Where smollet departs from smoltcp

- **Listeners** (ADR 0004). smoltcp has one socket per connection, and a
  listening socket becomes the connection. Here a listener holds a
  template socket in LISTEN. A segment it accepts is processed by a fresh
  copy; if that copy reaches SYN-RECEIVED, it joins the socket set and the
  listener's queue, unless `backlog` connections are already queued, in
  which case the SYN is dropped silently, as Linux does. Otherwise the
  copy is discarded and its reply, if any, sent. Connections are offered
  segments before listeners, so a retransmitted SYN reaches its existing
  connection. A queued connection that falls back to LISTEN (an RST in
  SYN-RECEIVED) or closes before it is accepted is dropped.
- **Initial sequence numbers** come from RFC 6528's generator
  (`Smollet.TCP.isnFor`), where smoltcp draws them at random.
- **Ephemeral ports**, which smoltcp leaves to its caller, are chosen
  sequentially from 49152 to 65535, starting from `nextPort`, which the
  shell seeds at random.
- smoltcp's `any_ip` and routing table are not supported: the link is
  point to point (ADR 0001).
- **Changes** are recorded for the shell (ADR 0008), which smoltcp leaves
  to its caller: each step notes the sockets and listeners it may have
  changed, so the shell wakes only the calls waiting on them. The record
  errs towards too many: a socket is noted whenever a segment reaches it,
  a user call changes it, or `egress` sends from it or changes its state,
  and a listener whenever its queue or one of its queued connections
  changes.
- **Why a connection closed** is recorded in its slot (`Slot.closedBy`),
  so that the socket API can raise the error ADR 0007 gives: an RST
  (reset, or refused before the connection was synchronized) or the user
  timeout. smoltcp's socket forgets: all three leave it CLOSED.
- **Handles carry no generation**, as in smoltcp, but every slot and
  listener gets an id that is never reused, so the socket API can tell a
  handle whose slot was dropped and filled again.
- **Reserved listeners** hold a server's endpoint and options before it
  listens (`reserveListener`, `startListening`).
-/

namespace Smollet

open Smollet.Wire Smollet.TCP
open Std.Net (IPv4Addr)

/-! ## Address classes -/

/-- The address with the given bits, first octet most significant. -/
def addrOfBits (u : UInt32) : IPv4Addr :=
  ⟨#v[(u >>> 24).toUInt8, (u >>> 16).toUInt8, (u >>> 8).toUInt8, u.toUInt8]⟩

/-- `255.255.255.255`. -/
def isBroadcast (a : IPv4Addr) : Bool := addrBits a == 0xFFFFFFFF

/-- `224.0.0.0/4`. -/
def isMulticast (a : IPv4Addr) : Bool := addrBits a >>> 28 == 0xE

/-- smoltcp's `x_is_unicast`: neither broadcast, multicast nor unspecified. -/
def isUnicast (a : IPv4Addr) : Bool := !(isBroadcast a || isMulticast a || isUnspecified a)

/-- `224.0.0.1`, the all-systems group. -/
def allSystems : IPv4Addr := ⟨#v[224, 0, 0, 1]⟩

/-- The subnet's broadcast address: smoltcp's `Ipv4Cidr::broadcast`, which
has none for a /31 or /32. -/
def TCP.Cidr.broadcast (c : Cidr) : Option IPv4Addr :=
  if c.prefixLen ≥ 31 then none
  else
    let host : UInt32 := 0xFFFFFFFF >>> c.prefixLen.toUInt32
    some (addrOfBits (addrBits c.address ||| host))

/-! ## Packets -/

/-- What an IPv4 packet carries. -/
inductive IpPayload where
  | icmpv4 (r : Icmpv4Repr)
  | tcp (r : TcpRepr)
  deriving Inhabited

instance : BEq IpPayload where
  beq
    | .icmpv4 a, .icmpv4 b => a == b
    | .tcp a, .tcp b => a == b
    | _, _ => false

/-- An IPv4 packet to send: smoltcp's `iface::Packet`. -/
structure IpPacket where
  header : Ipv4Repr
  payload : IpPayload
  deriving Inhabited, BEq

namespace IpPacket

/-- An ICMP message from `src` to `dst`. -/
def icmpv4 (src dst : IPv4Addr) (r : Icmpv4Repr) : IpPacket :=
  { header := { src, dst, protocol := .icmp, payloadLen := r.bufferLen, hopLimit := 64 },
    payload := .icmpv4 r }

/-- A TCP segment the engine built. -/
def ofTcp (p : TCP.Packet) : IpPacket :=
  { header := { src := p.src, dst := p.dst, protocol := .tcp,
                payloadLen := p.segment.headerLen + p.segment.payload.size,
                hopLimit := p.hopLimit },
    payload := .tcp p.segment }

/-- The packet's length on the wire. -/
def bufferLen (p : IpPacket) : Nat := Ipv4Repr.headerLen + p.header.payloadLen

/-- The packet's bytes. -/
def emit (p : IpPacket) : ByteArray :=
  p.header.emit <| match p.payload with
    | .icmpv4 r => r.emit
    | .tcp r => r.emit p.header.src p.header.dst

end IpPacket

/-! ## The interface's state -/

/-- A connection in the socket set. -/
structure SocketHandle where
  idx : Nat
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- A listener. -/
structure ListenerHandle where
  idx : Nat
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- Why a connection closed, when neither the user nor an orderly close
closed it. smoltcp does not record this: the interface tells it from the
transitions it sees (ADR 0007). -/
inductive CloseReason where
  /-- An RST arrived in a synchronized state. -/
  | reset
  /-- An RST arrived in SYN-SENT, or in SYN-RECEIVED reached from
  SYN-SENT (RFC 9293 §3.10.7.4): the peer refused the connection. -/
  | refused
  /-- The user timeout expired. -/
  | timedOut
  deriving DecidableEq, Repr, Inhabited

/-- A slot of the socket set. -/
structure Slot where
  socket : Socket
  /-- The user has let go of the socket: drop it once it is closed. -/
  released : Bool := false
  /-- Unique among the slots the interface has made, so that a handle kept
  after its slot was dropped and reused can be told from the new one's. -/
  id : Nat := 0
  /-- Why the connection closed, if an RST or the user timeout closed it. -/
  closedBy : Option CloseReason := none
  /-- The local endpoint the user bound before connecting. -/
  bound : ListenEndpoint := {}
  /-- The socket has connected, or been accepted, since it was made: a
  closed socket that never was has no connection to report on. -/
  opened : Bool := false
  /-- The socket API has raised the error `closedBy` gives. Linux raises it
  once, then reports the connection as gone. -/
  errorReported : Bool := false
  deriving Inhabited

/-- A listener: a template socket in LISTEN, and the connections it has
made that are not yet accepted, oldest first. A listener whose template is
not listening is reserved: it holds a server's endpoint and options until
`startListening`, and accepts nothing. -/
structure Listener where
  template : Socket
  backlog : Nat
  queue : Array SocketHandle := #[]
  /-- Unique among the listeners the interface has made, as `Slot.id`. -/
  id : Nat := 0
  deriving Inhabited

/-- Why a user call on the interface failed. -/
inductive Error where
  /-- An address or port is unspecified where one is needed, or the
  interface has no address. -/
  | unaddressable
  /-- The socket is not in a state that allows the call. -/
  | invalidState
  /-- The endpoint or connection is already in use. -/
  | addressInUse
  /-- No ephemeral port is free. -/
  | noFreePort
  deriving DecidableEq, Repr, Inhabited

/-- The first ephemeral port, as IANA assigns them. -/
def ephemeralFirst : UInt16 := 49152

structure Interface where
  /-- The interface's addresses, in order. -/
  addresses : List Cidr
  ipMtu : Nat := 1500
  isnSecret : IsnSecret := default
  /-- The socket set. A handle is an index; a closed slot is `none` and is
  reused, as in smoltcp's `SocketSet`. -/
  sockets : Array (Option Slot) := #[]
  listeners : Array (Option Listener) := #[]
  /-- Where the search for an ephemeral port starts. -/
  nextPort : UInt16 := ephemeralFirst
  /-- The sockets changed since the shell last took the changes. -/
  changedSockets : Array SocketHandle := #[]
  /-- The listeners changed since the shell last took the changes. -/
  changedListeners : Array ListenerHandle := #[]
  /-- The next `Slot.id` or `Listener.id`. -/
  nextId : Nat := 1
  deriving Inhabited

namespace Interface

/-- The context of a step at `now`. -/
def context (i : Interface) (now : Instant) (isn : SeqNum := ⟨0⟩) : Context :=
  { now, ipMtu := i.ipMtu, addresses := i.addresses, isn,
    tsval := (now.micros / 1000).toUInt32 }

/-- smoltcp's `has_ip_addr`. -/
def hasIpAddr (i : Interface) (a : IPv4Addr) : Bool := i.addresses.any (·.address == a)

/-- smoltcp's `is_broadcast_v4`: the limited broadcast address, or one of
the interface's subnet broadcast addresses. -/
def isBroadcastV4 (i : Interface) (a : IPv4Addr) : Bool :=
  isBroadcast a || i.addresses.any (·.broadcast == some a)

/-- smoltcp's `is_unicast_v4`. -/
def isUnicastV4 (i : Interface) (a : IPv4Addr) : Bool := isUnicast a && !i.isBroadcastV4 a

/-- smoltcp's `has_multicast_group` without `multicast`. -/
def hasMulticastGroup (a : IPv4Addr) : Bool := a == allSystems

/-! ### Changes -/

/-- What the steps since the shell last asked may have changed. -/
structure Changes where
  sockets : Array SocketHandle := #[]
  listeners : Array ListenerHandle := #[]
  deriving Inhabited

/-- Note a change to a listener. -/
def markListener (i : Interface) (h : ListenerHandle) : Interface :=
  if i.changedListeners.contains h then i
  else { i with changedListeners := i.changedListeners.push h }

/-- Note a change to the socket at `idx`, and to any listener that has it
queued: a queued connection reaching ESTABLISHED, or closing, changes what
`accept` finds. -/
def markSocket (i : Interface) (idx : Nat) : Interface := Id.run do
  let mut i := if i.changedSockets.contains ⟨idx⟩ then i
    else { i with changedSockets := i.changedSockets.push ⟨idx⟩ }
  for k in [0:i.listeners.size] do
    if let some (some l) := i.listeners[k]? then
      if l.queue.contains ⟨idx⟩ then i := i.markListener ⟨k⟩
  return i

/-- Take the changes noted since the last call, clearing them. -/
def takeChanges (i : Interface) : Interface × Changes :=
  ({ i with changedSockets := #[], changedListeners := #[] },
   { sockets := i.changedSockets, listeners := i.changedListeners })

/-! ### The socket set

The shell's owner task holds the interface and updates it in place
(ADR 0008), so these take a slot out of the array before changing it: a
socket that is also referenced from the array would be copied, buffers and
all. -/

/-- The socket in a slot. -/
def socket? (i : Interface) (h : SocketHandle) : Option Socket :=
  match i.sockets[h.idx]? with
  | some (some slot) => some slot.socket
  | _ => none

/-- Apply `f` to the slot at `idx`, if there is one: `f` may empty it. -/
@[inline] def withSlot {α : Type} (i : Interface) (idx : Nat) (dflt : α)
    (f : Slot → Option Slot × α) : Interface × α :=
  if h : idx < i.sockets.size then
    let (slot, sockets) := i.sockets.swapAt idx none
    match slot with
    | some slot =>
      let (slot, a) := f slot
      ({ i with sockets := sockets.set! idx slot }, a)
    | none => ({ i with sockets := sockets.set! idx none }, dflt)
  else (i, dflt)

/-- Apply `f` to a socket, noting the change. -/
def modifySocket (i : Interface) (h : SocketHandle) (f : Socket → Socket) : Interface :=
  ((i.withSlot h.idx () fun slot => (some { slot with socket := f slot.socket }, ())).1).markSocket h.idx

/-- The slot behind a handle, if it is still the one with `id`. -/
def slot? (i : Interface) (h : SocketHandle) (id : Nat) : Option Slot :=
  match i.sockets[h.idx]? with
  | some (some slot) => if slot.id == id then some slot else none
  | _ => none

/-- The id of the slot behind a handle. -/
def slotId? (i : Interface) (h : SocketHandle) : Option Nat :=
  match i.sockets[h.idx]? with
  | some (some slot) => some slot.id
  | _ => none

/-- Add a socket to the first free slot, with a fresh id. -/
def addSocket (i : Interface) (s : Socket) : Interface × SocketHandle :=
  let slot : Slot := { socket := s, id := i.nextId }
  let i := { i with nextId := i.nextId + 1 }
  match i.sockets.findIdx? Option.isNone with
  | some idx => ({ i with sockets := i.sockets.set! idx (some slot) }, ⟨idx⟩)
  | none => ({ i with sockets := i.sockets.push (some slot) }, ⟨i.sockets.size⟩)

/-- Drop the slot at `idx` if its socket is finished with, and its entry in
any queue. It is finished with once it has closed and sent its last
segment, if the user has released it or it is still queued; or if it is a
connection a listener made that fell back to LISTEN. -/
def prune (i : Interface) (idx : Nat) : Interface :=
  match i.sockets[idx]? with
  | some (some slot) =>
    let s := slot.socket
    let queued := i.listeners.any fun
      | some l => l.queue.contains ⟨idx⟩
      | none => false
    let closed := s.state == .closed && s.tuple.isNone
    if s.state == .listen || (closed && (slot.released || queued)) then
      let i := i.markSocket idx
      { i with sockets := i.sockets.set! idx none,
               listeners := i.listeners.map (Option.map fun l =>
                 { l with queue := l.queue.filter (·.idx != idx) }) }
    else i
  | _ => i

/-- Let go of a socket: it is dropped once it has closed and sent its last
segment. Call `close` or `abort` on it first, or it stays open. -/
def release (i : Interface) (h : SocketHandle) : Interface :=
  ((i.withSlot h.idx () fun slot => (some { slot with released := true }, ())).1).prune h.idx

/-! ### Listeners -/

/-- Whether a socket or listener already uses the local port `port` on an
address that overlaps `addr`. -/
def portInUse (i : Interface) (addr : Option IPv4Addr) (port : UInt16) : Bool :=
  let overlaps (a : Option IPv4Addr) : Bool := match addr, a with
    | some x, some y => x == y
    | _, _ => true
  i.listeners.any (fun
    | some l => l.template.listenEndpoint.port == port && overlaps l.template.listenEndpoint.addr
    | none => false) ||
  i.sockets.any (fun
    | some slot => match slot.socket.tuple with
      | some t => t.localEp.port == port && overlaps (some t.localEp.addr)
      | none => false
    | none => false)

/-- Whether a listening listener other than `except` overlaps `ep`. Reserved
listeners do not count: as with `SO_REUSEADDR`, binding the same endpoint
twice succeeds and listening on it twice does not. -/
def listenerConflict (i : Interface) (ep : ListenEndpoint) (except : Option Nat := none) : Bool :=
  (List.range i.listeners.size).any fun k =>
    match i.listeners[k]? with
    | some (some l) =>
      except != some k && l.template.state == .listen &&
        l.template.listenEndpoint.port == ep.port &&
        (l.template.listenEndpoint.addr.isNone || ep.addr.isNone ||
          l.template.listenEndpoint.addr == ep.addr)
    | _ => false

/-- Add a listener to the first free place, with a fresh id. -/
def addListener (i : Interface) (l : Listener) : Interface × ListenerHandle :=
  let l := { l with id := i.nextId }
  let i := { i with nextId := i.nextId + 1 }
  match i.listeners.findIdx? Option.isNone with
  | some idx => ({ i with listeners := i.listeners.set! idx (some l) }, ⟨idx⟩)
  | none => ({ i with listeners := i.listeners.push (some l) }, ⟨i.listeners.size⟩)

/-- Start a listener: `template` must be listening. New connections are
copies of it, so its buffer sizes and options are theirs. -/
def listen (i : Interface) (template : Socket) (backlog : Nat) :
    Except Error (Interface × ListenerHandle) := do
  if template.state != .listen then throw .invalidState
  if i.listenerConflict template.listenEndpoint then throw .addressInUse
  return i.addListener { template, backlog }

/-- Reserve a listener for `template`, a closed socket, without listening:
`startListening` starts it. Its endpoint, once bound, is
`template.listenEndpoint`. -/
def reserveListener (i : Interface) (template : Socket) : Interface × ListenerHandle :=
  i.addListener { template, backlog := 0 }

/-- The listener behind a handle. -/
def listener? (i : Interface) (h : ListenerHandle) : Option Listener :=
  i.listeners[h.idx]?.join

/-- The listener behind a handle, if it is still the one with `id`. -/
def listenerWithId? (i : Interface) (h : ListenerHandle) (id : Nat) : Option Listener :=
  match i.listener? h with
  | some l => if l.id == id then some l else none
  | none => none

/-- Start a reserved listener listening on its template's endpoint, or
change the backlog of one already listening. -/
def startListening (i : Interface) (h : ListenerHandle) (backlog : Nat) : Except Error Interface := do
  let some l := i.listener? h | throw .invalidState
  let ep := l.template.listenEndpoint
  if ep.port == 0 then throw .unaddressable
  if l.template.state == .listen then
    return { i with listeners := i.listeners.set! h.idx (some { l with backlog }) }
  if i.listenerConflict ep (except := some h.idx) then throw .addressInUse
  match l.template.listen ep with
  | .ok t =>
    return { (i.markListener h) with
      listeners := i.listeners.set! h.idx (some { l with template := t, backlog }) }
  | .error _ => throw .invalidState

/-- Stop a listener, aborting the connections it has queued. -/
def unlisten (i : Interface) (h : ListenerHandle) : Interface := Id.run do
  let some l := i.listener? h | return i
  let mut i := { (i.markListener h) with listeners := i.listeners.set! h.idx none }
  for c in l.queue do
    i := (i.modifySocket c Socket.abort).release c
  return i

/-- Change a listener's template, for options that apply to every
connection it makes. -/
def modifyTemplate (i : Interface) (h : ListenerHandle) (f : Socket → Socket) : Interface :=
  { i with listeners := i.listeners.modify h.idx (Option.map fun l => { l with template := f l.template }) }

/-- Take the oldest queued connection that is past SYN-RECEIVED. -/
def accept (i : Interface) (h : ListenerHandle) : Interface × Option SocketHandle :=
  match i.listener? h with
  | none => (i, none)
  | some l =>
    let ready (c : SocketHandle) : Bool := match i.socket? c with
      | some s => s.state != .synReceived
      | none => false
    match l.queue.findIdx? ready with
    | none => (i, none)
    | some k =>
      ({ i with listeners := i.listeners.set! h.idx (some { l with queue := l.queue.eraseIdx! k }) },
       some l.queue[k]!)

/-! ### Connecting -/

/-- An ephemeral port that no socket or listener uses on `addr`, or on any
address when `addr` is `none`. -/
def ephemeralPortOn (i : Interface) (addr : Option IPv4Addr) : Option (Interface × UInt16) := Id.run do
  let count := (65535 - ephemeralFirst.toNat) + 1
  let start := if i.nextPort < ephemeralFirst then ephemeralFirst else i.nextPort
  for k in [0:count] do
    let p := (ephemeralFirst.toNat + (start.toNat - ephemeralFirst.toNat + k) % count).toUInt16
    if !i.portInUse addr p then
      let next := if p == 65535 then ephemeralFirst else p + 1
      return some ({ i with nextPort := next }, p)
  return none

/-- An ephemeral port for `addr` that no socket or listener uses. -/
def ephemeralPort (i : Interface) (addr : IPv4Addr) : Option (Interface × UInt16) :=
  i.ephemeralPortOn (some addr)

/-- Start `s`, a closed socket, connecting to `remote`, giving it back in
SYN-SENT without adding it to the socket set. An unspecified local address
is chosen as smoltcp does, and a zero local port is an ephemeral one. -/
def connectSocket (i : Interface) (now : Instant) (s : Socket) (remote : Endpoint)
    (localEp : ListenEndpoint := {}) : Except Error (Interface × Socket) := do
  if remote.port == 0 || isUnspecified remote.addr then throw .unaddressable
  let cx := i.context now
  let addr ← match localEp.addr with
    | some a => if isUnspecified a then pure (cx.sourceAddress remote.addr) else pure (some a)
    | none => pure (cx.sourceAddress remote.addr)
  let some addr := addr | throw .unaddressable
  let (i, port) ← if localEp.port != 0 then pure (i, localEp.port)
    else match i.ephemeralPort addr with
      | some r => pure r
      | none => throw .noFreePort
  let tuple : Tuple := { localEp := { addr, port }, remoteEp := remote }
  if i.sockets.any (fun
      | some slot => slot.socket.tuple == some tuple
      | none => false) then
    throw .addressInUse
  let cx := i.context now (isnFor i.isnSecret now tuple.localEp remote)
  match s.connect cx remote { addr := some addr, port } with
  | .ok s => return (i, s)
  | .error .invalidState => throw .invalidState
  | .error .unaddressable => throw .unaddressable

/-- Open a connection from `s`, a closed socket, to `remote`, adding it to
the socket set. -/
def connect (i : Interface) (now : Instant) (s : Socket) (remote : Endpoint)
    (localEp : ListenEndpoint := {}) : Except Error (Interface × SocketHandle) := do
  let (i, s) ← i.connectSocket now s remote localEp
  return i.addSocket s

/-- Open a connection to `remote` from the closed socket already in the
slot `h`, from the endpoint the slot is bound to. -/
def connectAt (i : Interface) (now : Instant) (h : SocketHandle) (remote : Endpoint) :
    Except Error Interface := do
  let some slot := i.sockets[h.idx]?.join | throw .invalidState
  let (i, s) ← i.connectSocket now slot.socket remote slot.bound
  let slot := { slot with socket := s, opened := true, closedBy := none, errorReported := false }
  return ({ i with sockets := i.sockets.set! h.idx (some slot) }).markSocket h.idx

/-! ### Arriving packets -/

/-- How much of a packet an ICMP error quotes: smoltcp's
`icmp_reply_payload_len`, to fit IPv4's minimum MTU of 576. -/
def icmpReplyPayloadLen (len : Nat) : Nat := min len (576 - 2 * Ipv4Repr.headerLen - 8)

/-- smoltcp's `icmpv4_reply`: answer a packet `ip` with `r`. -/
def icmpv4Reply (i : Interface) (ip : Ipv4Repr) (r : Icmpv4Repr) : Option IpPacket :=
  if !i.isUnicastV4 ip.src then none
  else if i.isUnicastV4 ip.dst then some (IpPacket.icmpv4 ip.dst ip.src r)
  else if i.isBroadcastV4 ip.dst then
    match r with
    | .echoReply .. => i.addresses.head?.map fun c => IpPacket.icmpv4 c.address ip.src r
    | _ => none
  else none

/-- smoltcp's `process_icmpv4`. -/
def processIcmpv4 (i : Interface) (ip : Ipv4Repr) (payload : ByteArray) : Option IpPacket :=
  match Icmpv4Repr.parse payload with
  | .ok (.echoRequest ident seqNo data) => i.icmpv4Reply ip (.echoReply ident seqNo data)
  | _ => none

/-- Whether processing `repr` took a connection from `before` to `after`
by an RST, and why. An RST in LISTEN is ignored, and one in SYN-RECEIVED
reached from LISTEN goes back to LISTEN; neither closes anything. One in
TIME-WAIT ends a connection that has already closed in both directions
(RFC 1337 asks to ignore it, smoltcp does not), so it is not a reset.

It takes the state before, not the socket: keeping the socket alive across
`process` would share its buffers, and `process` would copy them. -/
def closedByRst (before : State) (after : Socket) (repr : TcpRepr) : Option CloseReason :=
  if repr.control != .rst || after.state != .closed then none
  else match before with
    | .closed | .listen | .timeWait => none
    | .synSent => some .refused
    | .synReceived => some .refused
    | _ => some .reset

/-- Whether `prepare` closed a connection because the user timeout expired.
It is the one way `prepare` moves a connection to CLOSED keeping its
tuple, to send the RST; the end of TIME-WAIT and a lost local address
forget the tuple, and an abort is already CLOSED beforehand. -/
def closedByTimeout (before : State) (after : Socket) : Option CloseReason :=
  match before with
  | .closed | .listen | .timeWait => none
  | _ => if after.state == .closed && after.tuple.isSome then some .timedOut else none

/-- smoltcp's `process_tcp`, with the listeners of ADR 0004. -/
def processTcp (i : Interface) (now : Instant) (ip : Ipv4Repr) (payload : ByteArray) :
    Interface × Option IpPacket := Id.run do
  let (src, dst) := (ip.src, ip.dst)
  -- RFC 1122 §3.2.1.3: never from or to the unspecified address.
  if isUnspecified src || isUnspecified dst then return (i, none)
  let .ok repr := TcpRepr.parse src dst payload | return (i, none)
  let localEp : Endpoint := { addr := dst, port := repr.dstPort }
  let remoteEp : Endpoint := { addr := src, port := repr.srcPort }
  -- Connections first.
  let idx? := i.sockets.findIdx? fun
    | some slot => slot.socket.accepts src dst repr
    | none => false
  if let some idx := idx? then
    let (i, reply) := i.withSlot idx none fun slot =>
      let s := slot.socket
      let isn := if s.state == .listen then isnFor i.isnSecret now localEp remoteEp else ⟨0⟩
      let before := s.state
      let (s, reply) := s.process (i.context now isn) src dst repr
      (some { slot with socket := s, closedBy := (closedByRst before s repr).or slot.closedBy }, reply)
    return ((i.markSocket idx).prune idx, reply.map IpPacket.ofTcp)
  -- Then listeners, each answering with a fresh copy of its template.
  let lidx? := i.listeners.findIdx? fun
    | some l => l.template.accepts src dst repr
    | none => false
  if let some lidx := lidx? then
    let some l := i.listener? ⟨lidx⟩ | return (i, none)
    let cx := i.context now (isnFor i.isnSecret now localEp remoteEp)
    let (s, reply) := l.template.process cx src dst repr
    if s.state != .synReceived then return (i, reply.map IpPacket.ofTcp)
    -- A full backlog drops the SYN silently.
    if l.queue.size ≥ l.backlog then return (i, none)
    let (i, h) := i.addSocket s
    let i := { i with listeners := i.listeners.modify lidx (Option.map fun l =>
      { l with queue := l.queue.push h }) }
    return ((i.markListener ⟨lidx⟩).markSocket h.idx, reply.map IpPacket.ofTcp)
  -- Never answer an RST with an RST.
  if repr.control == .rst then return (i, none)
  return (i, some (IpPacket.ofTcp (Socket.rstReply src dst repr)))

/-- smoltcp's `process_ipv4`: handle an arriving IP packet, returning the
reply to send, if any. -/
def processIpv4 (i : Interface) (now : Instant) (frame : ByteArray) :
    Interface × Option IpPacket :=
  match Ipv4Repr.parse frame with
  | .error _ => (i, none)
  | .ok (ip, payload) =>
    if !i.isUnicastV4 ip.src && !isUnspecified ip.src then (i, none)
    else if !i.hasIpAddr ip.dst && !hasMulticastGroup ip.dst && !i.isBroadcastV4 ip.dst then
      (i, none)
    else if ip.protocol == .icmp then (i, i.processIcmpv4 ip payload)
    else if ip.protocol == .tcp then i.processTcp now ip payload
    else
      let n := icmpReplyPayloadLen payload.size
      (i, i.icmpv4Reply ip
        (.dstUnreachable DstUnreachable.protoUnreachable ip (payload.extract 0 n)))

/-- smoltcp's `dispatch_ip`, short of emitting: a packet longer than the IP
MTU is dropped, as smoltcp drops it without `proto-ipv4-fragmentation`. -/
def fits (i : Interface) (p : IpPacket) : Bool := p.bufferLen ≤ i.ipMtu

/-- Handle one arriving packet: smoltcp's `socket_ingress` on an IP medium.
Returns the reply to send, if any. -/
def ingress (i : Interface) (now : Instant) (frame : ByteArray) : Interface × Option IpPacket :=
  if frame.isEmpty then (i, none)
  else
    let (i, reply) := i.processIpv4 now frame
    (i, reply.filter i.fits)

/-! ### Sending -/

/-- One pass over the socket set, each socket sending at most one segment,
while `budget` lasts: smoltcp's `socket_egress`. A socket with a segment to
send when the budget is spent keeps the state `prepare` left it in, as
smoltcp's does when the device has no transmit buffer. Returns whether any
segment was sent and whether the budget ran out. -/
def egressPass (i : Interface) (now : Instant) (budget : Nat) (out : Array IpPacket) :
    Interface × Nat × Array IpPacket × Bool × Bool := Id.run do
  let cx := i.context now
  let mut i := i
  let mut budget := budget
  let mut out := out
  let mut sent := false
  for idx in [0:i.sockets.size] do
    let (i', r) := i.withSlot idx (none, false, false) fun slot =>
      let before := slot.socket.state
      let closedBy (s : Socket) := (closedByTimeout before s).or slot.closedBy
      match slot.socket.prepare cx with
      | (s, none) =>
        (some { slot with socket := s, closedBy := closedBy s }, (none, false, s.state != before))
      | (s, some p) =>
        if budget == 0 then
          (some { slot with socket := s, closedBy := closedBy s }, (none, true, s.state != before))
        else
          (some { slot with socket := s.afterSend cx p, closedBy := closedBy s },
            (some p.packet, false, true))
    let (r, changed) := ((r.1, r.2.1), r.2.2)
    i := if changed then i'.markSocket idx else i'
    i := i.prune idx
    match r with
    | (_, true) => return (i, budget, out, sent, true)
    | (some p, _) =>
      budget := budget - 1
      sent := true
      let p := IpPacket.ofTcp p
      if i.fits p then out := out.push p
    | (none, _) => pure ()
  return (i, budget, out, sent, false)

/-- Send what the sockets have to send, at most `budget` packets: smoltcp's
`poll_egress`, repeated until a pass sends nothing, as `poll` does. -/
def egress (i : Interface) (now : Instant) (budget : Nat := 1 <<< 30) :
    Interface × Array IpPacket := Id.run do
  let mut i := i
  let mut budget := budget
  let mut out := #[]
  -- Each pass that sends spends budget, so `budget + 1` passes suffice.
  for _ in [0:budget + 1] do
    let (i', budget', out', sent, exhausted) := i.egressPass now budget out
    i := i'
    budget := budget'
    out := out'
    if !sent || exhausted then break
  return (i, out)

/-- When `egress` next has work: smoltcp's `poll_at`, with `none` for only
when something arrives or the user acts. -/
def pollAt (i : Interface) (now : Instant) : Option Instant :=
  let cx := i.context now
  i.sockets.foldl (init := none) fun acc slot =>
    match slot with
    | none => acc
    | some slot =>
      let t := match slot.socket.pollAt cx with
        | .ingress => none
        | .time t => some t
        | .now => some ⟨0⟩
      match acc, t with
      | some a, some b => some (if b.micros < a.micros then b else a)
      | a, none => a
      | none, b => b

end Interface

end Smollet
