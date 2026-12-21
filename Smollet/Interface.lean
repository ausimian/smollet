import Smollet.Wire.ICMPv4
import Smollet.Wire.ICMPv6
import Smollet.Wire.IPv6ExtHeader
import Smollet.Wire.IPv6HopByHop
import Smollet.TCP.Dispatch
import Smollet.TCP.Isn
import Std.Data.HashMap
import Std.Data.TreeSet
import Smollet.TCP.Idle

/-!
# The interface

smoltcp 0.14.0's `iface::Interface` for an IP medium with IPv4, IPv6 and
TCP alone: the features `medium-ip`, `proto-ipv4`, `proto-ipv6`,
`socket-tcp` and `auto-icmp-echo-reply` (ADR 0001, ADR 0012). It is the
pure step the shell runs: an arriving packet (`ingress`), a transmit
opportunity (`egress`) or a user call, each a function from the interface
to a new one and the packets to send.

## What smoltcp does here

An arriving packet is IPv4 or IPv6 as its first four bits say, and is
dropped if they say neither.

Over IPv4:

- A packet is dropped unless it has a valid header checksum, is not a
  fragment, comes from a unicast or unspecified source, and is for one of
  the interface's addresses, a broadcast address, or 224.0.0.1 (all
  systems, the one multicast group smoltcp joins without `multicast`).
  smollet also drops one from or to 127/8 on a link that is not a
  loopback link (#78).
- An ICMP echo request is answered. A request to a broadcast address is
  answered from the interface's first IPv4 address; one to 224.0.0.1 is
  not. Other ICMP messages are ignored.
- A protocol other than ICMP and TCP is answered with an ICMP protocol
  unreachable message quoting at most 528 bytes of its payload, unless it
  came from or went to an address that is not unicast (RFC 1122 §3.2.2).
  Without `socket-udp`, that includes UDP.

Over IPv6 (`processIpv6`):

- A packet is dropped unless its header is valid and its source unicast.
  smollet also drops one from or to `::1` on a link that is not a loopback
  link, and one to `::1` it does not hold or that does not come from its
  own address on one (`loopbackAllowed`, ADR 0015).
- A hop-by-hop header is processed next (`processHopByHop`), before the
  destination is looked at, so a packet for another host can still draw a
  parameter problem.
- Then the packet is dropped unless it is for one of the interface's
  addresses, `ff02::1` (all nodes), the solicited-node group of one of
  them (`hasSolicitedNode`), or `::1`; smollet takes `::1` only as one of
  its addresses (#59). smoltcp takes any address with the same last 16
  bits as one of them for its solicited-node group; smollet compares the
  whole group, as RFC 4291 defines it (#48).
- An ICMPv6 echo request is answered, even one to a multicast group.
  Neighbour discovery and MLD are ignored, as on any IP medium without
  `multicast`, and so is every other message (`processIcmpv6`).
- Any other next header, UDP and the fragment and routing headers
  included, is answered with a parameter problem (unrecognised next
  header), whatever the destination (`processNextHeader`). smollet sends
  none for a multicast destination, as RFC 4443 §2.4 (e.3) asks (#50).
- An ICMPv6 reply goes from the packet's destination, or, if that is not
  unicast, from the address `get_source_address_ipv6` chooses for its
  source (`icmpv6Reply`). smollet answers from the destination only if it
  is the interface's own, as RFC 4443 §2.2 asks, so a hop-by-hop error for
  another host's packet comes from the interface's address, not that
  host's (#50).
- An error quotes as much of the packet as fits IPv6's minimum MTU of
  1280. smoltcp points every parameter problem at byte 40, the end of the
  IPv6 header, and leaves a hop-by-hop header out of the quote before an
  unrecognised next header; smollet points at the offending octet, as RFC
  8200 §4 and §4.2 ask, and quotes the packet from its IPv6 header on
  (#50).

Over both:

- A TCP segment goes to the first socket that `accepts` it. Failing that, a
  segment that is not an RST is answered with one. smoltcp checks neither
  address for being unicast here, so a listener with no address accepts a
  SYN sent to a broadcast or multicast address.
- A packet longer than the IP MTU is dropped when sent, without telling
  the socket: smoltcp reports success when it can fragment neither family.
  smollet likewise drops an IPv6 packet from or to `::1` on a link that is
  not a loopback link (`sendable`, ADR 0015).
- A segment is sent in an IPv6 packet with the socket's hop limit, 64 by
  default, and a flow label of 0, as in smoltcp.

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
- **The link's kind** (ADR 0015). The interface knows whether its link is
  a loopback link (`loopbackLink`), which smoltcp's does not, so that it
  keeps `::1` off any other link, as RFC 4291 §2.5.3 asks.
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
- **Socket families** (ADR 0012). smoltcp's listen endpoint with no
  address accepts SYNs of both families, and so does a listener's
  template. The socket API's servers are dual-stack, as Lean's own
  sockets are, so a listener records the server's family
  (`Listener.family`): one with no address on `0.0.0.0` or
  `[::ffff:0.0.0.0]` is offered IPv4 segments alone, and one on `[::]`
  both. Two listening listeners on one port conflict when the addresses
  they take overlap (`listenerConflict`), as on Linux: `[::]` holds its
  port on every address of both families. A slot records its socket's
  family (`Slot.family`) for the socket API, which reports an IPv6
  socket's IPv4 addresses IPv4-mapped; the interface does not look at it.
-/

namespace Smollet

open Smollet.Wire Smollet.TCP
open Std.Net (IPAddr IPv4Addr IPv6Addr)

/-! ## Address classes -/

/-- `224.0.0.1`, the all-systems group. -/
def allSystems : IPv4Addr := ⟨#v[224, 0, 0, 1]⟩

/-- `ff02::1`, the link-local all-nodes group: smoltcp's
`IPV6_LINK_LOCAL_ALL_NODES`. -/
def allNodes : IPv6Addr := IPv6Addr.ofParts 0xff02 0 0 0 0 0 0 1

/-- IPv6's minimum MTU, smoltcp's `IPV6_MIN_MTU`. -/
def ipv6MinMtu : Nat := 1280

/-- The subnet's broadcast address: smoltcp's `Ipv4Cidr::broadcast`, which
has none for a /31 or /32. An IPv6 subnet has none. -/
def TCP.Cidr.broadcast (c : Cidr) : Option IPv4Addr :=
  match c.address with
  | .v4 a =>
    if c.prefixLen ≥ 31 then none
    else
      let host : UInt32 := 0xFFFFFFFF >>> c.prefixLen.toUInt32
      some (addrOfBits (addrBits a ||| host))
  | .v6 _ => none

/-! ## Packets -/

/-- What an IPv4 packet carries. -/
inductive Ipv4Payload where
  | icmpv4 (r : Icmpv4Repr)
  | tcp (r : TcpRepr)
  deriving BEq, Inhabited

/-- What an IPv6 packet carries. smollet sends no extension headers. -/
inductive Ipv6Payload where
  | icmpv6 (r : Icmpv6Repr)
  | tcp (r : TcpRepr)
  deriving BEq, Inhabited

/-- A packet to send: smoltcp's `iface::Packet`. smoltcp has one payload
type for both families, and reaches `unreachable!()` if an ICMP message
is put in a packet of the other family; here each family has its own, so
no such packet can be made. The bytes are the same. -/
inductive IpPacket where
  | ipv4 (header : Ipv4Repr) (payload : Ipv4Payload)
  | ipv6 (header : Ipv6Repr) (payload : Ipv6Payload)
  deriving BEq, Inhabited

namespace IpPacket

/-- An ICMP message from `src` to `dst`. -/
def icmpv4 (src dst : IPv4Addr) (r : Icmpv4Repr) : IpPacket :=
  .ipv4 { src, dst, protocol := .icmp, payloadLen := r.bufferLen, hopLimit := 64 } (.icmpv4 r)

/-- An ICMPv6 message from `src` to `dst`, with smoltcp's hop limit of 64. -/
def icmpv6 (src dst : IPv6Addr) (r : Icmpv6Repr) : IpPacket :=
  .ipv6 { src, dst, nextHeader := .icmpv6, payloadLen := r.bufferLen, hopLimit := 64 } (.icmpv6 r)

/-- A TCP segment the engine built, in a packet of its addresses' family,
with the socket's hop limit. `connect` and `accepts` keep a connection's
addresses in one family, so a segment between two families, which
smoltcp's `IpRepr::new` would panic on, is never built; it is dropped. -/
def ofTcp (p : TCP.Packet) : Option IpPacket :=
  let payloadLen := p.segment.headerLen + p.segment.payload.size
  match p.src, p.dst with
  | .v4 src, .v4 dst =>
    some (.ipv4 { src, dst, protocol := .tcp, payloadLen, hopLimit := p.hopLimit } (.tcp p.segment))
  | .v6 src, .v6 dst =>
    some (.ipv6 { src, dst, nextHeader := .tcp, payloadLen, hopLimit := p.hopLimit } (.tcp p.segment))
  | _, _ => none

/-- The packet's length on the wire. -/
def bufferLen : IpPacket → Nat
  | .ipv4 h _ => Ipv4Repr.headerLen + h.payloadLen
  | .ipv6 h _ => Ipv6Repr.headerLen + h.payloadLen

/-- The packet's bytes. -/
def emit : IpPacket → ByteArray
  | .ipv4 h p => h.emit <| match p with
    | .icmpv4 r => r.emit
    | .tcp r => r.emit (.v4 h.src) (.v4 h.dst)
  | .ipv6 h p => h.emit <| match p with
    | .icmpv6 r => r.emit h.src h.dst
    | .tcp r => r.emit (.v6 h.src) (.v6 h.dst)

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

/-- A socket's family in the socket API (ADR 0012), which the engine has
no notion of: a connection's family is its addresses', and a listen
endpoint with no address takes both. An IPv6 socket reports IPv4
addresses IPv4-mapped (`::ffff:a.b.c.d`); the engine and the wire carry
the IPv4 address. -/
inductive SocketFamily where
  /-- An IPv4 socket: IPv4 connections, with IPv4 names. -/
  | ipv4
  /-- An IPv6 socket bound to an IPv4-mapped address, `[::ffff:0.0.0.0]`
  included: IPv4 connections alone. -/
  | ipv4Mapped
  /-- Any other IPv6 socket. Unbound or on `[::]` it takes connections of
  both families, IPv4 ones through IPv4-mapped addresses; on an address,
  that address's. -/
  | ipv6
  deriving DecidableEq, Repr, Inhabited

/-- Whether a listener with no address takes IPv6 segments: all but a
server on `0.0.0.0` or `[::ffff:0.0.0.0]`, or listening unbound, which
take IPv4 alone. `none`, a listener made without the socket API, takes
both, as smoltcp's listen endpoint does. -/
def SocketFamily.takesIpv6 : Option SocketFamily → Bool
  | some .ipv4 | some .ipv4Mapped => false
  | some .ipv6 | none => true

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
  /-- The socket's family in the socket API, from its first bind or
  connect or from the server that accepted it: `none` before then. The
  interface does not look at it. -/
  family : Option SocketFamily := none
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
  /-- The server's family in the socket API, once it is bound or
  listening. With no address, a listener takes IPv6 segments only if
  `SocketFamily.takesIpv6` says so; with one, it takes that address's. -/
  family : Option SocketFamily := none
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
  /-- The local address given cannot reach the remote one: `::1`, for an
  address that is neither `::1` nor the interface's own (ADR 0016). -/
  | hostUnreachable
  deriving DecidableEq, Repr, Inhabited

/-- What the interface indexes a slot by, to find the socket for an
arriving segment (#64): the socket's four-tuple, or none for an empty slot
or a closed socket without one, which take no segment (`empty`). A socket that is
open without a tuple, in LISTEN, is kept apart: it may take a segment for
any tuple. -/
inductive SlotKey where
  | empty
  | tuple (t : Tuple)
  | untupled
  deriving DecidableEq, Inhabited

/-- The key of a slot holding `slot`, or of an empty one. -/
def SlotKey.of : Option Slot → SlotKey
  | some slot => match slot.socket.tuple with
    | some t => .tuple t
    | none => if slot.socket.state == .closed then .empty else .untupled
  | none => .empty

/-- The order of the timer schedule: by instant, then by slot. -/
def timerOrder (a b : UInt64 × Nat) : Ordering := (compare a.1 b.1).then (compare a.2 b.2)

/-- The slots due at an instant, as pairs of the instant's microseconds and
the slot, earliest first. -/
abbrev Timers := Std.TreeSet (UInt64 × Nat) timerOrder

/-- The first ephemeral port, as IANA assigns them. -/
def ephemeralFirst : UInt16 := 49152

structure Interface where
  /-- The interface's addresses, in order. Fixed once the interface holds
  sockets: each slot's `wake` depends on them, and is recomputed only when
  the slot is written. -/
  addresses : List Cidr
  /-- The IP MTU. Fixed once the interface holds sockets, as `addresses`
  is. -/
  ipMtu : Nat := 1500
  /-- The interface's link is a loopback link (`Link.isLoopback`), the only
  link that carries `::1` (ADR 0015). smoltcp's interface does not know
  what its link is. -/
  loopbackLink : Bool := false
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
  /-- The slots holding a socket with each four-tuple, so that an arriving
  segment's socket is found without a walk of the socket set (#64). A tuple
  is usually one slot's, but an aborted connection keeps its tuple until
  its RST has gone, and a listener may make another with the same one. -/
  connections : Std.HashMap Tuple (Array Nat) := {}
  /-- The slots holding a socket that is open without a tuple, in order: a
  socket in LISTEN, which no slot of the socket set normally holds. -/
  untupled : Array Nat := #[]
  /-- What `connections` and `untupled` hold each slot under, `SlotKey.empty`
  past its end. -/
  slotKeys : Array SlotKey := #[]
  /-- When each slot's socket next needs egress, as `wake` gave it when the
  slot was last written: the ready set (#62). `ingress` past its end. -/
  wakes : Array PollAt := #[]
  /-- The slots whose `wakes` is `now`, in slot order. -/
  dueNow : Std.TreeSet Nat := {}
  /-- The slots whose `wakes` is an instant, earliest first. -/
  timers : Timers := {}
  deriving Inhabited

namespace Interface

/-- The context of a step at `now`. -/
def context (i : Interface) (now : Instant) (isn : SeqNum := ⟨0⟩) : Context :=
  { now, ipMtu := i.ipMtu, addresses := i.addresses, isn,
    tsval := (now.micros / 1000).toUInt32 }

/-- smoltcp's `has_ip_addr`: `Context.hasIpAddr` of the interface's
addresses. -/
def hasIpAddr (i : Interface) (a : IPAddr) : Bool := (i.context ⟨0⟩).hasIpAddr a

/-- smoltcp's `is_broadcast_v4`: the limited broadcast address, or one of
the interface's subnet broadcast addresses. -/
def isBroadcastV4 (i : Interface) (a : IPv4Addr) : Bool :=
  isBroadcast a || i.addresses.any (·.broadcast == some a)

/-- smoltcp's `is_unicast_v4`. -/
def isUnicastV4 (i : Interface) (a : IPv4Addr) : Bool := isUnicast (.v4 a) && !i.isBroadcastV4 a

/-- smoltcp's `has_multicast_group` without `multicast`, for IPv4. -/
def hasMulticastGroup (a : IPv4Addr) : Bool := a == allSystems

/-- smoltcp's `has_solicited_node`: whether `a` is the solicited-node group
(RFC 4291 §2.7.1, `solicitedNode`) of one of the interface's IPv6
addresses other than `::1`.

smoltcp 0.14.0 compares only the last 16 bits of `a` with those of each
address, and checks neither the third-last byte nor the group's prefix, so
it takes any destination with the same last 16 bits, unicast included,
for one of its own (#48, smoltcp-rs/smoltcp#1254). This compares the whole
group, as RFC 4291 §2.8 has a host recognise only the solicited-node
groups of its own addresses. -/
def hasSolicitedNode (i : Interface) (a : IPv6Addr) : Bool :=
  i.addresses.any fun c => match c.address with
    | .v6 x => x != ipv6Loopback && a == solicitedNode x
    | .v4 _ => false

/-- smoltcp's `has_multicast_group` without `multicast`, for IPv6: `ff02::1`
or the solicited-node group of one of the interface's addresses
(`hasSolicitedNode`). -/
def hasMulticastGroupV6 (i : Interface) (a : IPv6Addr) : Bool := a == allNodes || i.hasSolicitedNode a

/-- smoltcp's `get_source_address_ipv6`, as `Context.sourceAddress` makes it
for `connect`: `::1` for `::1` if the interface holds it, and otherwise
RFC 6724's choice, or none if there is no candidate (#72).

smoltcp answers `::1` when the interface has no IPv6 address, so an
interface with IPv4 addresses alone answered an ICMPv6 message sent to a
multicast group from `::1` (#60), and a connection it opened to an IPv6
address started from `::1`. -/
def sourceAddressV6 (i : Interface) (dst : IPv6Addr) : Option IPv6Addr :=
  match (i.context ⟨0⟩).sourceAddress (.v6 dst) with
  | some (.v6 a) => some a
  | _ => none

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
  for l in i.listeners, k in [0:i.listeners.size] do
    if l.any (·.queue.contains ⟨idx⟩) then i := i.markListener ⟨k⟩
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

/-- `a` with `x` at `idx`, first padded with `fill` if it is too short. -/
private def setPadded {α : Type} (a : Array α) (idx : Nat) (fill x : α) : Array α :=
  if idx < a.size then a.set! idx x else (a ++ Array.replicate (idx - a.size) fill).push x

/-- Index the slot at `idx` under `key`, its slot's `SlotKey.of`, in place
of what it was indexed under. -/
def reindex (i : Interface) (idx : Nat) (key : SlotKey) : Interface :=
  let old := i.slotKeys.getD idx .empty
  if old == key then i
  else
    let connections := match old with
      | .tuple t => i.connections.alter t fun ks =>
        (ks.map (·.filter (· != idx))).filter (!·.isEmpty)
      | _ => i.connections
    let connections := match key with
      | .tuple t => connections.alter t fun ks => some ((ks.getD #[]).push idx)
      | _ => connections
    let untupled := if old == .untupled then i.untupled.filter (· != idx) else i.untupled
    let untupled := if key == .untupled then (untupled.push idx).qsort (· < ·) else untupled
    { i with connections, untupled, slotKeys := setPadded i.slotKeys idx .empty key }

/-- When the socket in `slot` next needs egress: its `Socket.pollAt`, or
now if its local address is no longer the interface's, since `prepare`
then forgets the connection. Before then, `prepare` builds nothing and
changes nothing (`prepare_of_wake_after`), so egress need not ask it.
`Socket.pollAt` reads nothing of the context but the MTU, so this does not
depend on the time: it changes only when the slot does. -/
def wake (i : Interface) (slot : Option Slot) : PollAt :=
  match slot with
  | some slot =>
    match slot.socket.tuple with
    | some t => if !i.hasIpAddr t.localEp.addr then .now else slot.socket.pollAt (i.context ⟨0⟩)
    | none => slot.socket.pollAt (i.context ⟨0⟩)
  | none => .ingress

/-- Schedule the slot at `idx` for `wake`, its slot's `Interface.wake`, in
place of what it was scheduled for. -/
def reschedule (i : Interface) (idx : Nat) (wake : PollAt) : Interface :=
  let old := i.wakes.getD idx .ingress
  if old == wake then i
  else
    let (dueNow, timers) := match old with
      | .now => (i.dueNow.erase idx, i.timers)
      | .time t => (i.dueNow, i.timers.erase (t.micros, idx))
      | .ingress => (i.dueNow, i.timers)
    let (dueNow, timers) := match wake with
      | .now => (dueNow.insert idx, timers)
      | .time t => (dueNow, timers.insert (t.micros, idx))
      | .ingress => (dueNow, timers)
    { i with wakes := setPadded i.wakes idx .ingress wake, dueNow, timers }

/-- Record the slot at `idx` in the connection index under `key` and in
the ready set for `wake`, its slot's `SlotKey.of` and `wake`. Every write
to the socket set calls it. -/
def noteSlot (i : Interface) (idx : Nat) (key : SlotKey) (wake : PollAt) : Interface :=
  (i.reindex idx key).reschedule idx wake

/-- The slots due at `now`, in slot order: the ready set's slots whose wake
is now or an instant not after `now`. -/
def dueSlots (i : Interface) (now : Instant) : Array Nat := Id.run do
  let mut due := i.dueNow.toArray
  if i.timers.isEmpty then return due
  let mut late := false
  for (t, k) in i.timers do
    if t > now.micros then break
    due := due.push k
    late := true
  return if late then due.qsort (· < ·) else due

/-- Whether `connections`, `untupled` and `slotKeys` agree with the socket
set, each slot indexed under its key and nowhere else, and `wakes`,
`dueNow` and `timers` agree with each slot's `wake`. The tests check it
after every step (`PROOF_DEBT.md`). -/
def indexWellFormed (i : Interface) : Bool :=
  let keyAt (k : Nat) : SlotKey := i.slotKeys.getD k .empty
  let slotsAgree := (List.range (max i.sockets.size i.slotKeys.size)).all fun k =>
    keyAt k == SlotKey.of (i.sockets[k]?.join)
  let mapAgrees := i.connections.toList.all fun (t, ks) =>
    !ks.isEmpty && ks.all (keyAt · == .tuple t) && ks.toList.Nodup
  let mapCount := i.connections.fold (fun n _ ks => n + ks.size) 0
  let tupled := i.slotKeys.toList.countP fun | .tuple _ => true | _ => false
  let untupledAgrees := i.untupled.all (keyAt · == .untupled) &&
    i.untupled.toList.Pairwise (· < ·) &&
    i.untupled.size == i.slotKeys.toList.countP (· == .untupled)
  let wakeAt (k : Nat) : PollAt := i.wakes.getD k .ingress
  let wakesAgree := (List.range (max i.sockets.size i.wakes.size)).all fun k =>
    wakeAt k == i.wake (i.sockets[k]?.join)
  let dueAgrees := i.dueNow.toList.all (wakeAt · == .now) &&
    i.dueNow.size == i.wakes.toList.countP (· == .now)
  let timersAgree := i.timers.toList.all (fun (t, k) => wakeAt k == .time ⟨t⟩) &&
    i.timers.size == i.wakes.toList.countP fun | .time _ => true | _ => false
  slotsAgree && mapAgrees && mapCount == tupled && untupledAgrees && wakesAgree && dueAgrees &&
    timersAgree

/-- The slot at `idx`, if it holds a socket. -/
def slotAt? (i : Interface) (idx : Nat) : Option Slot := i.sockets[idx]?.join

/-- The socket in a slot. -/
def socket? (i : Interface) (h : SocketHandle) : Option Socket := (i.slotAt? h.idx).map (·.socket)

/-- Apply `f` to the slot at `idx`, if there is one: `f` may empty it. -/
@[inline] def withSlot {α : Type} (i : Interface) (idx : Nat) (dflt : α)
    (f : Slot → Option Slot × α) : Interface × α :=
  if h : idx < i.sockets.size then
    let (slot, sockets) := i.sockets.swapAt idx none
    -- `i` must not hold the slot while `f` runs, or the slot's buffers are
    -- shared and copied: `wake` reads `i` after `f`.
    let i := { i with sockets }
    match slot with
    | some slot =>
      let (slot, a) := f slot
      let key := SlotKey.of slot
      let wake := i.wake slot
      (({ i with sockets := i.sockets.set! idx slot }).noteSlot idx key wake, a)
    | none => ({ i with sockets := i.sockets.set! idx none }, dflt)
  else (i, dflt)

/-- Apply `f` to a socket, noting the change. -/
def modifySocket (i : Interface) (h : SocketHandle) (f : Socket → Socket) : Interface :=
  ((i.withSlot h.idx () fun slot => (some { slot with socket := f slot.socket }, ())).1).markSocket h.idx

/-- The slot behind a handle, if it is still the one with `id`. -/
def slot? (i : Interface) (h : SocketHandle) (id : Nat) : Option Slot :=
  (i.slotAt? h.idx).filter (·.id == id)

/-- The id of the slot behind a handle. -/
def slotId? (i : Interface) (h : SocketHandle) : Option Nat := (i.slotAt? h.idx).map (·.id)

/-- Add a socket to the first free slot, with a fresh id. -/
def addSocket (i : Interface) (s : Socket) : Interface × SocketHandle :=
  let slot : Slot := { socket := s, id := i.nextId }
  let i := { i with nextId := i.nextId + 1 }
  let key := SlotKey.of (some slot)
  let wake := i.wake (some slot)
  let idx := (i.sockets.findIdx? Option.isNone).getD i.sockets.size
  (({ i with sockets := setPadded i.sockets idx none (some slot) }).noteSlot idx key wake, ⟨idx⟩)

/-- Whether `prune` drops the slot at `idx`, holding `slot`. Egress visits
only the slots that are due, and a closed socket without a tuple never is:
so every write that can make a slot prunable must prune it, as `release`,
`processTcp` and `egressSlot` do. The tests check that no slot is left
prunable after each step. -/
def prunable (i : Interface) (idx : Nat) (slot : Slot) : Bool :=
  let s := slot.socket
  let queued := i.listeners.any (·.any (·.queue.contains ⟨idx⟩))
  let closed := s.state == .closed && s.tuple.isNone
  s.state == .listen || (closed && (slot.released || queued))

/-- Drop the slot at `idx` if its socket is finished with, and its entry in
any queue. It is finished with once it has closed and sent its last
segment, if the user has released it or it is still queued; or if it is a
connection a listener made that fell back to LISTEN. -/
def prune (i : Interface) (idx : Nat) : Interface :=
  match i.slotAt? idx with
  | some slot =>
    if i.prunable idx slot then
      let i := i.markSocket idx
      let listeners := i.listeners.map (Option.map fun l =>
        { l with queue := l.queue.filter (·.idx != idx) })
      ({ i with sockets := i.sockets.set! idx none, listeners }).noteSlot idx .empty .ingress
    else i
  | none => i

/-- Let go of a socket: it is dropped once it has closed and sent its last
segment. Call `close` or `abort` on it first, or it stays open. -/
def release (i : Interface) (h : SocketHandle) : Interface :=
  ((i.withSlot h.idx () fun slot => (some { slot with released := true }, ())).1).prune h.idx

/-! ### Listeners -/

/-- Whether a socket or listener already uses the local port `port` on an
address that overlaps `addr`. -/
def portInUse (i : Interface) (addr : Option IPAddr) (port : UInt16) : Bool :=
  let overlaps (a : Option IPAddr) : Bool := match addr, a with
    | some x, some y => x == y
    | _, _ => true
  i.listeners.any (·.any fun l =>
    l.template.listenEndpoint.port == port && overlaps l.template.listenEndpoint.addr) ||
  i.sockets.any (·.any (·.socket.tuple.any fun t =>
    t.localEp.port == port && overlaps (some t.localEp.addr)))

/-- Whether two listeners on one port take an address in common: each
takes its own address, or with none every IPv4 address and, if
`SocketFamily.takesIpv6` says so, every IPv6 one (ADR 0012). -/
def overlaps (a : Option IPAddr) (fa : Option SocketFamily) (b : Option IPAddr)
    (fb : Option SocketFamily) : Bool :=
  match a, b with
  | some x, some y => x == y
  | some x, none => x.family == .ipv4 || SocketFamily.takesIpv6 fb
  | none, some y => y.family == .ipv4 || SocketFamily.takesIpv6 fa
  | none, none => true

/-- Whether a listening listener other than `except` overlaps `ep`, for a
listener of `family`, as Linux's dual-stack sockets do: `[::]` conflicts
with every address of both families, `0.0.0.0` with every IPv4 address,
and an address with itself. Reserved listeners do not count: as with
`SO_REUSEADDR`, binding the same endpoint twice succeeds and listening on
it twice does not. -/
def listenerConflict (i : Interface) (ep : ListenEndpoint) (family : Option SocketFamily := none)
    (except : Option Nat := none) : Bool :=
  i.listeners.zipIdx.any fun (l, k) => except != some k && l.any fun l =>
    l.template.state == .listen && l.template.listenEndpoint.port == ep.port &&
      overlaps l.template.listenEndpoint.addr l.family ep.addr family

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
  (i.listener? h).filter (·.id == id)

/-- Start a reserved listener listening on its template's endpoint, or
change the backlog of one already listening. -/
def startListening (i : Interface) (h : ListenerHandle) (backlog : Nat) : Except Error Interface := do
  let some l := i.listener? h | throw .invalidState
  let ep := l.template.listenEndpoint
  if ep.port == 0 then throw .unaddressable
  if l.template.state == .listen then
    return { i with listeners := i.listeners.set! h.idx (some { l with backlog }) }
  if i.listenerConflict ep l.family (except := some h.idx) then throw .addressInUse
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
    let ready (c : SocketHandle) : Bool := (i.socket? c).any (·.state != .synReceived)
    match l.queue.findFinIdx? ready with
    | none => (i, none)
    | some k =>
      ({ i with listeners := i.listeners.set! h.idx (some { l with queue := l.queue.eraseIdx k }) },
       some l.queue[k])

/-! ### Connecting -/

/-- An ephemeral port that no socket or listener uses on `addr`, or on any
address when `addr` is `none`. -/
def ephemeralPortOn (i : Interface) (addr : Option IPAddr) : Option (Interface × UInt16) := Id.run do
  let count := (65535 - ephemeralFirst.toNat) + 1
  let start := if i.nextPort < ephemeralFirst then ephemeralFirst else i.nextPort
  for k in [0:count] do
    let p := (ephemeralFirst.toNat + (start.toNat - ephemeralFirst.toNat + k) % count).toUInt16
    if !i.portInUse addr p then
      let next := if p == 65535 then ephemeralFirst else p + 1
      return some ({ i with nextPort := next }, p)
  return none

/-- An ephemeral port for `addr` that no socket or listener uses. -/
def ephemeralPort (i : Interface) (addr : IPAddr) : Option (Interface × UInt16) :=
  i.ephemeralPortOn (some addr)

/-- Start `s`, a closed socket, connecting to `remote`, giving it back in
SYN-SENT without adding it to the socket set. An unspecified local address
is chosen as RFC 6724 asks (`Context.sourceAddress`), and a zero local port
is an ephemeral one.

A local address that is given must be one RFC 6724 §4 would take as a
source for `remote`, which "the network layer MUST treat" as an error
otherwise (ADR 0016):

- For `::1`, the interface must hold `::1`, whatever the local address:
  `unaddressable`, as when no source can be chosen.
- `::1` reaches only `::1` and the interface's own addresses: for any
  other address, `hostUnreachable`. RFC 4291 §2.5.3 keeps `::1` from being
  "used as the source address in IPv6 packets that are sent outside of a
  single node". On a loopback link, the only one `Stack.new` gives `::1`,
  packets to the interface's own addresses never leave the node; on any
  other, `sendable` drops them.

smoltcp starts from a given local address whatever the remote one, so a
connection bound to `::1` sent from it onto the link (#80). -/
def connectSocket (i : Interface) (now : Instant) (s : Socket) (remote : Endpoint)
    (localEp : ListenEndpoint := {}) : Except Error (Interface × Socket) := do
  if remote.port == 0 || isUnspecified remote.addr then throw .unaddressable
  let cx := i.context now
  let some addr := (localEp.addr.filter (!isUnspecified ·)).or (cx.sourceAddress remote.addr)
    | throw .unaddressable
  if let (.v6 src, .v6 dst) := (addr, remote.addr) then
    if isLoopback dst && !i.hasIpAddr remote.addr then throw .unaddressable
    if isLoopback src && !isLoopback dst && !i.hasIpAddr remote.addr then throw .hostUnreachable
  let some (i, port) := if localEp.port != 0 then some (i, localEp.port) else i.ephemeralPort addr
    | throw .noFreePort
  let tuple : Tuple := { localEp := { addr, port }, remoteEp := remote }
  if i.connections.contains tuple then throw .addressInUse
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
  let some slot := i.slotAt? h.idx | throw .invalidState
  let (i, s) ← i.connectSocket now slot.socket remote slot.bound
  let slot := { slot with socket := s, opened := true, closedBy := none, errorReported := false }
  let key := SlotKey.of (some slot)
  let wake := i.wake (some slot)
  return (({ i with sockets := i.sockets.set! h.idx (some slot) }).noteSlot h.idx key wake).markSocket h.idx

/-! ### Arriving packets -/

/-- How much of a packet of `len` bytes after its header an ICMP error
quotes: smoltcp's `icmp_reply_payload_len`, so that the error fits `mtu`,
the family's minimum MTU (576 for IPv4, 1280 for IPv6), with two IP
headers of `headerLen` and the 8-byte ICMP header. -/
def icmpReplyPayloadLen (len mtu headerLen : Nat) : Nat := min len (mtu - headerLen * 2 - 8)

/-- smoltcp's `icmpv4_reply`: answer a packet `ip` with `r`. -/
def icmpv4Reply (i : Interface) (ip : Ipv4Repr) (r : Icmpv4Repr) : Option IpPacket :=
  if !i.isUnicastV4 ip.src then none
  else if i.isUnicastV4 ip.dst then some (IpPacket.icmpv4 ip.dst ip.src r)
  else if i.isBroadcastV4 ip.dst then
    match r with
    | .echoReply .. =>
      -- smoltcp's `ipv4_addr`: the first IPv4 address.
      i.addresses.findSome? fun c => match c.address with
        | .v4 a => some (IpPacket.icmpv4 a ip.src r)
        | .v6 _ => none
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

/-- The first slot, in slot order, whose socket `accepts` a segment from
`src` to `dst`, as smoltcp's walk of its socket set finds it
(`connectionScan`). Only the slots indexed under the segment's tuple, and
the open slots without one, can accept it, so only those are asked (#64). -/
def connectionFor (i : Interface) (src dst : IPAddr) (repr : TcpRepr) : Option Nat :=
  let key : Tuple := { localEp := { addr := dst, port := repr.dstPort },
                       remoteEp := { addr := src, port := repr.srcPort } }
  let accepts (k : Nat) : Bool := (i.slotAt? k).any (·.socket.accepts src dst repr)
  let first (best : Option Nat) (k : Nat) : Option Nat :=
    match best with
    | some b => if k < b && accepts k then some k else best
    | none => if accepts k then some k else none
  let best := (i.connections.getD key #[]).foldl first none
  i.untupled.foldl first best

/-- The first slot whose socket `accepts` a segment, by a walk of the socket
set: what `connectionFor` finds, as smoltcp's `process_tcp` finds it. -/
def connectionScan (i : Interface) (src dst : IPAddr) (repr : TcpRepr) : Option Nat :=
  i.sockets.findIdx? (·.any (·.socket.accepts src dst repr))

/-- smoltcp's `process_tcp`, with the listeners of ADR 0004, for a segment
from `src` to `dst`, both of one family. -/
def processTcp (i : Interface) (now : Instant) (src dst : IPAddr) (payload : ByteArray) :
    Interface × Option IpPacket := Id.run do
  -- RFC 1122 §3.2.1.3: never from or to the unspecified address.
  if isUnspecified src || isUnspecified dst then return (i, none)
  let .ok repr := TcpRepr.parse src dst payload | return (i, none)
  let localEp : Endpoint := { addr := dst, port := repr.dstPort }
  let remoteEp : Endpoint := { addr := src, port := repr.srcPort }
  -- Connections first.
  if let some idx := i.connectionFor src dst repr then
    let (i, reply) := i.withSlot idx none fun slot =>
      let s := slot.socket
      let isn := if s.state == .listen then isnFor i.isnSecret now localEp remoteEp else ⟨0⟩
      let before := s.state
      let (s, reply) := s.process (i.context now isn) src dst repr
      (some { slot with socket := s, closedBy := (closedByRst before s repr).or slot.closedBy }, reply)
    return ((i.markSocket idx).prune idx, reply.bind IpPacket.ofTcp)
  -- Then listeners, each answering with a fresh copy of its template. A
  -- server on `0.0.0.0` takes IPv4 alone (ADR 0012).
  let lidx? := i.listeners.findIdx? (·.any fun l => l.template.accepts src dst repr &&
    (dst.family == .ipv4 || SocketFamily.takesIpv6 l.family))
  if let some lidx := lidx? then
    let some l := i.listener? ⟨lidx⟩ | return (i, none)
    let cx := i.context now (isnFor i.isnSecret now localEp remoteEp)
    let (s, reply) := l.template.process cx src dst repr
    if s.state != .synReceived then return (i, reply.bind IpPacket.ofTcp)
    -- A full backlog drops the SYN silently.
    if l.queue.size ≥ l.backlog then return (i, none)
    let (i, h) := i.addSocket s
    let i := { i with listeners := i.listeners.modify lidx (Option.map fun l =>
      { l with queue := l.queue.push h }) }
    return ((i.markListener ⟨lidx⟩).markSocket h.idx, reply.bind IpPacket.ofTcp)
  -- Never answer an RST with an RST.
  if repr.control == .rst then return (i, none)
  return (i, IpPacket.ofTcp (Socket.rstReply src dst repr))

/-- smoltcp's `process_ipv4`: handle an arriving IP packet, returning the
reply to send, if any.

On a link that is not a loopback link, a packet from or to 127/8 is
dropped first: RFC 1122 §3.2.1.3 (g) has those addresses "NOT appear
outside a host", so it came from outside (#78). smoltcp takes one to
127.0.0.1 from any host, and answers one from 127.0.0.2, onto the link.
On a loopback link everything comes from the stack itself, and 127/8 is
taken as smoltcp takes it. -/
def processIpv4 (i : Interface) (now : Instant) (frame : ByteArray) :
    Interface × Option IpPacket :=
  match Ipv4Repr.parse frame with
  | .error _ => (i, none)
  | .ok (ip, payload) =>
    if !i.loopbackLink && (isLoopbackV4 ip.src || isLoopbackV4 ip.dst) then (i, none)
    else if !i.isUnicastV4 ip.src && !isUnspecified (.v4 ip.src) then (i, none)
    else if !i.hasIpAddr (.v4 ip.dst) && !hasMulticastGroup ip.dst && !i.isBroadcastV4 ip.dst then
      (i, none)
    else if ip.protocol == .icmp then (i, i.processIcmpv4 ip payload)
    else if ip.protocol == .tcp then i.processTcp now (.v4 ip.src) (.v4 ip.dst) payload
    else
      let n := icmpReplyPayloadLen payload.size 576 Ipv4Repr.headerLen
      (i, i.icmpv4Reply ip
        (.dstUnreachable DstUnreachable.protoUnreachable ip (payload.extract 0 n)))

/-! ### Arriving IPv6 packets -/

/-- smoltcp's `icmpv6_reply`: answer a packet `ip` with `r`, from its
destination if that is one of the interface's addresses, and otherwise
from the address `get_source_address_ipv6` chooses for its source, as RFC
4443 §2.2 asks. `processIpv6` has already dropped a packet whose source is
not unicast.

Nothing is sent from `::1` to an address the interface does not hold: RFC
4291 §2.5.3 keeps `::1` from being "used as the source address in IPv6
packets that are sent outside of a single node". `sourceAddressV6` chooses
`::1` only for `::1`, and only if the interface holds it, and an interface
with no IPv6 address but `::1` has no source to answer another host from
(#72). smoltcp answers from `::1` whenever
`get_source_address_ipv6` chooses it, which it does for an interface with
no IPv6 address, so such an interface answered an echo request to
`ff02::1`, and a hop-by-hop option error for any destination, from `::1`
onto the link (#60).
On a link that is not a loopback link, `sendable` also drops a reply from
or to `::1`, though `processIpv6` has already dropped the packets that
would draw one (ADR 0015).

smoltcp answers from the destination whenever it is unicast. A
hop-by-hop header's parameter problem is sent before the destination is
looked at, so for a packet to another host smoltcp answers from that
host's address; smollet answers from its own (#50). -/
def icmpv6Reply (i : Interface) (ip : Ipv6Repr) (r : Icmpv6Repr) : Option IpPacket :=
  let src := if i.hasIpAddr (.v6 ip.dst) then some ip.dst else i.sourceAddressV6 ip.src
  match src with
  | none => none
  | some src =>
    if isLoopback src && !i.hasIpAddr (.v6 ip.src) then none
    else some (IpPacket.icmpv6 src ip.src r)

/-- smoltcp's `process_icmpv6`: answer an echo request. Every other message
is ignored: echo replies; neighbour discovery, which smoltcp ignores on an
IP medium; MLD, which it ignores without `multicast`; and the rest. -/
def processIcmpv6 (i : Interface) (ip : Ipv6Repr) (payload : ByteArray) : Option IpPacket :=
  match Icmpv6Repr.parse ip.src ip.dst payload with
  | .ok (.echoRequest ident seqNo data) => i.icmpv6Reply ip (.echoReply ident seqNo data)
  | _ => none

/-- What `processHopByHop` decides: smoltcp's `HopByHopResponse`. -/
inductive HopByHopResponse where
  /-- Go on with the next header and the bytes after the hop-by-hop header. -/
  | continue (nextHeader : IpProtocol) (payload : ByteArray)
  /-- Drop the packet, sending the reply if there is one. -/
  | discard (reply : Option IpPacket)
  deriving Inhabited

/-- What an option asks for, if it is unknown and its type's two high bits
ask for more than skipping it. -/
def optionFailure : Ipv6OptionRepr → Option Ipv6OptionFailureType
  | .unknown t _ _ => match Ipv6OptionFailureType.ofType t with
    | .skip => none
    | f => some f
  | _ => none

/-- The first option in `os` that asks for more than skipping it, with its
offset: `off` plus the length of the options before it. Each option parses
from exactly `bufferLen` bytes, so this is its type's offset in the bytes
the options were parsed from, when `off` is theirs. -/
def optionFailureAt : List Ipv6OptionRepr → Nat → Option (Ipv6OptionFailureType × Nat)
  | [], _ => none
  | o :: os, off => match optionFailure o with
    | some f => some (f, off)
    | none => optionFailureAt os (off + o.bufferLen)

/-- smoltcp's `process_hopbyhop`, for a packet `ip` whose payload starts
with a hop-by-hop header. A header or option that fails to parse drops the
packet silently. Pad1, PadN and the router alert are skipped, and so is an
unknown option whose type says so. The first unknown option whose type
says otherwise decides: drop the packet, or drop it and send a parameter
problem (unrecognised option), unless the destination is multicast and the
type says to answer only unicast. Only the first `maxOptions` options are
looked at (`Ipv6HopByHopRepr.parse`).

The parameter problem quotes the packet from its IPv6 header on, and
points at the option's type, as RFC 8200 §4.2 asks: 40 for the IPv6
header, 2 for the hop-by-hop header's next header and length, and the
length of the options before it. smoltcp points at 40, the start of the
hop-by-hop header, whatever the option (#50). -/
def processHopByHop (i : Interface) (ip : Ipv6Repr) (payload : ByteArray) : HopByHopResponse :=
  let paramProblem (pointer : Nat) : Option IpPacket :=
    let n := icmpReplyPayloadLen payload.size ipv6MinMtu Ipv6Repr.headerLen
    i.icmpv6Reply ip (.paramProblem Icmpv6ParamProblem.unrecognizedOption
      pointer.toUInt32 ip (payload.extract 0 n))
  match Ipv6ExtHeaderRepr.parse payload with
  | .error _ => .discard none
  | .ok ext =>
    match Ipv6HopByHopRepr.parse ext.data.bytes with
    | .error _ => .discard none
    | .ok hbh =>
      match optionFailureAt hbh.options (Ipv6Repr.headerLen + Ipv6ExtHeaderRepr.headerLen) with
      | none =>
        .continue ext.nextHeader (payload.extract (Ipv6ExtHeaderRepr.headerLen + ext.data.size) payload.size)
      | some (.discard, _) => .discard none
      | some (.discardSendUnicast, off) =>
        if isMulticast (.v6 ip.dst) then .discard none else .discard (paramProblem off)
      | some (_, off) => .discard (paramProblem off)

/-- smoltcp's `process_nxt_hdr`: hand `payload` to ICMPv6 or TCP, and
answer any other next header with a parameter problem (unrecognised next
header). `payload` is what follows the IPv6 header, or the hop-by-hop
header if there is one; `invoking` is all that follows the IPv6 header,
and `nextHeaderAt` the offset of the next header field that named
`nextHeader`: 6 in the IPv6 header, or 40 in a hop-by-hop header after it.

The parameter problem quotes the packet from its IPv6 header on, hop-by-hop
header included, as RFC 4443 §3.4 asks, and points at that next header
field, as RFC 8200 §4 asks. It is not sent for a multicast destination,
which RFC 4443 §2.4 (e.3) forbids, as ICMPv4's protocol unreachable is not.
smoltcp points at 40 whatever the field, quotes the IPv6 header and then
what follows the hop-by-hop header, leaving that header out, and answers
multicast destinations too (#50). -/
def processNextHeader (i : Interface) (now : Instant) (ip : Ipv6Repr) (nextHeaderAt : Nat)
    (nextHeader : IpProtocol) (invoking payload : ByteArray) : Interface × Option IpPacket :=
  if nextHeader == .icmpv6 then (i, i.processIcmpv6 ip payload)
  else if nextHeader == .tcp then i.processTcp now (.v6 ip.src) (.v6 ip.dst) payload
  else if isMulticast (.v6 ip.dst) then (i, none)
  else
    let n := icmpReplyPayloadLen invoking.size ipv6MinMtu Ipv6Repr.headerLen
    (i, i.icmpv6Reply ip (.paramProblem Icmpv6ParamProblem.unrecognizedNxtHdr
      nextHeaderAt.toUInt32 ip (invoking.extract 0 n)))

/-- Whether a packet from `src` to `dst` may be taken in, as far as `::1`
goes. RFC 4291 §2.5.3 asks that "a packet received on an interface with a
destination address of loopback must be dropped", and that `::1` "must
not be used as the source address in IPv6 packets that are sent outside
of a single node".

On a link that is not a loopback link, a packet from or to `::1` is
dropped: it came from outside the node (#71). On a loopback link, a packet
to `::1` is taken only by an interface that holds `::1`, and only from one
of its own addresses, which every packet the stack sent itself comes from.

smoltcp takes a packet to `::1` whatever the interface's addresses and
whatever its source, and one from `::1` to any of its addresses, so a
packet from the link to `::1` was taken for the interface's own (#59), and
one from `::1` was answered, to `::1` (#71). -/
def loopbackAllowed (i : Interface) (src dst : IPv6Addr) : Bool :=
  if i.loopbackLink then !isLoopback dst || (i.hasIpAddr (.v6 dst) && i.hasIpAddr (.v6 src))
  else !isLoopback src && !isLoopback dst

/-- smoltcp's `process_ipv6`: handle an arriving IPv6 packet, returning the
reply to send, if any. A packet that `loopbackAllowed` refuses is dropped
first, before its hop-by-hop header (#59, #71). The hop-by-hop header
is processed before the destination is checked, as smoltcp has done since
smoltcp-rs/smoltcp#861.
With `any_ip`, smoltcp's `has_ip_addr` takes every destination; smollet has
no `any_ip` (ADR 0001). For a foreign unicast destination smoltcp then
looks up its routing table, but drops the packet whichever way the lookup
goes, so smollet, which has no routing table, drops it at once. -/
def processIpv6 (i : Interface) (now : Instant) (frame : ByteArray) : Interface × Option IpPacket :=
  match Ipv6Repr.parse frame with
  | .error _ => (i, none)
  | .ok (ip, payload) =>
    if !isUnicast (.v6 ip.src) || !i.loopbackAllowed ip.src ip.dst then (i, none)
    else
      let hbh := ip.nextHeader == .hopByHop
      let next := if hbh then i.processHopByHop ip payload else .continue ip.nextHeader payload
      match next with
      | .discard reply => (i, reply)
      | .continue nextHeader rest =>
        if !i.hasIpAddr (.v6 ip.dst) && !i.hasMulticastGroupV6 ip.dst then
          (i, none)
        else
          -- The field that named `nextHeader`: the hop-by-hop header's
          -- first byte, or the IPv6 header's seventh.
          let nextHeaderAt := if hbh then Ipv6Repr.headerLen else 6
          i.processNextHeader now ip nextHeaderAt nextHeader payload rest

/-! ### Either family -/

/-- smoltcp's `dispatch_ip`, short of emitting: a packet longer than the IP
MTU is dropped, as smoltcp drops it without `proto-ipv4-fragmentation`, and
always for IPv6, which it cannot fragment. -/
def fits (i : Interface) (p : IpPacket) : Bool := p.bufferLen ≤ i.ipMtu

/-- Whether a packet may go onto the link: it `fits`, and, unless the link
is a loopback link, it is neither an IPv6 packet from or to `::1`, which
RFC 4291 §2.5.3 keeps inside the node (ADR 0015), nor an IPv4 packet from
or to 127/8, which RFC 1122 §3.2.1.3 (g) keeps inside the host (#78).
This catches what `icmpv6Reply` or `icmpv4Reply` would answer and what a
connection would send from or to either. For `::1` that needs an interface
that holds `::1` off a loopback link, which `Stack.new` never makes:
`connectSocket` lets `::1` reach only `::1` and the interface's own
addresses (#80). For IPv4 it does not: a stack on any link may still
connect to 127/8 from its own address, until `connectSocket` checks IPv4
too (#83). smoltcp sends them onto any link. -/
def sendable (i : Interface) (p : IpPacket) : Bool :=
  i.fits p && match p with
    | .ipv6 h _ => i.loopbackLink || (!isLoopback h.src && !isLoopback h.dst)
    | .ipv4 h _ => i.loopbackLink || (!isLoopbackV4 h.src && !isLoopbackV4 h.dst)

/-- Handle one arriving packet: smoltcp's `socket_ingress` and `process_ip`
on an IP medium, by the version in its first four bits. Returns the reply
to send, if any, if it is `sendable`. -/
def ingress (i : Interface) (now : Instant) (frame : ByteArray) : Interface × Option IpPacket :=
  if frame.isEmpty then (i, none)
  else
    let (i, reply) := match rd8 frame 0 >>> 4 with
      | 4 => i.processIpv4 now frame
      | 6 => i.processIpv6 now frame
      | _ => (i, none)
    (i, reply.filter i.sendable)

/-! ### Sending -/

/-- What egress did with one slot. -/
inductive SlotEgress where
  /-- Nothing to send, or no socket in the slot. -/
  | idle
  /-- The socket sent this segment. -/
  | sent (p : TCP.Packet)
  /-- The socket had a segment to send, and the budget was spent. -/
  | exhausted

/-- Ask the socket at `idx` for a segment, while `budget` lasts. A socket
with a segment to send when the budget is spent keeps the state `prepare`
left it in, as smoltcp's does when the device has no transmit buffer. -/
def egressSlot (i : Interface) (cx : Context) (idx budget : Nat) : Interface × SlotEgress :=
  let (i', r, changed) := i.withSlot idx (SlotEgress.idle, false) fun slot =>
    let before := slot.socket.state
    let (s, p) := slot.socket.prepare cx
    let closedBy := (closedByTimeout before s).or slot.closedBy
    let (socket, r, changed) := match p with
      | none => (s, SlotEgress.idle, s.state != before)
      | some p => if budget == 0 then (s, .exhausted, s.state != before)
        else (s.afterSend cx p, .sent p.packet, true)
    (some { slot with socket, closedBy }, (r, changed))
  ((if changed then i'.markSocket idx else i').prune idx, r)

/-- What a pass of egress leaves. -/
structure EgressPass where
  iface : Interface
  /-- The packets the budget still allows. -/
  budget : Nat
  /-- The packets to send, from this pass and those before it. -/
  out : Array IpPacket
  /-- The slots whose sockets sent a segment in this pass, in order. -/
  sent : Array Nat
  /-- Whether a socket had a segment to send when the budget was spent. -/
  exhausted : Bool

/-- One pass over the slots `idxs`, in order, each socket sending at most
one segment, while `budget` lasts: smoltcp's `socket_egress` over those
slots. -/
def egressPassOn {ρ : Type} [ForIn Id ρ Nat] (i : Interface) (now : Instant) (budget : Nat)
    (out : Array IpPacket) (idxs : ρ) : EgressPass := Id.run do
  let cx := i.context now
  let mut i := i
  let mut budget := budget
  let mut out := out
  let mut sent := #[]
  for idx in idxs do
    let (i', r) := i.egressSlot cx idx budget
    i := i'
    match r with
    | .exhausted => return { iface := i, budget, out, sent, exhausted := true }
    | .sent p =>
      budget := budget - 1
      sent := sent.push idx
      if let some p := IpPacket.ofTcp p then
        if i.sendable p then out := out.push p
    | .idle => pure ()
  return { iface := i, budget, out, sent, exhausted := false }

/-- One pass over the whole socket set: smoltcp's `socket_egress`. -/
def egressPass (i : Interface) (now : Instant) (budget : Nat) (out : Array IpPacket) : EgressPass :=
  i.egressPassOn now budget out [0:i.sockets.size]

/-- Send what the sockets have to send, at most `budget` packets: smoltcp's
`poll_egress`, repeated until a pass sends nothing, as `poll` does.

Each pass visits only some slots, in slot order, and sends exactly what a
pass over every slot would (#62). The first visits the slots due at `now`
(`dueSlots`): before its `wake`, a socket's `prepare` builds nothing and
changes nothing (`prepare_of_wake_after`). Each later pass visits only the
slots whose sockets sent a segment in the pass before: a socket that has
nothing to send at `now` has nothing to send when asked again at the same
`now`, and is left as it was (`Socket.prepare_idle`). The other sockets'
sends do not touch a socket, and a slot dropped meanwhile sends nothing.
So a full pass would visit the rest for nothing, and the packets come out
in the same order. -/
def egress (i : Interface) (now : Instant) (budget : Nat := 1 <<< 30) :
    Interface × Array IpPacket := Id.run do
  let mut r := i.egressPassOn now budget #[] (i.dueSlots now)
  -- Each pass that sends spends budget, so `budget + 1` passes suffice.
  for _ in [0:budget + 1] do
    if r.exhausted || r.sent.isEmpty then break
    let { iface, budget, out, sent, .. } := r
    r := iface.egressPassOn now budget out sent
  return (r.iface, r.out)

/-- When `egress` next has work: smoltcp's `poll_at`, with `none` for only
when something arrives or the user acts. The earliest wake of the ready
set, rather than a walk of the socket set (`pollAtScan`). -/
def pollAt (i : Interface) : Option Instant :=
  if !i.dueNow.isEmpty then some ⟨0⟩
  else i.timers.min?.map fun (t, _) => ⟨t⟩

/-- When `egress` next has work, by a walk of the socket set: the earliest
`wake` of any slot, what `pollAt` finds. -/
def pollAtScan (i : Interface) : Option Instant :=
  i.sockets.foldl (init := none) fun acc slot =>
    let t := match i.wake slot with
      | .ingress => none
      | .time t => some t
      | .now => some ⟨0⟩
    match acc, t with
    | some a, some b => some (if b.micros < a.micros then b else a)
    | a, none => a
    | none, b => b

/-- Before its slot's `wake`, a socket's `prepare` builds nothing and
changes nothing: so egress need ask only the slots that are due. -/
theorem prepare_of_wake_after {i : Interface} {slot : Slot} {now : Instant}
    (h : (i.wake (some slot)).after now = true) :
    slot.socket.prepare (i.context now) = (slot.socket, none) := by
  unfold wake at h
  cases ht : slot.socket.tuple with
  | none => exact Socket.prepare_of_tuple_none ht
  | some t =>
    simp only [ht] at h
    split at h
    · simp [PollAt.after] at h
    rename_i ha
    rw [Socket.pollAt_of_ipMtu (cx := i.context ⟨0⟩) (cx' := i.context now) rfl] at h
    refine Socket.prepare_before_pollAt (fun t' ht' => ?_) h
    cases ht.symm.trans ht'
    simpa [hasIpAddr, Context.hasIpAddr, context] using ha

end Interface

end Smollet
