import Smollet.Seq
import Smollet.Time
import Smollet.Wire.TCP
import Smollet.Storage.Assembler
import Smollet.Storage.RingBuffer
import Smollet.TCP.Congestion
import Smollet.TCP.Rtt
import Smollet.TCP.Timer

/-!
# The TCP socket

smoltcp 0.14.0's `socket::tcp::Socket`: its state, its constructor, the
queries and the user calls. Segment processing is in `Smollet.TCP.Process`,
and transmission and `poll_at` in `Smollet.TCP.Dispatch`.

The socket is a value, and every operation returns a new one (ADR 0001).
What smoltcp reads from its `Context` or from global state (the time, the
interface's addresses and MTU, the initial sequence number and the timestamp
generator) is an explicit `Context` input here.

## Differences in representation

- smoltcp's timestamp generator is a function the socket calls. Here the
  socket only records whether timestamps are on (`timestampsEnabled`, which
  is `tsval_generator.is_some()`), and each step's `Context` carries the value
  the generator would give.
- `usize` is `Nat`. Where Rust subtracts `usize`s with plain `-`, which panics
  on underflow in debug builds, the comment at the subtraction says why it
  cannot underflow, or that smoltcp relies on a precondition there.
- smoltcp's `Socket::new` panics when the receive buffer exceeds 1 GiB.
  Here that is a precondition of `Socket.new`, which the shell enforces.

## Departures from smoltcp

- The socket records the furthest right edge of the receive window it has
  advertised (`advertisedEdge`). smoltcp works out the last ACK's, wrongly
  after a SYN, from `remote_last_ack` and `remote_last_win` (ADR 0010), and
  so refuses a few bytes that an earlier ACK allowed, when a scaled window
  rounds down (#100).
- Our window scale is clamped to RFC 7323's 14 (`winShiftFor`), where
  smoltcp gives a receive buffer of exactly 2³⁰ bytes scale 15 (#27).
- The socket records one past the highest sequence number sent
  (`sndMax`), and refuses an ACK beyond it, where smoltcp takes an ACK for
  anything queued, sent or not (#85).
- The socket records SND.WL1 and SND.WL2 (`sndWl1`, `sndWl2`), and takes
  the peer's window only from a segment no older than the one it last
  took it from, as RFC 9293 §3.10.7.4 asks, where smoltcp takes it from
  every acceptable segment (#86).
- The socket records MAX.SND.WND (`maxSndWnd`), the largest window taken
  from the peer. It ignores an ACK up to that far below SND.UNA and takes
  the segment's text, where smoltcp drops the segment (#99).
-/

namespace Smollet.TCP

open Smollet.Storage Smollet.Wire
open Std.Net (IPAddr)

/-! ## Addresses -/

/-- An interface address with its prefix: smoltcp's `IpCidr`. The prefix
is at most the family's length, as smoltcp's `Ipv4Cidr::new` and
`Ipv6Cidr::new` assert: a literal's is checked where it is written, and
`Cidr.new?` checks one at run time. -/
structure Cidr where
  address : IPAddr
  prefixLen : Nat
  prefixLen_le : prefixLen ≤ maxPrefixLen address := by
    first | decide | simp [Smollet.maxPrefixLen]
  deriving DecidableEq

instance : Inhabited Cidr := ⟨{ address := .v4 default, prefixLen := 0 }⟩

/-- `address/prefixLen`, if the prefix fits the address's family. -/
def Cidr.new? (address : IPAddr) (prefixLen : Nat) : Option Cidr :=
  if h : prefixLen ≤ maxPrefixLen address then some ⟨address, prefixLen, h⟩ else none

/-- Whether `a` is in the subnet: smoltcp's `IpCidr::contains_addr`, which
is false for an address of the other family. -/
def Cidr.containsAddr (c : Cidr) (a : IPAddr) : Bool :=
  match c.address, a with
  | .v4 net, .v4 a =>
    let mask : UInt32 := if c.prefixLen = 0 then 0 else ((0xFFFFFFFF : UInt32) <<< (32 - c.prefixLen).toUInt32)
    addrBits net &&& mask == addrBits a &&& mask
  -- `Ipv6Cidr::contains_addr`: equal masked addresses, and any address for
  -- a prefix of 0.
  | .v6 net, .v6 a => prefixMatches (ipv6Bytes net) (ipv6Bytes a) c.prefixLen
  | _, _ => false

/-- An address and port: smoltcp's `IpEndpoint`. -/
structure Endpoint where
  addr : IPAddr
  port : UInt16
  deriving DecidableEq, Inhabited, Hashable

/-- What `listen` binds: smoltcp's `IpListenEndpoint`, where no address means
any of the interface's. Its default, port 0, means not listening. -/
structure ListenEndpoint where
  addr : Option IPAddr := none
  port : UInt16 := 0
  deriving DecidableEq, Inhabited

/-- The connection's endpoints. -/
structure Tuple where
  localEp : Endpoint
  remoteEp : Endpoint
  deriving DecidableEq, Inhabited, Hashable

/-! ## The context of a step -/

/-- Everything a step reads from outside the socket. -/
structure Context where
  now : Instant
  /-- The interface's IP MTU: 1500 in smoltcp's tests. -/
  ipMtu : Nat := 1500
  /-- The interface's addresses, in order. -/
  addresses : List Cidr
  /-- The initial sequence number for a new connection: smoltcp's
  `random_seq_no`, which the tests stub as 10000. -/
  isn : SeqNum
  /-- What the timestamp generator gives, when timestamps are on. -/
  tsval : UInt32 := 0

namespace Context

/-- smoltcp's `InterfaceInner::get_source_address`, for a destination of
either family.

- For IPv4, `get_source_address_ipv4`: the first IPv4 address on the
  destination's subnet, or else the first IPv4 address, or none.
- For IPv6, `get_source_address_ipv6`: `::1` for `::1` if the interface
  holds it, and otherwise the address RFC 6724's rules choose
  (`Smollet.sourceAddressIPv6`); none if there is no candidate, as for
  `::1` on an interface without it, or another host on one with no IPv6
  address but `::1`. RFC 6724 §4 takes candidates from the interface's
  own addresses. smoltcp answers `::1` for `::1` whatever the interface
  holds, and when it has no IPv6 address, and its rules can choose `::1`
  for another host (#72). smoltcp asserts that the destination is
  specified; this stays total and gives none for `::`, which `connect`
  and `Interface.connectSocket` refuse before asking. -/
def sourceAddress (cx : Context) (dst : IPAddr) : Option IPAddr :=
  match dst with
  | .v4 _ =>
    match cx.addresses.find? (·.containsAddr dst) with
    | some c => some c.address
    | none => (cx.addresses.find? (·.address.family == .ipv4)).map (·.address)
  | .v6 d =>
    if isUnspecified dst then none
    else
      let cands := cx.addresses.filterMap fun c => match c.address with
        | .v6 a => some (a, c.prefixLen)
        | .v4 _ => none
      if d == ipv6Loopback then
        if cx.addresses.any (·.address == dst) then some dst else none
      else (sourceAddressIPv6 cands d).map .v6

/-- smoltcp's `has_ip_addr`. -/
def hasIpAddr (cx : Context) (a : IPAddr) : Bool := cx.addresses.any (·.address == a)

end Context

/-- A segment to send, with its IP header's fields. -/
structure Packet where
  src : IPAddr
  dst : IPAddr
  hopLimit : UInt8
  segment : TcpRepr
  deriving DecidableEq, Inhabited

/-! ## Socket state -/

/-- RFC 793 connection states. -/
inductive State where
  | closed
  | listen
  | synSent
  | synReceived
  | established
  | finWait1
  | finWait2
  | closeWait
  | closing
  | lastAck
  | timeWait
  deriving DecidableEq, Repr, Inhabited

/-- The delayed-ACK timer. -/
inductive AckDelayTimer where
  | idle
  | waiting (when : Instant)
  | immediate
  deriving DecidableEq, Repr, Inhabited

/-- Which congestion control a socket uses: smoltcp's `CongestionControl`. -/
inductive CongestionControl where
  | none
  | reno
  deriving DecidableEq, Repr, Inhabited

inductive ListenError where
  | invalidState
  | unaddressable
  deriving DecidableEq, Repr

inductive ConnectError where
  | invalidState
  | unaddressable
  deriving DecidableEq, Repr

inductive SendError where
  | invalidState
  deriving DecidableEq, Repr

inductive RecvError where
  | invalidState
  | finished
  deriving DecidableEq, Repr

/-- What a CLOSE that changes nothing answers (RFC 9293 §3.10.4). smoltcp's
`close` answers nothing. -/
inductive CloseError where
  /-- CLOSED: "error: connection does not exist". -/
  | invalidState
  /-- CLOSING, LAST-ACK and TIME-WAIT: "error: connection closing". -/
  | closing
  deriving DecidableEq, Repr

/-- What an ABORT that changes nothing answers (RFC 9293 §3.10.5). smoltcp's
`abort` answers nothing. -/
inductive AbortError where
  /-- CLOSED: "error: connection does not exist". -/
  | invalidState
  deriving DecidableEq, Repr

def ackDelayDefault : Duration := .ofMillis 10

/-- The MSS assumed until the peer sends one. -/
def defaultMss : Nat := 536

/-- The smallest MSS accepted from the peer, as Linux's `TCP_MIN_SND_MSS`. -/
def minRemoteMss : Nat := 48

/-- smoltcp's default build tracks at most 4 out-of-order ranges. -/
def assemblerContigs : Nat := 4

/-- The TCP header's length without options. The IP header's depends on
the family (`ipHeaderLen`). -/
def tcpHeaderLen : Nat := 20

/-- A TCP socket: smoltcp's `socket::tcp::Socket`, field for field, with
the furthest edge of the receive window advertised (ADR 0010), a close queued
in SYN-RECEIVED (ADR 0014) and the highest sequence number sent (#85). -/
structure Socket where
  state : State
  timer : Timer
  rtte : RttEstimator
  assembler : Assembler
  rxBuffer : RingBuffer
  rxFinReceived : Bool
  /-- `close` was called in SYN-RECEIVED: once our SYN is acknowledged the
  socket moves to FIN-WAIT-1, or LAST-ACK after the peer's FIN, rather than
  ESTABLISHED or CLOSE-WAIT. Not in smoltcp, which moves to FIN-WAIT-1 at
  once (#35, ADR 0014, `close`). -/
  closeQueued : Bool
  txBuffer : RingBuffer
  /-- Abort the connection after this long without hearing from the peer. -/
  timeout : Option Duration
  /-- Send keep-alives at this interval. -/
  keepAlive : Option Duration
  hopLimit : Option UInt8
  listenEndpoint : ListenEndpoint
  tuple : Option Tuple
  /-- SND.UNA: the sequence number of the first byte of `txBuffer`. -/
  localSeqNo : SeqNum
  /-- RCV.NXT, less what is queued in `rxBuffer`: the sequence number of its
  first byte. -/
  remoteSeqNo : SeqNum
  /-- Where sending resumes. A retransmission timeout rewinds it to SND.UNA,
  so it can be below SND.NXT (`sndMax`), where an ACK alone goes (`ackSeq`). -/
  remoteLastSeq : SeqNum
  /-- One past the highest sequence number sent, which a retransmission
  timeout does not rewind: RFC 9293's SND.NXT. Not in smoltcp, which takes
  an ACK for anything queued, sent or not (#85, `checkAck`), and sends its
  own ACKs where sending resumes (#98, `ackSeq`). -/
  sndMax : SeqNum
  /-- The last ACK number sent. -/
  remoteLastAck : Option SeqNum
  /-- The last window sent, as it went on the wire. -/
  remoteLastWin : UInt16
  /-- The furthest right edge of the receive window advertised on this
  connection: an ACK number sent plus its window, as the peer reads it
  (`edgeAfter`). Meaningful while `remoteLastAck` is set. Not in smoltcp, which works the edge out from
  `remoteLastAck` and `remoteLastWin` and so gets it wrong after a SYN
  (ADR 0010). -/
  advertisedEdge : SeqNum
  /-- Our window scale. -/
  remoteWinShift : UInt8
  /-- The peer's window, scaled, in bytes from `localSeqNo`. -/
  remoteWinLen : Nat
  /-- SND.WL1: the sequence number of the segment whose window
  `remoteWinLen` was last taken from. Not in smoltcp, which takes the window
  from every acceptable segment, old ones included (#86, `takeAck`). -/
  sndWl1 : SeqNum
  /-- SND.WL2: the acknowledgement number of that segment (#86). -/
  sndWl2 : SeqNum
  /-- MAX.SND.WND: the largest window taken from the peer on this
  connection, scaled. An ACK further than this below SND.UNA is
  unacceptable. Not in smoltcp, which drops a segment with any ACK below
  SND.UNA (#99, `checkAck`). -/
  maxSndWnd : Nat
  /-- The peer's window scale, if it offered one. -/
  remoteWinScale : Option UInt8
  remoteHasSack : Bool
  remoteMss : Nat
  /-- When the peer was last heard from. -/
  remoteLastTs : Option Instant
  localRxLastSeq : Option SeqNum
  localRxLastAck : Option SeqNum
  localRxDupAcks : UInt8
  /-- A fast retransmission is still to go. It stays so until the segment is
  sent (`afterSend`) or everything sent is acknowledged (`takeAck`). -/
  pendingFastRetransmit : Bool
  ackDelay : Option Duration
  ackDelayTimer : AckDelayTimer
  /-- No challenge ACK is sent before this. -/
  challengeAckTimer : Instant
  nagle : Bool
  congestion : Congestion
  /-- smoltcp's `tsval_generator.is_some()`. -/
  timestampsEnabled : Bool
  lastRemoteTsval : UInt32
  deriving Inhabited

namespace Socket

/-- The number of bits in `n`: smoltcp's `usize::BITS - n.leading_zeros()`. -/
def bitLength (n : Nat) : Nat := if n = 0 then 0 else Nat.log2 n + 1

/-- The window scale a receive buffer of this capacity needs, at most RFC
7323's limit of 14 (`Smollet.TCP.Socket.winShiftFor_le`).

Departs from smoltcp, which takes the scale the capacity's bit length needs
without a limit: a buffer of exactly 2³⁰ bytes, the largest its `Socket::new`
accepts, gets scale 15, and its SYN carries 15. RFC 7323 §2.3 limits the
shift to 14, and peers read 15 as 14, so they took our window for half what
it was (#27). smollet clamps the scale to 14: a 2³⁰-byte buffer then
advertises at most 65,535 · 2¹⁴ bytes, 16 KiB short of the buffer. Smaller
buffers get smoltcp's scale. -/
def winShiftFor (rxCapacity : Nat) : UInt8 := (min (bitLength rxCapacity - 16) 14).toUInt8

/-- A closed socket with buffers of the given capacities. smoltcp panics when
`rxCapacity` exceeds 2³⁰; callers keep within it. -/
def new (rxCapacity txCapacity : Nat) : Socket where
  state := .closed
  timer := Timer.new
  rtte := {}
  assembler := Assembler.new assemblerContigs
  rxBuffer := RingBuffer.new rxCapacity
  rxFinReceived := false
  closeQueued := false
  txBuffer := RingBuffer.new txCapacity
  timeout := none
  keepAlive := none
  hopLimit := none
  listenEndpoint := {}
  tuple := none
  localSeqNo := ⟨0⟩
  remoteSeqNo := ⟨0⟩
  remoteLastSeq := ⟨0⟩
  sndMax := ⟨0⟩
  remoteLastAck := none
  remoteLastWin := 0
  advertisedEdge := ⟨0⟩
  remoteWinShift := winShiftFor rxCapacity
  remoteWinLen := 0
  sndWl1 := ⟨0⟩
  sndWl2 := ⟨0⟩
  maxSndWnd := 0
  remoteWinScale := none
  remoteHasSack := false
  remoteMss := defaultMss
  remoteLastTs := none
  localRxLastSeq := none
  localRxLastAck := none
  localRxDupAcks := 0
  pendingFastRetransmit := false
  ackDelay := some ackDelayDefault
  ackDelayTimer := .idle
  challengeAckTimer := ⟨0⟩
  nagle := true
  congestion := .reno {}
  timestampsEnabled := false
  lastRemoteTsval := 0

/-! ## Queries -/

def isListening (s : Socket) : Bool := s.state == .listen

def isOpen (s : Socket) : Bool :=
  match s.state with
  | .closed | .timeWait => false
  | _ => true

def isActive (s : Socket) : Bool :=
  match s.state with
  | .closed | .timeWait | .listen => false
  | _ => true

def maySend (s : Socket) : Bool :=
  match s.state with
  | .established | .closeWait => true
  | _ => false

def canRecv (s : Socket) : Bool := !s.rxBuffer.isEmpty

def mayRecv (s : Socket) : Bool :=
  match s.state with
  | .established | .finWait1 | .finWait2 => true
  | _ => s.canRecv

def canSend (s : Socket) : Bool := s.maySend && !s.txBuffer.isFull

def sendQueue (s : Socket) : Nat := s.txBuffer.len

def recvQueue (s : Socket) : Nat := s.rxBuffer.len

def timestampEnabled (s : Socket) : Bool := s.timestampsEnabled

def congestionControl (s : Socket) : CongestionControl :=
  match s.congestion with
  | .none => .none
  | .reno _ => .reno

def localEndpoint (s : Socket) : Option Endpoint := s.tuple.map (·.localEp)

def remoteEndpoint (s : Socket) : Option Endpoint := s.tuple.map (·.remoteEp)

/-! ## Windows and sequence space -/

/-- Saturate to 16 bits: `u16::try_from(n).unwrap_or(u16::MAX)`. -/
def sat16 (n : Nat) : UInt16 := (min n 0xFFFF).toUInt16

/-- The receive window to advertise, scaled. -/
def scaledWindow (s : Socket) : UInt16 := sat16 (s.rxBuffer.window >>> s.remoteWinShift.toNat)

/-- The right edge of the receive window once an ACK of `ack` with a window
of `win` bytes goes: the furthest advertised on the connection. A scaled
window rounds down, so an ACK can put the edge up to `2 ^ remoteWinShift - 1`
bytes before an earlier one's. RFC 7323 §2.4: "The receiver MUST honor, as
in window, any segment that would have been in window for any <ACK> sent by
the receiver." smoltcp takes the last ACK's edge, and refuses those bytes
(#100). Until an ACK has gone there is no earlier edge: `advertisedEdge` may
be a previous connection's.

An earlier edge further on is within 2³⁰ bytes, as a window scale of at most
14 keeps every window, and within the buffer's free space, as the invariants
`receiveSequence` and `advertisedFitsBuffer` say. Both are checked here all
the same: so an edge behind `ack`, as the peer's FIN leaves it, is never
taken for one far ahead, and no edge lets in data the buffer has no room
for. -/
def edgeAfter (s : Socket) (ack : SeqNum) (win : Nat) : SeqNum :=
  let earlier := ack.dist s.advertisedEdge
  if s.remoteLastAck.isSome && win < earlier && earlier ≤ min (2 ^ 30) s.rxBuffer.window then
    s.advertisedEdge
  else ack.add win

/-- What is left of the window advertised, up to its furthest edge, now that
`RCV.NXT` may have moved: smoltcp's `last_scaled_window`, measured from the edge recorded
(ADR 0010). smoltcp works the edge out as `remote_last_ack + (remote_last_win
<< remote_win_shift)` and subtracts `RCV.NXT` from it unguarded, which panics
after a SYN|ACK in SYN-SENT when our SYN advertised a zero window or never
went out: the edge it works out is then one short of `RCV.NXT`. The edge
recorded is never behind `RCV.NXT` but for the peer's FIN
(`Socket.receiveSequence`), and this is not asked after the FIN. -/
def lastScaledWindow (s : Socket) : Option UInt16 := do
  let _ ← s.remoteLastAck
  let nextAck := s.remoteSeqNo.add s.rxBuffer.len
  let adjusted := s.advertisedEdge.diff nextAck
  return sat16 (adjusted >>> s.remoteWinShift.toNat)

/-- Bytes sent and not yet acknowledged. smoltcp relies on `SND.UNA ≤ SND.NXT`. -/
def flightSize (s : Socket) : Nat := s.remoteLastSeq.diff s.localSeqNo

/-- What the congestion window still allows. -/
def cwndRemaining (s : Socket) : Nat := s.congestion.window - s.flightSize

/-- The MSS for data from `localAddr`: the smaller of ours and the peer's,
less options. Ours depends on the IP header's length, as the local
address's family gives it, as in smoltcp's `seq_to_transmit` and
`dispatch`. -/
def effectiveMss (s : Socket) (cx : Context) (localAddr : IPAddr) (optionsLen : Nat) : Nat :=
  -- smoltcp's `ip_mtu - ip_header_len - TCP_HEADER_LEN`, which an MTU of
  -- at least 40 for IPv4, or 60 for IPv6, keeps from underflowing.
  let localMss := cx.ipMtu - ipHeaderLen localAddr - tcpHeaderLen
  min localMss s.remoteMss - optionsLen

/-! ## Changing state -/

/-- smoltcp's private `reset`: back to CLOSED, forgetting the connection but
keeping the options (timeout, keep-alive, hop limit, delayed ACK, Nagle,
congestion control and timestamps) and the duplicate-ACK tracking. -/
def reset (s : Socket) : Socket :=
  { s with
    state := .closed
    timer := Timer.new
    rtte := {}
    assembler := s.assembler.clear
    txBuffer := s.txBuffer.clear
    rxBuffer := s.rxBuffer.clear
    rxFinReceived := false
    closeQueued := false
    listenEndpoint := {}
    tuple := none
    localSeqNo := ⟨0⟩
    remoteSeqNo := ⟨0⟩
    remoteLastSeq := ⟨0⟩
    sndMax := ⟨0⟩
    remoteLastAck := none
    remoteLastWin := 0
    advertisedEdge := ⟨0⟩
    remoteWinLen := 0
    sndWl1 := ⟨0⟩
    sndWl2 := ⟨0⟩
    maxSndWnd := 0
    remoteWinScale := none
    remoteWinShift := winShiftFor s.rxBuffer.capacity
    remoteMss := defaultMss
    remoteLastTs := none
    ackDelayTimer := .idle
    challengeAckTimer := ⟨0⟩ }

/-- Listen for a connection on `ep`. Only a closed socket listens: one
already listening is refused like any other open socket, where smoltcp's
`listen` succeeds again on the same endpoint (#103), and so is one in
TIME-WAIT, whose connection still exists (RFC 9293 §3.10.1), where smoltcp's
starts afresh and forgets it (#106). -/
def listen (s : Socket) (ep : ListenEndpoint) : Except ListenError Socket :=
  if ep.port == 0 then .error .unaddressable
  else if s.state != .closed then .error .invalidState
  else .ok { s.reset with listenEndpoint := ep, state := .listen }

/-- Connect to `remote` from `localEp`, choosing the local address when it
is not given. Only a closed socket connects: one in TIME-WAIT is refused, as
`listen` refuses it, where smoltcp's `connect` starts afresh (#106). -/
def connect (s : Socket) (cx : Context) (remote : Endpoint) (localEp : ListenEndpoint) :
    Except ConnectError Socket := do
  if s.state != .closed then throw .invalidState
  if remote.port == 0 || isUnspecified remote.addr then throw .unaddressable
  if localEp.port == 0 then throw .unaddressable
  let addr ← match localEp.addr with
    | some a => if isUnspecified a then throw .unaddressable else pure a
    | none => match cx.sourceAddress remote.addr with
      | some a => pure a
      | none => throw .unaddressable
  -- Both ends of a connection have one family.
  if addr.family != remote.addr.family then throw .unaddressable
  return { s.reset with
    tuple := some { localEp := { addr, port := localEp.port }, remoteEp := remote }
    state := .synSent
    localSeqNo := cx.isn
    remoteLastSeq := cx.isn
    sndMax := cx.isn }

/-- Whether our FIN is owed or in flight: CLOSE has queued it, and it is not
yet acknowledged. -/
def wantsFin (s : Socket) : Bool :=
  match s.state with
  | .finWait1 | .closing | .lastAck => true
  | _ => false

/-- How far past SND.UNA sending has got, a retransmission timeout or not: what
may go again whatever the peer's window (`prepare`, #140). It is 0 if `sndMax`
is behind SND.UNA, which no step leaves it (`checkAck`). -/
def sentLen (s : Socket) : Nat :=
  if SeqNum.sge s.sndMax s.localSeqNo then s.sndMax.diff s.localSeqNo else 0

/-- Whether the peer's window is zero with one octet, or our FIN alone,
outstanding: a zero-window probe whose answer has not come. Our SYN does not
count. The window can also have closed on an octet sent inside it. -/
def probeOutstanding (s : Socket) : Bool :=
  s.state != .synSent && s.state != .synReceived && s.remoteWinLen == 0 &&
    s.sndMax == s.localSeqNo.add 1

/-- The sequence number of an ACK with nothing else in it: SND.NXT (RFC 9293
§3.10.7.4). smoltcp sends it where sending resumes, which a retransmission
timeout rewinds, and a peer that holds what was sent drops it there (#98).

After a zero-window probe it still goes where sending resumes. A peer whose
window refused the octet takes only that number, and one that took the octet
answers with an ACK, as it does the probe (ADR 0026). -/
def ackSeq (s : Socket) : SeqNum :=
  if s.probeOutstanding then s.remoteLastSeq else s.sndMax

/-- Whether our FIN may go with, or after, the last of the text. The FIN takes
the sequence number after the text (RFC 9293 §3.4), and RFC 7323 §2.4 has it
that "The initial transmission MUST be within the window announced by the most
recent <ACK>". One sent before may go again whatever the window (MAY-7).
smoltcp does not look at the window (#130). A FIN alone may also go as the
zero-window probe (`prepare`). -/
def finMayGo (s : Socket) : Bool :=
  s.txBuffer.len < s.remoteWinLen || SeqNum.sgt s.sndMax (s.localSeqNo.add s.txBuffer.len)

/-- The timer `close` leaves. With nothing queued at a zero window, the FIN is
the next probe, and goes at once, as data does (`sendSlice`). -/
def closeTimer (s : Socket) : Timer :=
  if s.remoteWinLen == 0 && s.txBuffer.isEmpty && !s.timer.isRetransmit then
    Timer.setForZeroWindowProbe ⟨0⟩ s.rtte.retransmissionTimeout
  else s.timer

/-- Close the transmit half: send a FIN once the queued data is sent, and the
peer's window has room for it (`finMayGo`).

In SYN-RECEIVED the close is queued until our SYN is acknowledged
(`closeQueued`): the socket keeps sending its SYN|ACK, and moves to
FIN-WAIT-1 when the handshake completes, as RFC 9293 (3.10.4) does with a
CLOSE that has data pending. With none pending, which is always so here,
since nothing can be sent before ESTABLISHED, the RFC sends the FIN at once
and enters FIN-WAIT-1; queuing it sends it one round trip later, after our
SYN, and keeps every state past SYN-RECEIVED one in which our SYN is
acknowledged, which `sentFlags` and `sendSequence` rely on. smoltcp moves to
FIN-WAIT-1 at once, without tracking the SYN: a SYN|ACK not yet sent, or
lost, is replaced by a FIN at our ISN, and the peer's ACK of the SYN is
taken for the ACK of a FIN never sent, so the FIN never goes (#35, ADR
0014). -/
def close (s : Socket) : Socket :=
  match s.state with
  | .listen | .synSent => { s with state := .closed }
  | .synReceived => { s with closeQueued := true }
  | .established => { s with state := .finWait1, timer := s.closeTimer }
  | .closeWait => { s with state := .lastAck, timer := s.closeTimer }
  | _ => s

/-- What CLOSE answers, as RFC 9293 §3.10.4 gives it, where smoltcp's `close`
answers nothing. In CLOSED, "error: connection does not exist"; in CLOSING,
LAST-ACK and TIME-WAIT, "Respond with "error: connection closing"". In
FIN-WAIT-1 and FIN-WAIT-2, "Strictly speaking, this is an error ... An "ok"
response would be acceptable, too, as long as a second FIN is not emitted":
`close` answers ok there, as it does with a close already queued in
SYN-RECEIVED. Where this answers an error, `close` changes nothing. -/
def closeErrorCheck (s : Socket) : Except CloseError Unit :=
  match s.state with
  | .closed => .error .invalidState
  | .closing | .lastAck | .timeWait => .error .closing
  | _ => .ok ()

theorem close_of_closeErrorCheck {s : Socket} {e : CloseError} (h : s.closeErrorCheck = .error e) :
    s.close = s := by
  simp only [closeErrorCheck] at h
  simp only [close]
  split at h <;> simp_all

/-- Abort: the next dispatch sends an RST at SND.NXT, "<SEQ=SND.NXT><CTL=RST>"
(RFC 9293 §3.10.5), which is `sndMax`: the ISS if our SYN has not gone. smoltcp
sends it at `remote_last_seq`, which a retransmission timeout rewinds (#107). -/
def abort (s : Socket) : Socket := { s with state := .closed }

/-- What ABORT answers, as RFC 9293 §3.10.5 gives it, where smoltcp's `abort`
answers nothing: "error: connection does not exist" in CLOSED, whether or
not an earlier abort's RST is still to go, and ok in every other state.
Where this answers an error, `abort` changes nothing. -/
def abortErrorCheck (s : Socket) : Except AbortError Unit :=
  match s.state with
  | .closed => .error .invalidState
  | _ => .ok ()

theorem abort_of_abortErrorCheck {s : Socket} {e : AbortError} (h : s.abortErrorCheck = .error e) :
    s.abort = s := by
  have hc : s.state = .closed := by
    simp only [abortErrorCheck] at h
    split at h
    · assumption
    · cases h
  cases s
  cases hc
  rfl

/-- Queue `data` to send, returning how much fit. -/
def sendSlice (s : Socket) (data : ByteArray) : Except SendError (Socket × Nat) :=
  if !s.maySend then .error .invalidState
  else
    let (tx, size) := s.txBuffer.enqueueSlice data
    let s' := { s with txBuffer := tx }
    if size == 0 then .ok (s', size)
    else
      -- An idle connection's last-heard time would be stale: start the
      -- timeout from the first transmission instead.
      let s' := if s.txBuffer.len == 0 then { s' with remoteLastTs := none } else s'
      -- Data waiting on a zero window: start probing. smoltcp has no time
      -- here and uses instant 0, so the first probe goes at once.
      let s' :=
        if s'.remoteWinLen == 0 && s'.timer.isIdle then
          { s' with timer := Timer.setForZeroWindowProbe ⟨0⟩ s'.rtte.retransmissionTimeout }
        else s'
      .ok (s', size)

def recvErrorCheck (s : Socket) : Except RecvError Unit :=
  if !s.mayRecv then
    if s.rxFinReceived then .error .finished else .error .invalidState
  else .ok ()

/-- smoltcp's `recv`: `f` is offered the received bytes that are contiguous in
the buffer and answers how many it takes, and a result. -/
def recv {α : Type} (s : Socket) (f : ByteArray → Nat × α) : Except RecvError (Socket × α) := do
  s.recvErrorCheck
  let (size, result) := f s.rxBuffer.offered
  let (rx, taken) := s.rxBuffer.dequeueMany size
  return ({ s with rxBuffer := rx, remoteSeqNo := s.remoteSeqNo.add taken.size }, result)

/-- Dequeue up to `n` received bytes. -/
def recvSlice (s : Socket) (n : Nat) : Except RecvError (Socket × ByteArray) := do
  s.recvErrorCheck
  let (rx, data) := s.rxBuffer.dequeueSlice n
  return ({ s with rxBuffer := rx, remoteSeqNo := s.remoteSeqNo.add data.size }, data)

/-- Up to `n` received bytes that are contiguous in the buffer, left queued. -/
def peek (s : Socket) (n : Nat) : Except RecvError ByteArray := do
  s.recvErrorCheck
  return s.rxBuffer.getAllocated 0 n

/-- Up to `n` received bytes, left queued. Unlike `peek`, smoltcp does not
check the state here, so this never fails. -/
def peekSlice (s : Socket) (n : Nat) : Except RecvError ByteArray :=
  .ok (s.rxBuffer.readAllocated 0 n)

/-! ## Options -/

def setTimeout (s : Socket) (d : Option Duration) : Socket := { s with timeout := d }

def setAckDelay (s : Socket) (d : Option Duration) : Socket := { s with ackDelay := d }

def setNagleEnabled (s : Socket) (enabled : Bool) : Socket := { s with nagle := enabled }

/-- Setting an interval on an idle connection starts the keep-alive timer
at instant 0, so the first keep-alive goes at the next dispatch. -/
def setKeepAlive (s : Socket) (interval : Option Duration) : Socket :=
  let s := { s with keepAlive := interval }
  if interval.isSome then { s with timer := s.timer.setKeepAlive } else s

/-- smoltcp panics on a hop limit of 0. Here it is refused and the socket
left as it was. -/
def setHopLimit (s : Socket) (hopLimit : Option UInt8) : Socket :=
  if hopLimit == some 0 then s else { s with hopLimit }

/-- Switch congestion control, starting the new one afresh. -/
def setCongestionControl (s : Socket) (c : CongestionControl) : Socket :=
  match c with
  | .none => { s with congestion := .none }
  | .reno => { s with congestion := .reno {} }

/-- smoltcp's `set_tsval_generator`, given or not given a generator. -/
def setTimestamps (s : Socket) (enabled : Bool) : Socket := { s with timestampsEnabled := enabled }

end Socket

end Smollet.TCP
