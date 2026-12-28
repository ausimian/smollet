import Smollet.Seq
import Smollet.Time
import Std.Net.Addr

/-!
# RFC 9293's event processing

RFC 9293 §3.10 as an executable relation: the abstract machine M4's
refinement is stated against (ADR 0017). `next rs t l` lists every TCB the
spec may reach from `t` on the label `l`, with the relaxations `rs`
enabled, and `Step rs t l t'` is membership in that list. Nothing at run
time calls this module. It is written to be read beside the RFC, and
imports `Smollet.Seq` and `Smollet.Time`, not the engine.

## What a label carries

A label is one event of §3.10 at an instant: a user call with its result,
a segment that arrives, a segment sent, or a timeout. Every choice the RFC
leaves open that a label can show is in the label: the ISS, the segment
sent, the octets a SEND queued and a RECEIVE returned, and the result of
each call. `next` checks the label against the TCB, and lists more than
one successor only for a choice no label shows: whether an out-of-order
segment is held (SHLD-31), and the alternatives below that the RFC allows
on arrival.

## Sending

Where §3.10 says "send" in answer to an event, the spec does not send:
the segment is owed (ADR 0017). A separate step, `Event.transmit`, emits a
segment the TCB allows:

- in SYN-SENT, our SYN; while our SYN is unacknowledged in another state,
  our SYN,ACK;
- in SYN-RECEIVED and the synchronized states, a segment acknowledging
  RCV.NXT, carrying any queued octets from SND.UNA up to SND.NXT again
  (a retransmission, MAY-7), new octets from SND.NXT within SND.UNA +
  SND.WND, or a single new octet when SND.WND is zero (a zero-window
  probe, MUST-36), and our FIN after the last queued octet once CLOSE has
  queued it, which the window holds for as it does for an octet (#130); or
  a keep-alive, at SND.NXT − 1 (§3.8.4);
- an RST that an event owes, recorded in `Tcb.owed`, because the TCB that
  owed it may be gone by the time it goes.

ACKs, SYNs and FINs are never recorded as owed: the TCB's state allows
them at any time, so owing one would allow nothing more. The spec is about
safety alone (ADR 0003), so a segment owed and never sent looks like one
the network lost.

## What the spec leaves open

It allows every choice of when to send and how much (Nagle, SHLD-7, and
silly window syndrome avoidance), when to acknowledge (SHLD-18), the
congestion window (RFC 5681) and the timers' values (RFC 6298), and checks
no timestamp or SACK option (RFC 7323 §3–5, RFC 2018): `Seg` has no field
for them. The window it advertises is checked only against SHLD-14 (below).

## Readings

Where the RFC's text needs a reading, the spec takes one, and says so at
the clause. The main ones:

- **RFC 5961.** §3.10.7.4 gives RFC 5961's RST check to "stacks
  implementing the protection described in RFC 5961", and RFC 793's to
  the rest: an RST in the window but not at RCV.NXT draws a challenge ACK,
  or resets the connection. Both are allowed. The SYN check is RFC
  5961's: a SYN in a synchronized state draws a challenge ACK. In
  SYN-RECEIVED after a passive OPEN one in the window returns to LISTEN, and
  one before it may be trimmed off, or the segment dropped. RFC 5961's
  ACK check (MAY-12) is allowed and not required: an ACK more than
  MAX.SND.WND below SND.UNA may discard the segment, or be ignored.
- **Segments out of order.** The RST, SYN and ACK of every acceptable
  segment are processed at once, as RFC 5961's checks presume, and only
  its text is held for later (SHLD-31), or dropped: RFC 1122 §4.2.2.20
  says holding "is not strictly required". A FIN after a hole is never
  held. Dropping it is allowed as dropping the segment is.
- **A zero window.** "If the RCV.WND is zero, no segments will be
  acceptable, but special allowance should be made to accept valid ACKs,
  URGs, and RSTs" (§3.10.7.4). For an RST this is a MUST: "A TCP receiver
  MUST process the RST and URG fields of all incoming segments, even when
  the receive window is zero (MUST-66)" (§3.4). So an RST at RCV.NXT resets
  the connection, with text or without. Any other segment at RCV.NXT may be
  dropped, or processed with its text and FIN trimmed off: for ACKs the
  "should" carries no requirement ID.
- **An RST's sequence number.** "In all states except SYN-SENT, all reset
  (RST) segments are validated by checking their SEQ fields. A reset is
  valid if its sequence number is in the window" (§3.5.3). An RST may carry
  text (SHLD-2), and Table 6 would accept or refuse it by where the text
  lies. So the first step tests an RST by SEG.SEQ alone.
- **TIME-WAIT's timer.** The RFC restarts it on "a retransmission of the
  remote FIN" (§3.10.7.4, fifth step), with no requirement ID. TIME-WAIT
  lasts 2×MSL with the restart or without it, so either is allowed. The FIN
  lies before RCV.NXT, so this is decided where the first step drops it. The
  same choice is allowed for any other segment dropped there, except an RST,
  and for a second FIN in the window (the eighth step). Nothing else of
  ESTABLISHED's processing of the ACK applies in TIME-WAIT.
- **A second FIN**, in the window after the peer's FIN was received, is
  ignored, and the rest of its segment is processed. Read literally, the
  eighth step would "advance RCV.NXT over the FIN" again, though the peer's
  stream has already ended.
- **Unread octets after an RST.** "All segment queues should be flushed"
  (§3.10.7.4, second step) carries no requirement ID. The octets received
  and not yet read may be flushed, or kept for a RECEIVE to return in
  CLOSED: they arrived in order before the RST.
- **SND.NXT before our SYN goes.** An OPEN, and a SYN in LISTEN, "send" our
  SYN and set SND.NXT to ISS + 1 in one breath (§3.10.1, §3.10.7.2). Here the
  SYN goes in a step of its own, and SND.NXT is the ISS until it does. So an
  ACK of ISS + 1 that arrives first is above SND.NXT, and draws the reset
  §3.5.2 asks for a segment that "acknowledges something not yet sent".
- **The RST of an ABORT** (§3.10.5) is given as `<SEQ=SND.NXT><CTL=RST>`.
  It may also carry an ACK of RCV.NXT, or a window: §3.10.7.4 checks the
  RST bit before the ACK field, so a peer in a synchronized state reads
  neither, and §3.5.2 asks only that a reset's sequence number be one the
  peer accepts. An RST that answers a segment, `<SEQ=SEG.ACK><CTL=RST>`,
  carries neither.
- **Overlapping text.** "When a segment overlaps other already received
  segments, we reconstruct the segment to contain just the new data"
  (§3.10): an octet already held is kept, and a later copy of it ignored.
  The sentence describes "a natural way to think about processing incoming
  segments" and has no requirement ID. A peer that follows the RFC never
  sends two different octets with one sequence number. So a segment may
  also replace the octets it overlaps.
- **The receive window.** RCV.NXT + RCV.WND is the furthest right edge
  advertised. §3.10.7.4 asks that "the total of RCV.NXT and RCV.WND
  should not be reduced", and RFC 7323 §2.4 that "the receiver MUST honor,
  as in window, any segment that would have been in window for any <ACK>
  sent by the receiver". A segment advertising a smaller window does not
  move the edge left; SHLD-14 allows it only when window scaling's
  granularity forces it (RFC 7323 §2.4), less than 2 ^ Rcv.Wind.Shift
  octets short of the edge. A SYN,ACK sent again is the exception. Its window
  field "MUST NOT be scaled" (RFC 7323 §2.2), so it holds at most 65,535, and
  an ACK sent before it may have offered more. So a SYN,ACK may always offer
  65,535.
- **The window scale offered.** RFC 7323 §2.1: "hence the window scale is
  fixed in each direction when a connection is opened". The peer may take
  any copy of our SYN. So a SYN sent again offers what the first did,
  the option left out if it was. RFC 7323 forbids no other choice in so many
  words. A SYN,ACK that follows a SYN of ours, in a simultaneous open,
  offers what that SYN did, but nothing if the peer's SYN carried no option
  (§2.2): then neither side scales.
- **SND.WND from a SYN.** In SYN-SENT a SYN,ACK sets SND.WND, SND.WL1 and
  SND.WL2, as RFC 1122 §4.2.2.20 (c) corrects RFC 793 and RFC 9293 left
  out. In LISTEN no RFC sets them: SND.WND is unset (`none`) until the
  ACK that completes the handshake sets all three (RFC 1122 §4.2.2.20 (f)).

## Left out

- Urgent data. smollet ignores URG and the urgent pointer and never sends
  them (ADR 0018): `Seg` has no URG, and the TCB no SND.UP or RCV.UP. The
  spec, like the engine, delivers urgent octets in line.
- The PUSH flag (MAY-15 to MAY-17), Diffserv and security/compartment
  checks, which the spec never fails.
- §3.10.7.1, a segment for a CLOSED connection, which is the interface's,
  and the choice of the ISS (RFC 6528), which the label gives.
- Reopening a connection from TIME-WAIT on a new SYN (MAY-2), and data on
  a SYN we send (RFC 7413).
-/

namespace Smollet.Spec

open Std.Net (IPAddr)

/-! ## States and endpoints -/

/-- The connection states of RFC 9293 §3.3.2. CLOSED is "no TCB". -/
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

namespace State

/-- The synchronized states of §3.5: those after ESTABLISHED is reached. -/
def synchronized : State → Bool
  | .established | .finWait1 | .finWait2 | .closeWait | .closing | .lastAck | .timeWait => true
  | _ => false

/-- The states in which CLOSE has queued our FIN, and the FIN is not yet
acknowledged. -/
def finQueued : State → Bool
  | .finWait1 | .closing | .lastAck => true
  | _ => false

/-- The states reached after the peer's FIN. -/
def finReceived : State → Bool
  | .closeWait | .closing | .lastAck | .timeWait => true
  | _ => false

/-- The states in which segment text is delivered (§3.10.7.4, seventh step). -/
def takesText : State → Bool
  | .established | .finWait1 | .finWait2 => true
  | _ => false

end State

/-- A socket: an address and a port. -/
structure Endpoint where
  addr : IPAddr
  port : UInt16
  deriving DecidableEq, Inhabited

/-- The local socket of a passive OPEN: a port, and an address unless any
of the host's will do. The SYN that arrives fills the address in
(§3.10.7.2). -/
structure LocalSocket where
  addr : Option IPAddr := none
  port : UInt16 := 0
  deriving DecidableEq, Inhabited

/-- Whether `e` is the local socket, or one of the endpoints it stands for. -/
def LocalSocket.matches (l : LocalSocket) (e : Endpoint) : Bool :=
  l.port == e.port && l.addr.all (· == e.addr)

/-! ## Segments -/

/-- A segment, as §3.10 reads one: SEG.SEQ, SEG.ACK (with the ACK bit),
the SYN, FIN and RST bits, SEG.WND as it went on the wire, the MSS and
window-scale options, and the text. Unlike the wire format, a segment may
carry several control bits at once, and the spec processes them as the RFC
does. -/
structure Seg where
  seq : SeqNum
  /-- SEG.ACK, if the ACK bit is set. -/
  ack : Option SeqNum := none
  syn : Bool := false
  fin : Bool := false
  rst : Bool := false
  /-- SEG.WND, unscaled. -/
  wnd : UInt16 := 0
  /-- The MSS option (§3.2, MUST-14). -/
  mss : Option UInt16 := none
  /-- The window-scale option's shift.cnt (RFC 7323 §2.2). -/
  wscale : Option UInt8 := none
  text : List UInt8 := []
  deriving DecidableEq, Repr, Inhabited

/-- SEG.LEN: the octets of text, and one each for SYN and FIN (§3.4). -/
def Seg.len (s : Seg) : Nat :=
  s.text.length + (if s.syn then 1 else 0) + (if s.fin then 1 else 0)

/-- A segment between two sockets. -/
structure Packet where
  src : Endpoint
  dst : Endpoint
  seg : Seg
  deriving DecidableEq, Inhabited

/-- Whether `p` is the segment owed as `q`. The RST of an abandoned
connection is owed with the ACK it may carry (`Tcb.oweReset`): it may go
without it, and with any window (the module's note). Any other goes as it is
owed. -/
def Packet.pays (p q : Packet) : Bool :=
  p == q ||
    (q.seg.rst && q.seg.ack.isSome && (p.seg.ack.isNone || p.seg.ack == q.seg.ack) &&
      p == { q with seg := { q.seg with ack := p.seg.ack, wnd := p.seg.wnd } })

/-- `<SEQ=seq><CTL=RST>`, answering `p`. -/
def Packet.resetFor (p : Packet) (seq : SeqNum) : Packet :=
  { src := p.dst, dst := p.src, seg := { seq, rst := true } }

/-- The send MSS assumed without an MSS option: 536 for IPv4 and 1220 for
IPv6 (§3.7.1, MUST-15). -/
def defaultSendMss : IPAddr → Nat
  | .v4 _ => 536
  | .v6 _ => 1220

/-- The send MSS a SYN from `src` gives (§3.7.1). -/
def Seg.sendMss (s : Seg) (src : IPAddr) : Nat :=
  match s.mss with
  | some m => m.toNat
  | none => defaultSendMss src

/-- The peer's window scale, from its SYN. "If a Window Scale option is
received with a shift.cnt value larger than 14, the TCP ... MUST use 14
instead of the specified value" (RFC 7323 §2.3). -/
def Seg.scale (s : Seg) : Option Nat := s.wscale.map fun c => min c.toNat 14

/-- The maximum segment lifetime: "For this specification the MSL is taken
to be 2 minutes" (§3.4.2). -/
def msl : Duration := .ofMillis 120000

/-! ## The TCB -/

/-- How a connection was opened. "A TCP implementation MUST keep track of
whether a connection has reached SYN-RECEIVED state as the result of a
passive OPEN or an active OPEN" (§3.5, MUST-11). A passive one keeps the
local socket it listened on, to return to LISTEN. -/
inductive Origin where
  | passive (listen : LocalSocket)
  | active
  deriving DecidableEq, Inhabited

/-- The transmission control block: §3.3.1's variables, with what §3.10
needs beside them. SND.UP and RCV.UP are left out (ADR 0018). Every field
has a default, and a CLOSED TCB is the default but for the segments owed
and any octets kept unread.

Sequence space on the send side: SND.UNA is our ISS until our SYN is
acknowledged (`synAcked`), and the queued octets start just after the SYN.
Our FIN, once queued, follows the last queued octet (`dataEnd`). -/
structure Tcb where
  state : State := .closed
  origin : Origin := .active
  /-- The local socket. Its address is set once a connection is specified. -/
  localSocket : LocalSocket := {}
  /-- The remote socket, unspecified in LISTEN. -/
  remote : Option Endpoint := none
  iss : SeqNum := ⟨0⟩
  irs : SeqNum := ⟨0⟩
  sndUna : SeqNum := ⟨0⟩
  /-- SND.NXT: the highest sequence number sent, plus one. A retransmission
  never moves it back. -/
  sndNxt : SeqNum := ⟨0⟩
  /-- SND.WND, scaled, in octets from SND.UNA; unset until the peer's
  window is first taken. -/
  sndWnd : Option Nat := none
  sndWl1 : SeqNum := ⟨0⟩
  sndWl2 : SeqNum := ⟨0⟩
  /-- MAX.SND.WND: "the largest window that the local sender has ever
  received from its peer (subject to window scaling)", which bounds RFC
  5961's ACK check (§3.10.7.4, MAY-12). -/
  maxSndWnd : Nat := 0
  rcvNxt : SeqNum := ⟨0⟩
  /-- RCV.WND: from RCV.NXT to the furthest right edge advertised. Before
  RCV.NXT is known (SYN-SENT), the window our SYN advertised. -/
  rcvWnd : Nat := 0
  /-- Whether our SYN has been acknowledged: SND.UNA > ISS, kept as a flag
  because the comparison wraps after 2³² octets. -/
  synAcked : Bool := false
  /-- The send MSS (§3.7.1): from the peer's SYN, or the default. -/
  sndMss : Nat := 536
  /-- The shift.cnt of the peer's SYN, if it carried a window-scale option. -/
  peerScale : Option Nat := none
  /-- The shift.cnt of our SYN, if it carried one. -/
  ourScale : Option Nat := none
  /-- The octets queued to send that are not yet acknowledged, from the
  first after our SYN. -/
  sendQueue : List UInt8 := []
  /-- A CLOSE in SYN-RECEIVED waits for ESTABLISHED (§3.10.4). -/
  closeQueued : Bool := false
  /-- Octets received in order and not yet returned by a RECEIVE: the last
  is just before RCV.NXT, or the peer's FIN. A deleted TCB may keep them for
  a RECEIVE in CLOSED (the module's note on an RST, and the relaxation
  `unreadOutlastsClose`). -/
  received : List UInt8 := []
  /-- Octets held out of order, by their distance from RCV.NXT: `none` for
  an octet not yet received. It never ends in `none`. Once text is taken,
  it starts with `none` or is empty: the octets at RCV.NXT are delivered.
  Before then, a simultaneous open may hold the text of the peer's SYN at
  RCV.NXT itself (§3.10.7.3). -/
  held : List (Option UInt8) := []
  /-- RSTs owed, each to go in a send step. -/
  owed : List Packet := []
  /-- When TIME-WAIT began, or last restarted. -/
  timeWaitFrom : Instant := ⟨0⟩
  deriving DecidableEq, Inhabited

/-! ## Errors, relaxations and timeouts -/

/-- A user call's errors, as §3.10 words them. -/
inductive Error where
  /-- "error: connection illegal for this process" -/
  | connectionIllegal
  /-- "error: remote socket unspecified" -/
  | remoteSocketUnspecified
  /-- "error: insufficient resources" -/
  | insufficientResources
  /-- "error: connection already exists" -/
  | connectionAlreadyExists
  /-- "error: connection does not exist" -/
  | connectionDoesNotExist
  /-- "error: connection closing" -/
  | connectionClosing
  deriving DecidableEq, Repr, Inhabited

/-- The errors every call may return in CLOSED (§3.10.2–§3.10.6). -/
def Error.noConnection : Error → Bool
  | .connectionDoesNotExist | .connectionIllegal => true
  | _ => false

/-- The relaxations: departures from RFC 9293 that smollet keeps for good,
each with the ADR that keeps it (ADR 0013, ADR 0017). A relaxed clause
applies only when its relaxation is enabled. -/
inductive Relaxation where
  /-- **A close in SYN-RECEIVED waits for the ACK of our SYN** (ADR 0014,
  #35). §3.10.4: "If no SENDs have been issued and there is no pending
  data to send, then form a FIN segment and send it, and enter FIN-WAIT-1
  state; otherwise, queue for processing after entering ESTABLISHED
  state." Relaxed, CLOSE in SYN-RECEIVED always queues, and the queued
  close is carried out once the segment that acknowledges our SYN has been
  processed: to FIN-WAIT-1, or to LAST-ACK if that segment carried the
  peer's FIN. Strictly, with no data pending, CLOSE enters FIN-WAIT-1 at
  once, and a FIN that arrives with the ACK of our SYN alone then leads to
  CLOSING (§3.10.7.4, eighth step). -/
  | closeAfterSynAcked
  /-- **SYN-RECEIVED checks the ACK before the sequence number** (ADR
  0019). §3.10.7.4 checks the sequence number first, and answers a segment
  out of the window with an ACK; only an acceptable one reaches the fifth
  step, where an unacceptable ACK draws `<SEQ=SEG.ACK><CTL=RST>`. §3.5.2,
  "Reset Generation", gives the reset with no window condition: "If the
  connection is in any non-synchronized state (LISTEN, SYN-SENT,
  SYN-RECEIVED), and the incoming segment acknowledges something not yet
  sent (the segment carries an unacceptable ACK) ... a reset is sent."
  Relaxed, in SYN-RECEIVED a segment that is not an RST and carries an
  ACK outside SND.UNA < SEG.ACK =< SND.NXT owes `<SEQ=SEG.ACK><CTL=RST>`
  and is dropped, before any other check: out of the window, and with a
  SYN, which strictly returns the connection to LISTEN. -/
  | resetBadAckInSynReceived
  /-- **Text on a SYN,ACK is dropped** (ADR 0020). §3.10.7.3, SYN-SENT, on
  a SYN that acknowledges ours: "If there are other controls or text in
  the segment, then continue processing at the sixth step under Section
  3.10.7.4". Relaxed, the text is dropped and not acknowledged, so the
  peer sends it again. -/
  | synAckTextDropped
  /-- **The peer's MSS has a floor** (ADR 0021). §3.7.1: "SendMSS is the
  MSS value received from the remote host", and the effective send MSS
  "MUST be the smaller (MUST-16) of the send MSS ... and the largest
  transmission size permitted by the IP layer". Relaxed, an MSS option
  below 48 is taken as 48, as Linux's `TCP_MIN_SND_MSS` is, and one of 0
  as absent, so that the send MSS is the default of MUST-15. -/
  | peerMssFloor
  /-- **Unread octets outlast the connection** (ADR 0022). §3.10.3 answers a
  RECEIVE in CLOSING, LAST-ACK and TIME-WAIT with "error: connection
  closing", though in CLOSE-WAIT "RECEIVEs must be satisfied by data already
  on hand", and once the TCB is deleted there is no connection to
  receive from. Relaxed, a RECEIVE returns the octets on hand in CLOSING,
  LAST-ACK and TIME-WAIT, and in CLOSED after the ACK of our FIN in
  LAST-ACK, a user timeout or an ABORT. The end of TIME-WAIT still drops
  them. After an RST they may be kept without it (the module's note). -/
  | unreadOutlastsClose
  /-- **Abandoning a connection sends an RST** (ADR 0023). §3.10.5 sends one
  for an ABORT in SYN-RECEIVED to CLOSE-WAIT alone: in SYN-SENT, CLOSING,
  LAST-ACK and TIME-WAIT it deletes the TCB and sends nothing. §3.10.4
  sends none for a CLOSE in SYN-SENT, and §3.10.8 none when the user
  timeout expires. Relaxed, an ABORT owes `<SEQ=SND.NXT><CTL=RST>` in every
  state with a remote socket, a CLOSE does in SYN-SENT, and an expired user
  timeout may in any state. -/
  | resetOnAbandon
  /-- **An active OPEN in LISTEN is refused** (ADR 0024). §3.10.1, LISTEN
  STATE: "If the OPEN call is active and the remote socket is specified,
  then change the connection from passive to active". Relaxed, it may
  answer "error: connection already exists", as every later state does. -/
  | activeOpenInListenRefused
  /-- **SEND and RECEIVE are refused before ESTABLISHED** (ADR 0025).
  §3.10.2 queues a SEND in SYN-SENT and SYN-RECEIVED "for transmission
  after entering ESTABLISHED state", and §3.10.3 queues a RECEIVE in
  LISTEN, SYN-SENT and SYN-RECEIVED "for processing after entering
  ESTABLISHED state". Relaxed, both may be refused there, with the error
  the RFC gives a call it does not allow, "connection illegal for this
  process". -/
  | callsRefusedBeforeEstablished
  /-- **An ACK after a zero-window probe may go before the probe's octet**
  (ADR 0026). §3.10.7.4 sends every ACK at SND.NXT, one past the octet, where
  a peer whose zero window refused it takes no segment. Relaxed, once
  synchronized, while SND.WND is zero and one sequence number is
  outstanding, an ACK may go at SND.UNA too. The TCB does not say whether a
  probe sent what is outstanding, so an octet or a FIN on which the window
  has since closed counts as well. -/
  | ackBeforeProbe
  /-- **A FIN just past the receive window is taken** (ADR 0027). Such a FIN
  is at RCV.NXT + RCV.WND. §3.10.7.4 counts it in the segment's length when it
  tests the segment (Table 6), and trims it off with whatever else lies
  "outside the window (including SYN and FIN)". Relaxed, the peer's first FIN
  is not trimmed off there, and a segment that Table 6 refuses only because of
  that FIN may be processed. Taking it puts RCV.NXT one past the window
  advertised, and leaves RCV.WND at 0. -/
  | finPastWindow
  deriving DecidableEq, Repr, Inhabited

/-- The timeouts of §3.10.8. -/
inductive Timeout where
  | user
  | retransmission
  | timeWait
  deriving DecidableEq, Repr, Inhabited

namespace Tcb

/-- The sequence number of the first queued octet: just after our SYN. -/
def dataStart (t : Tcb) : SeqNum := if t.synAcked then t.sndUna else t.iss.add 1

/-- Just past the last queued octet: our FIN's sequence number, once CLOSE
queues one. -/
def dataEnd (t : Tcb) : SeqNum := t.dataStart.add t.sendQueue.length

/-- Snd.Wind.Shift: the peer's shift, if both SYNs carried the option, and
otherwise zero (RFC 7323 §2.3). -/
def sndShift (t : Tcb) : Nat :=
  match t.peerScale, t.ourScale with
  | some s, some _ => s
  | _, _ => 0

/-- Rcv.Wind.Shift: ours, if both SYNs carried the option, and otherwise
zero (RFC 7323 §2.3). -/
def rcvShift (t : Tcb) : Nat :=
  match t.peerScale, t.ourScale with
  | some _, some r => r
  | _, _ => 0

/-- The local socket as an endpoint, once its address is set. -/
def localEndpoint (t : Tcb) : Option Endpoint :=
  t.localSocket.addr.map fun a => { addr := a, port := t.localSocket.port }

/-- Whether `p` comes from the remote socket to the local one. -/
def receives (t : Tcb) (p : Packet) : Bool :=
  t.remote == some p.src && t.localEndpoint == some p.dst

/-- Whether `p` goes from the local socket to the remote one. -/
def sends (t : Tcb) (p : Packet) : Bool :=
  t.localEndpoint == some p.src && t.remote == some p.dst

/-- "Delete the TCB, enter the CLOSED state": everything but the segments
owed, which are on their way out. -/
def deleted (t : Tcb) : Tcb := { owed := t.owed }

/-- `deleted`, but with the octets received and not yet read kept for a
RECEIVE in CLOSED. -/
def deletedKeepingUnread (t : Tcb) : Tcb := { owed := t.owed, received := t.received }

/-- `deleted`, or, relaxed (`unreadOutlastsClose`), with the unread octets
kept. -/
def deletedWith (rs : List Relaxation) (t : Tcb) : Tcb :=
  if rs.contains .unreadOutlastsClose then t.deletedKeepingUnread else t.deleted

/-- A TCB in LISTEN on `l`. -/
def listening (l : LocalSocket) (owed : List Packet) : Tcb :=
  { state := .listen, localSocket := l, origin := .passive l, owed }

/-- Owe `p`. -/
def owe (t : Tcb) (p : Packet) : Tcb := { t with owed := t.owed ++ [p] }

/-- Owe `<SEQ=seq><CTL=RST>` to the remote socket, if the connection has
one, with the ACK it may carry: RCV.NXT, which is 0 until the peer's SYN
arrives. -/
def oweReset (t : Tcb) (seq : SeqNum) : Tcb :=
  match t.localEndpoint, t.remote with
  | some l, some r => t.owe { src := l, dst := r, seg := { seq, ack := some t.rcvNxt, rst := true } }
  | _, _ => t

/-- Record a window advertised `wnd` octets past RCV.NXT, `granule` being
the octets one unit of the window field stands for. "A TCP receiver SHOULD
NOT shrink the window, i.e., move the right window edge to the left"
(§3.8.6, SHLD-14), but with window scaling it may have to, by less than
the granule (RFC 7323 §2.4); none if it shrinks more. The edge itself
never moves left: RCV.WND keeps the furthest edge advertised (RFC 7323
§2.4, "The receiver MUST honor, as in window, any segment that would have
been in window for any <ACK> sent"). -/
def advertise (t : Tcb) (wnd granule : Nat) : Option Tcb :=
  if wnd + granule ≤ t.rcvWnd then none else some { t with rcvWnd := max t.rcvWnd wnd }

/-- Take the peer's window: SND.WND <- `wnd`, SND.WL1 <- `wl1`, SND.WL2 <-
`wl2`, and MAX.SND.WND rises to it. -/
def takeWindow (t : Tcb) (wnd : Nat) (wl1 wl2 : SeqNum) : Tcb :=
  { t with sndWnd := some wnd, maxSndWnd := max t.maxSndWnd wnd, sndWl1 := wl1, sndWl2 := wl2 }

/-! ## User calls (§3.10.1–§3.10.6)

Each call's label carries its result, and the call is allowed only with a
result the RFC gives it in the TCB's state. -/

/-- A passive OPEN on `l` (§3.10.1). Only CLOSED creates a TCB. LISTEN's
clause covers an active OPEN only; a passive OPEN there, as in every state
but CLOSED, has "error: connection already exists". -/
def openPassive (t : Tcb) (l : LocalSocket) : Except Error Unit → List Tcb
  | .ok () => if t.state == .closed then [listening l t.owed] else []
  | .error e =>
    match t.state, e with
    | .closed, .connectionIllegal | .closed, .insufficientResources => [t]
    | .closed, _ => []
    | _, .connectionAlreadyExists => [t]
    | _, _ => []

/-- An active OPEN from `localEp` to `remote`, with initial send sequence
number `iss` (§3.10.1). From CLOSED, and from LISTEN, which "change[s] the
connection from passive to active", it sets SND.UNA to ISS and enters
SYN-SENT, where our SYN may go; SND.NXT is the ISS until it does. Relaxed
(`activeOpenInListenRefused`), LISTEN may refuse it as "connection already
exists". -/
def openActive (rs : List Relaxation) (t : Tcb) (localEp : Endpoint) (remote : Option Endpoint) (iss : SeqNum) :
    Except Error Unit → List Tcb
  | .ok () =>
    match remote with
    | none => []
    | some r =>
      let synSent : Tcb :=
        { state := .synSent, origin := .active,
          localSocket := { addr := some localEp.addr, port := localEp.port }, remote := some r,
          iss, sndUna := iss, sndNxt := iss, sndMss := defaultSendMss r.addr,
          owed := t.owed }
      match t.state with
      | .closed => [synSent]
      | .listen => if t.localSocket.matches localEp then [synSent] else []
      | _ => []
  | .error e =>
    match t.state, e with
    | .closed, .remoteSocketUnspecified | .listen, .remoteSocketUnspecified =>
      if remote.isNone then [t] else []
    | .closed, .connectionIllegal | .closed, .insufficientResources
    | .listen, .insufficientResources => [t]
    | .listen, .connectionAlreadyExists =>
      if rs.contains .activeOpenInListenRefused then [t] else []
    | .closed, _ | .listen, _ => []
    | _, .connectionAlreadyExists => [t]
    | _, _ => []

/-- A SEND that queued `data` (§3.10.2). The label carries the octets the
call took: a call that takes part of its buffer is a SEND of that part.

- CLOSED: "connection does not exist".
- LISTEN: the passive OPEN left the remote socket unspecified, so "remote
  socket unspecified".
- SYN-SENT and SYN-RECEIVED queue the data for after ESTABLISHED, and
  ESTABLISHED and CLOSE-WAIT segmentize it; here all four queue it, and
  the send step sends it. Each may answer "insufficient resources".
- Once CLOSE is called, in the closing states and in SYN-RECEIVED with the
  close queued, "connection closing".
- Relaxed (`callsRefusedBeforeEstablished`), SYN-SENT and SYN-RECEIVED may
  refuse it. -/
def send (rs : List Relaxation) (t : Tcb) (data : List UInt8) : Except Error Unit → List Tcb
  | .ok () =>
    match t.state with
    | .synSent | .synReceived | .established | .closeWait =>
      if t.closeQueued then [] else [{ t with sendQueue := t.sendQueue ++ data }]
    | _ => []
  | .error e =>
    match t.state, e with
    | .closed, e => if e.noConnection then [t] else []
    | .listen, .remoteSocketUnspecified | .listen, .insufficientResources => [t]
    | .synSent, .insufficientResources | .established, .insufficientResources
    | .closeWait, .insufficientResources => [t]
    | .synSent, .connectionIllegal =>
      if rs.contains .callsRefusedBeforeEstablished then [t] else []
    | .synReceived, .connectionIllegal =>
      if rs.contains .callsRefusedBeforeEstablished && !t.closeQueued then [t] else []
    | .synReceived, .insufficientResources => if t.closeQueued then [] else [t]
    | .synReceived, .connectionClosing => if t.closeQueued then [t] else []
    | .finWait1, .connectionClosing | .finWait2, .connectionClosing
    | .closing, .connectionClosing | .lastAck, .connectionClosing
    | .timeWait, .connectionClosing => [t]
    | _, _ => []

/-- A RECEIVE that returned `data` (§3.10.3).

- Before ESTABLISHED the call is queued: it returns nothing yet.
- In ESTABLISHED, FIN-WAIT-1 and FIN-WAIT-2 it returns any prefix of the
  octets received, nothing if "insufficient incoming segments are queued
  to satisfy the request".
- In CLOSE-WAIT it returns them while any remain, and then "connection
  closing".
- In CLOSING, LAST-ACK and TIME-WAIT, "connection closing", even with
  octets unread; relaxed (`unreadOutlastsClose`), it may return them.
- In CLOSED, "connection does not exist", or the octets the connection left
  unread, if it kept them.
- Relaxed (`callsRefusedBeforeEstablished`), LISTEN, SYN-SENT and
  SYN-RECEIVED may refuse it. -/
def receive (rs : List Relaxation) (t : Tcb) : Except Error (List UInt8) → List Tcb
  | .ok data =>
    let deliver :=
      if data == t.received.take data.length then
        [{ t with received := t.received.drop data.length }]
      else []
    match t.state with
    | .listen | .synSent | .synReceived => if data.isEmpty then [t] else []
    | .established | .finWait1 | .finWait2 => deliver
    | .closeWait | .closed => if t.received.isEmpty then [] else deliver
    | .closing | .lastAck | .timeWait =>
      if rs.contains .unreadOutlastsClose && !t.received.isEmpty then deliver else []
  | .error e =>
    match t.state, e with
    | .closed, e => if e.noConnection then [t] else []
    | .listen, .connectionIllegal | .synSent, .connectionIllegal
    | .synReceived, .connectionIllegal =>
      if rs.contains .callsRefusedBeforeEstablished then [t] else []
    | .listen, .insufficientResources | .synSent, .insufficientResources
    | .synReceived, .insufficientResources | .established, .insufficientResources
    | .finWait1, .insufficientResources | .finWait2, .insufficientResources => [t]
    | .closeWait, .connectionClosing => if t.received.isEmpty then [t] else []
    | .closing, .connectionClosing | .lastAck, .connectionClosing
    | .timeWait, .connectionClosing => [t]
    | _, _ => []

/-- A CLOSE (§3.10.4).

- LISTEN and SYN-SENT delete the TCB; relaxed (`resetOnAbandon`), SYN-SENT
  owes an RST too.
- SYN-RECEIVED sends a FIN and enters FIN-WAIT-1 if nothing is queued to
  send, and otherwise queues the close for after ESTABLISHED; relaxed
  (`closeAfterSynAcked`), it always queues it. A second CLOSE with the
  close queued is answered as in FIN-WAIT-1.
- ESTABLISHED enters FIN-WAIT-1 and CLOSE-WAIT enters LAST-ACK, our FIN to
  follow the queued octets.
- FIN-WAIT-1 and FIN-WAIT-2: "Strictly speaking, this is an error and
  should receive an "error: connection closing" response. An "ok"
  response would be acceptable, too, as long as a second FIN is not
  emitted"; both leave the TCB as it is. -/
def close (rs : List Relaxation) (t : Tcb) : Except Error Unit → List Tcb
  | .ok () =>
    match t.state with
    | .listen => [t.deleted]
    | .synSent =>
      if rs.contains .resetOnAbandon then [(t.oweReset t.sndNxt).deleted] else [t.deleted]
    | .synReceived =>
      if t.closeQueued then [t]
      else if rs.contains .closeAfterSynAcked || !t.sendQueue.isEmpty then
        [{ t with closeQueued := true }]
      else [{ t with state := .finWait1 }]
    | .established => [{ t with state := .finWait1 }]
    | .finWait1 | .finWait2 => [t]
    | .closeWait => [{ t with state := .lastAck }]
    | _ => []
  | .error e =>
    match t.state, e with
    | .closed, e => if e.noConnection then [t] else []
    | .synReceived, .connectionClosing => if t.closeQueued then [t] else []
    | .finWait1, .connectionClosing | .finWait2, .connectionClosing
    | .closing, .connectionClosing | .lastAck, .connectionClosing
    | .timeWait, .connectionClosing => [t]
    | _, _ => []

/-- An ABORT (§3.10.5). From SYN-RECEIVED to CLOSE-WAIT it owes the peer
`<SEQ=SND.NXT><CTL=RST>`; from every state but CLOSED it deletes the TCB.
Relaxed, it owes the RST from every state with a remote socket
(`resetOnAbandon`), and keeps the unread octets (`unreadOutlastsClose`). -/
def abort (rs : List Relaxation) (t : Tcb) : Except Error Unit → List Tcb
  | .ok () =>
    match t.state with
    | .closed => []
    | .synReceived | .established | .finWait1 | .finWait2 | .closeWait =>
      [(t.oweReset t.sndNxt).deletedWith rs]
    | .listen => [t.deletedWith rs]
    | .synSent | .closing | .lastAck | .timeWait =>
      [(if rs.contains .resetOnAbandon then t.oweReset t.sndNxt else t).deletedWith rs]
  | .error e => if t.state == .closed && e.noConnection then [t] else []

/-- A STATUS (§3.10.6): the state, or "connection does not exist" in
CLOSED. It changes nothing. -/
def status (t : Tcb) : Except Error State → List Tcb
  | .ok s => if t.state != .closed && s == t.state then [t] else []
  | .error e => if t.state == .closed && e.noConnection then [t] else []

/-! ## Sending -/

/-- Our SYN, `<SEQ=ISS><CTL=SYN>`, in SYN-SENT (§3.10.1). It carries no
text, and any window-scale option within RFC 7323's 14, the same each time
it is sent (the module's note). Its window goes unscaled, before RCV.NXT is
known, and is kept as RCV.WND. -/
def emitSyn (t : Tcb) (seg : Seg) : List Tcb :=
  let first := t.sndNxt == t.iss
  if seg.syn && !seg.fin && seg.ack.isNone && seg.seq == t.iss && seg.text.isEmpty &&
      seg.wscale.all (· ≤ 14) && (first || seg.wscale.map (·.toNat) == t.ourScale) then
    [{ t with sndNxt := t.iss.add 1, ourScale := seg.wscale.map (·.toNat),
              rcvWnd := max t.rcvWnd seg.wnd.toNat }]
  else []

/-- Our SYN,ACK, `<SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK>`, while our SYN is
unacknowledged (§3.10.7.2, §3.10.7.3). It may carry a window-scale option
only if the peer's SYN did (RFC 7323 §1.3), and then the same one as every
SYN of ours before it (the module's note). Its window goes unscaled, so it
may offer 65,535, the most the field holds, whatever was offered before.
RCV.WND keeps the furthest edge, as in `advertise`. -/
def emitSynAck (t : Tcb) (seg : Seg) : List Tcb :=
  let first := t.sndNxt == t.iss
  let scaleOk := if t.peerScale.isSome then first || seg.wscale.map (·.toNat) == t.ourScale
    else seg.wscale.isNone
  if !t.synAcked && !seg.fin && seg.ack == some t.rcvNxt && seg.seq == t.iss &&
      seg.text.isEmpty && seg.wscale.all (· ≤ 14) && scaleOk then
    let t := { t with sndNxt := t.iss.add 1 }
    let t := if t.peerScale.isSome then { t with ourScale := seg.wscale.map (·.toNat) } else t
    if seg.wnd.toNat == 65535 then [{ t with rcvWnd := max t.rcvWnd 65535 }]
    else (t.advertise seg.wnd.toNat 1).toList
  else []

/-- Any other segment: it acknowledges RCV.NXT, carries no SYN and no MSS
or window-scale option (both are for SYNs, §3.2 and RFC 7323 §2.2), and is
one of:

- **queued octets**, at most the send MSS of them (§3.7.1, MUST-16),
  starting from the first queued octet up to SND.NXT. Octets up to SND.NXT
  are a retransmission, allowed whatever the window (MAY-7). Octets past
  it must lie within SND.UNA + SND.WND, or be a single octet while SND.WND
  is zero, a zero-window probe (§3.8.6.1). Octets go only once
  synchronized: before then §3.10.2 queues them for after ESTABLISHED;
- **our FIN**, after the last queued octet, once CLOSE has queued it. It
  counts as an octet of the segment's length (§3.4), so the window holds
  for it as for the text: sent for the first time it lies within SND.UNA +
  SND.WND, or goes alone as the zero-window probe;
- **an ACK**, with no text, `<SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>`. Relaxed
  (`ackBeforeProbe`), it may go at SND.UNA while a zero-window probe is
  outstanding;
- **a keep-alive** (§3.8.4), once synchronized, at SND.NXT − 1, with one
  garbage octet (MAY-6) or none, and only "when no sent data is
  outstanding" (MUST-26). The interval MUST-26 also asks for is not
  checked.

Sending octets or a FIN past SND.NXT advances it. The window field is
scaled by Rcv.Wind.Shift (RFC 7323 §2.3), and recorded as `advertise`
does. -/
def emitAck (rs : List Relaxation) (t : Tcb) (seg : Seg) : List Tcb :=
  if seg.ack != some t.rcvNxt || seg.mss.isSome || seg.wscale.isSome then [] else
  let ds := t.dataStart
  let q := t.sendQueue
  let n := seg.text.length
  -- Octets from the first queued one to SND.NXT, our FIN included.
  let sent := SeqNum.dist ds t.sndNxt
  let off := SeqNum.dist ds seg.seq
  let keepAlive := t.state.synchronized && seg.seq == t.sndNxt.sub 1 && !seg.fin && n ≤ 1 &&
    t.sndUna == t.sndNxt
  let fromQueue := off ≤ sent && (n == 0 || off + n ≤ q.length) &&
    seg.text == (q.drop off).take n && (n != 0 || seg.fin || seg.seq == t.sndNxt)
  let beforeProbe := rs.contains .ackBeforeProbe && t.state.synchronized && n == 0 && !seg.fin &&
    t.sndWnd == some 0 && t.sndNxt == t.sndUna.add 1 && seg.seq == t.sndUna
  let finOk := !seg.fin || (t.state.finQueued && off + n == q.length)
  let textOk := n == 0 || (t.state.synchronized && n ≤ t.sndMss)
  let wnd := t.sndWnd.getD 0
  let len := n + (if seg.fin then 1 else 0)
  let windowOk := off + len ≤ sent || SeqNum.dist t.sndUna ds + off + len ≤ wnd ||
    (t.sndWnd == some 0 && len == 1 && off == sent)
  if keepAlive || beforeProbe || (fromQueue && finOk && textOk && windowOk) then
    let endOff := off + len
    let t := if !keepAlive && sent < endOff then { t with sndNxt := ds.add endOff } else t
    (t.advertise (seg.wnd.toNat <<< t.rcvShift) (2 ^ t.rcvShift)).toList
  else []

/-- A segment the TCB allows, as the module's note on sending lists. An
RST is never sent but as owed, and never in CLOSED or LISTEN. -/
def emit (rs : List Relaxation) (t : Tcb) (seg : Seg) : List Tcb :=
  if seg.rst then [] else
  match t.state with
  | .closed | .listen => []
  | .synSent => t.emitSyn seg
  | _ => if seg.syn then t.emitSynAck seg else t.emitAck rs seg

/-- Send `p`: a segment owed (`Packet.pays`), or one the TCB allows. -/
def transmit (rs : List Relaxation) (t : Tcb) (p : Packet) : List Tcb :=
  (match t.owed.find? p.pays with
    | some q => [{ t with owed := t.owed.erase q }]
    | none => []) ++
    (if t.sends p then t.emit rs p.seg else [])

/-- The send MSS a SYN from `src` gives, with the relaxations `rs`:
relaxed (`peerMssFloor`), an MSS option of 0 counts as absent, and one
below 48 as 48. -/
def sendMssOf (rs : List Relaxation) (seg : Seg) (src : IPAddr) : Nat :=
  if rs.contains .peerMssFloor then
    match seg.mss with
    | some m => if m == 0 then defaultSendMss src else max m.toNat 48
    | none => defaultSendMss src
  else seg.sendMss src

/-! ## SEGMENT ARRIVES in LISTEN (§3.10.7.2) -/

/-- A segment for a TCB in LISTEN.

- An RST is ignored.
- An ACK is answered with `<SEQ=SEG.ACK><CTL=RST>`.
- A SYN sets RCV.NXT to SEG.SEQ + 1 and IRS to SEG.SEQ, selects the ISS
  the label gives, sets SND.UNA to ISS, fills in the remote socket and the
  local address, and enters SYN-RECEIVED, where the SYN,ACK may be sent;
  SND.NXT is the ISS until it is. The SYN's other control and text "will be
  processed in the SYN-RECEIVED state", where a segment without an ACK is
  dropped at the fifth step: they are dropped here. SND.WND, SND.WL1 and
  SND.WL2 stay unset: no RFC sets them from the SYN.
- Anything else is dropped. -/
def arriveListen (rs : List Relaxation) (t : Tcb) (p : Packet) (iss : SeqNum) : List Tcb :=
  let seg := p.seg
  if !t.localSocket.matches p.dst then []
  else if seg.rst then [t]
  else if let some ack := seg.ack then [t.owe (p.resetFor ack)]
  else if seg.syn then
    [{ t with
        state := .synReceived, localSocket := { t.localSocket with addr := some p.dst.addr },
        remote := some p.src, irs := seg.seq, rcvNxt := seg.seq.add 1,
        iss, sndUna := iss, sndNxt := iss, synAcked := false, sndWnd := none,
        maxSndWnd := seg.wnd.toNat,
        sndMss := sendMssOf rs seg p.src.addr, peerScale := seg.scale }]
  else [t]

/-! ## SEGMENT ARRIVES in the other states (§3.10.7.4)

Processing runs in the RFC's steps. Each step either ends processing with
the TCB as it stands (`Phase.done`), or passes it on (`Phase.more`); a step
with a choice passes on several. -/

/-- Where a step leaves processing. -/
inductive Phase where
  | done (t : Tcb)
  | more (t : Tcb)

def Phase.tcb : Phase → Tcb
  | .done t | .more t => t

/-- Run `f` on every TCB still being processed. -/
def andThen (ps : List Phase) (f : Tcb → List Phase) : List Phase :=
  ps.flatMap fun
    | .done t => [.done t]
    | .more t => f t

/-- Whether `x` lies in the receive window. -/
def inWindow (t : Tcb) (x : SeqNum) : Bool :=
  SeqNum.sle t.rcvNxt x && SeqNum.slt x (t.rcvNxt.add t.rcvWnd)

/-- The acceptability test of Table 6 (§3.10.7.4, first step). -/
def acceptable (t : Tcb) (seg : Seg) : Bool :=
  if seg.len == 0 then
    if t.rcvWnd == 0 then seg.seq == t.rcvNxt else t.inWindow seg.seq
  else if t.rcvWnd == 0 then false
  else t.inWindow seg.seq || t.inWindow (seg.seq.add (seg.len - 1))

/-- What of an acceptable segment lies in the window: "trimming off any
portions that lie outside the window (including SYN and FIN)" (§3.10.7.4,
first step). -/
structure Trimmed where
  /-- How far past RCV.NXT the text kept starts. -/
  off : Nat
  /-- The text in the window. -/
  text : List UInt8
  /-- Whether the segment's FIN lies in the window. -/
  fin : Bool
  /-- The FIN's sequence number: just past all of the segment's text. -/
  finSeq : SeqNum

/-- Trim `seg` to the window. -/
def trim (t : Tcb) (seg : Seg) : Trimmed :=
  let textStart := if seg.syn then seg.seq.add 1 else seg.seq
  let finSeq := textStart.add seg.text.length
  -- Octets before RCV.NXT are old; the rest start `off` past it.
  let (skip, off) :=
    if SeqNum.sle t.rcvNxt textStart then (0, SeqNum.dist t.rcvNxt textStart)
    else (SeqNum.dist textStart t.rcvNxt, 0)
  { off, text := (seg.text.drop skip).take (t.rcvWnd - off),
    fin := seg.fin && t.inWindow finSeq, finSeq }

/-- Whether the segment carries the peer's first FIN just past the window
(`finPastWindow`). -/
def finJustPast (t : Tcb) (seg : Seg) : Bool :=
  seg.fin && (t.state.takesText || t.state == .synReceived) &&
    (t.trim seg).finSeq == t.rcvNxt.add t.rcvWnd

/-- Whether an RST is valid: "if its sequence number is in the window"
(§3.5.3), whatever text it carries. At RCV.NXT it is valid with a zero window
too (MUST-66). -/
def rstValid (t : Tcb) (seg : Seg) : Bool :=
  seg.seq == t.rcvNxt || (t.rcvWnd != 0 && t.inWindow seg.seq)

/-- First, check the sequence number. An RST is tested by it alone
(`rstValid`), and an invalid one dropped. Any other unacceptable segment is
dropped, answered with an ACK. "If the RCV.WND is zero, no
segments will be acceptable, but special allowance should be made to
accept valid ACKs, URGs, and RSTs": a segment at RCV.NXT with a zero
window may be dropped, or processed with its text and FIN trimmed off.
Relaxed (`finPastWindow`), a segment that would be acceptable without its FIN,
which lies just past the window, may be dropped or processed.

In TIME-WAIT, a retransmission of the peer's FIN lies before RCV.NXT, and
is dropped here: "The only thing that can arrive in this state is a
retransmission of the remote FIN. Acknowledge it, and restart the 2 MSL
timeout" (fifth step). Dropping it, or any other segment but an RST, may
restart the time-wait timer or not (the module's note). -/
def checkSeq (rs : List Relaxation) (now : Instant) (t : Tcb) (seg : Seg) : List Phase :=
  let restarted := { t with timeWaitFrom := now }
  let dropped : List Phase :=
    if t.state == .timeWait then [.done restarted, .done t] else [.done t]
  if seg.rst then (if t.rstValid seg then [.more t] else [.done t])
  else if t.acceptable seg then [.more t]
  else if t.rcvWnd == 0 && seg.seq == t.rcvNxt ||
      rs.contains .finPastWindow && t.finJustPast seg && t.acceptable { seg with fin := false } then
    dropped ++ [.more t]
  else dropped

/-- Reset the connection: an RST at RCV.NXT, or a SYN in SYN-RECEIVED.
SYN-RECEIVED returns to LISTEN if it came from there, and is otherwise
deleted, as every other state is. With a CLOSE queued it is deleted: the
CLOSE ended the LISTEN it came from (§3.10.4). A deleted connection's
unread octets are flushed, or kept: "All segment queues should be flushed"
(the module's note). -/
def resetConnection (t : Tcb) : List Tcb :=
  let deleted := t.deleted :: if t.received.isEmpty then [] else [t.deletedKeepingUnread]
  match t.state, t.origin with
  | .synReceived, .passive l => if t.closeQueued then deleted else [listening l t.owed]
  | _, _ => deleted

/-- Second, check the RST bit. Out of the window it is dropped (the first
step, `rstValid`); at RCV.NXT the connection is reset ("TCP endpoints MUST
reset the connection"). Elsewhere in the window, RFC 5961's check, "for stacks
implementing the protection described in RFC 5961", sends a challenge ACK
and drops the segment, and RFC 793's, which §3.10.7.4 gives "otherwise",
resets the connection: either is allowed. -/
def checkRst (seg : Seg) (t : Tcb) : List Phase :=
  if !seg.rst then [.more t]
  else if seg.seq == t.rcvNxt then t.resetConnection.map .done
  else .done t :: t.resetConnection.map .done

/-- Fourth, check the SYN bit (the third, security, never fails). In
SYN-RECEIVED from a passive OPEN, "return this connection to the LISTEN
state and return" (RFC 1122 §4.2.2.20 (e)). Otherwise, as RFC 5961 asks,
"if the SYN bit is set, irrespective of the sequence number, TCP
endpoints MUST send a "challenge ACK"", and drop the segment.

Only a SYN in the window returns to LISTEN. The peer's own SYN, sent again
with text, is acceptable for the text that reaches into the window, but its
SYN lies before it: the first step has it that "One could tailor actual
segments to fit this assumption by trimming off any portions that lie outside
the window (including SYN and FIN)". So the rest of the segment may be
processed without its SYN, or the segment dropped, as the other states drop
one. Either is allowed. -/
def checkSyn (seg : Seg) (t : Tcb) : List Phase :=
  if !seg.syn then [.more t]
  else match t.state, t.origin with
    | .synReceived, .passive _ =>
      if t.inWindow seg.seq then t.resetConnection.map .done else [.done t, .more t]
    | _, _ => [.done t]

/-- The window a segment offers: "The window field in a segment where the SYN
bit is set (i.e., a <SYN> or <SYN,ACK>) MUST NOT be scaled" (RFC 7323 §2.2),
even if its SYN is trimmed off (`checkSyn`). -/
def windowOffered (t : Tcb) (seg : Seg) : Nat :=
  if seg.syn then seg.wnd.toNat else seg.wnd.toNat <<< t.sndShift

/-- ESTABLISHED's processing of the ACK field, which the other states
share (§3.10.7.4, fifth step).

- An ACK of something not yet sent (SEG.ACK > SND.NXT) is answered with an
  ACK, and the segment dropped.
- SND.UNA < SEG.ACK =< SND.NXT sets SND.UNA to SEG.ACK and removes the
  octets, and our SYN or FIN, that it acknowledges.
- SND.UNA =< SEG.ACK =< SND.NXT updates the window, "If (SND.WL1 < SEG.SEQ
  or (SND.WL1 = SEG.SEQ and SND.WL2 =< SEG.ACK))", or if SND.WND is unset.
- FIN-WAIT-1 enters FIN-WAIT-2 once our FIN is acknowledged, and CLOSING
  enters TIME-WAIT ("otherwise, ignore the segment").
- LAST-ACK: "If our FIN is now acknowledged, delete the TCB, enter the
  CLOSED state, and return." Relaxed (`unreadOutlastsClose`), the unread
  octets are kept. With octets still queued from CLOSE-WAIT, an
  ACK of some of them advances SND.UNA, as in every other state.
- TIME-WAIT: "The only thing that can arrive in this state is a
  retransmission of the remote FIN. Acknowledge it, and restart the 2 MSL
  timeout." The retransmitted FIN lies before RCV.NXT, so the first step
  drops it and restarts the timer (`checkSeq`); nothing of ESTABLISHED's
  processing applies, and a segment that reaches this step goes on. -/
def ackEstablished (rs : List Relaxation) (now : Instant) (seg : Seg) (t : Tcb) (ack : SeqNum) : List Phase :=
  if t.state == .timeWait then [.more t] else
  if SeqNum.slt t.sndNxt ack then [.done t] else
  let finAcked := t.state.finQueued && ack == t.dataEnd.add 1
  let t1 :=
    if SeqNum.slt t.sndUna ack then
      let n := if finAcked then t.sendQueue.length
        else min t.sendQueue.length (SeqNum.dist t.dataStart ack)
      { t with sndUna := ack, sendQueue := t.sendQueue.drop n, synAcked := true }
    else t
  let fresh := t.sndWnd.isNone || SeqNum.slt t.sndWl1 seg.seq ||
    (t.sndWl1 == seg.seq && SeqNum.sle t.sndWl2 ack)
  let t2 :=
    if SeqNum.sle t.sndUna ack && fresh then
      t1.takeWindow (t.windowOffered seg) seg.seq ack
    else t1
  match t2.state with
  | .finWait1 => [.more (if finAcked then { t2 with state := .finWait2 } else t2)]
  | .closing => if finAcked then [.more { t2 with state := .timeWait, timeWaitFrom := now }]
    else [.done t2]
  | .lastAck => if finAcked then [.done (t2.deletedWith rs)] else [.more t2]
  | _ => [.more t2]

/-- Fifth, check the ACK field. Without one, the segment is dropped.

- RFC 5961's check (MAY-12), allowed and not required: an ACK outside
  "((SND.UNA - MAX.SND.WND) =< SEG.ACK =< SND.NXT)" may discard the
  segment. Below SND.UNA but within MAX.SND.WND of it, the ACK is a
  duplicate, ignored, and the segment processed on.
- SYN-RECEIVED: "If SND.UNA < SEG.ACK =< SND.NXT, then enter ESTABLISHED
  state and continue processing with the variables below set to: SND.WND
  <- SEG.WND, SND.WL1 <- SEG.SEQ, SND.WL2 <- SEG.ACK". A CLOSE queued in
  SYN-RECEIVED is carried out on entering ESTABLISHED, which enters
  FIN-WAIT-1; relaxed (`closeAfterSynAcked`), once the segment has been
  processed. An unacceptable ACK is answered with `<SEQ=SEG.ACK><CTL=RST>`;
  relaxed (`resetBadAckInSynReceived`), before the first step.
- Every other state: `ackEstablished`. -/
def checkAck (rs : List Relaxation) (now : Instant) (p : Packet) (t : Tcb) : List Phase :=
  let seg := p.seg
  match seg.ack with
  | none => [.done t]
  | some ack =>
    let old := if SeqNum.slt ack (t.sndUna.sub t.maxSndWnd) then [Phase.done t] else []
    old ++ match t.state with
      | .synReceived =>
        if SeqNum.slt t.sndUna ack && !SeqNum.slt t.sndNxt ack then
          let est :=
            if t.closeQueued && !rs.contains .closeAfterSynAcked then
              { t with state := .finWait1, closeQueued := false }
            else { t with state := .established }
          let est := est.takeWindow (est.windowOffered seg) seg.seq ack
          ackEstablished rs now seg est ack
        else [.done (t.owe (p.resetFor ack))]
      | _ => ackEstablished rs now seg t ack

/-- Fill the octets not yet held with `bytes`, from the start. -/
def fill : List (Option UInt8) → List UInt8 → List (Option UInt8)
  | held, [] => held
  | [], b :: bs => some b :: fill [] bs
  | h :: held, b :: bs => (match h with | some x => some x | none => some b) :: fill held bs

/-- Hold `bytes`, `off` octets past RCV.NXT, keeping any octet already held
(§3.10: "we reconstruct the segment to contain just the new data"). -/
def overlay (held : List (Option UInt8)) (off : Nat) (bytes : List UInt8) :
    List (Option UInt8) :=
  if bytes.isEmpty then held
  else
    let padded := held ++ List.replicate (off - held.length) none
    padded.take off ++ fill (padded.drop off) bytes

/-- Hold `bytes`, `off` octets past RCV.NXT, replacing any octets already held
there. -/
def overwrite (held : List (Option UInt8)) (off : Nat) (bytes : List UInt8) :
    List (Option UInt8) :=
  if bytes.isEmpty then held
  else
    let padded := held ++ List.replicate (off - held.length) none
    padded.take off ++ bytes.map some ++ padded.drop (off + bytes.length)

/-- What may be held once `bytes` arrive `off` octets past RCV.NXT. Where they
disagree with the octets held, the segment replaces all of those or none of them
(the module's note). -/
def overlays (held : List (Option UInt8)) (off : Nat) (bytes : List UInt8) :
    List (List (Option UInt8)) :=
  let kept := overlay held off bytes
  let replaced := overwrite held off bytes
  if replaced == kept then [kept] else [kept, replaced]

/-- The octets held from RCV.NXT on without a gap, and the rest. -/
def contiguous : List (Option UInt8) → List UInt8 × List (Option UInt8)
  | some b :: rest =>
    let (bs, r) := contiguous rest
    (b :: bs, r)
  | rest => ([], rest)

/-- Take the octets held from RCV.NXT on: "it advances RCV.NXT over the
data accepted, and adjusts RCV.WND", so that RCV.NXT + RCV.WND stays. -/
def deliver (t : Tcb) : Tcb :=
  let (ready, rest) := contiguous t.held
  { t with received := t.received ++ ready, held := rest,
           rcvNxt := t.rcvNxt.add ready.length, rcvWnd := t.rcvWnd - ready.length }

/-- Seventh, process the segment text (the sixth, URG, is left out with
urgent data). In ESTABLISHED, FIN-WAIT-1 and FIN-WAIT-2, text at RCV.NXT
is taken, with any held text it joins (`overlays`). Text past RCV.NXT
"SHOULD be held for later processing" (SHLD-31), and may be dropped (RFC
1122 §4.2.2.20). The ACK this owes may go in any later send step. In the
other states, "Ignore the segment text". -/
def processText (tr : Trimmed) (t : Tcb) : List Phase :=
  if !t.state.takesText then [.more t]
  else
    let taken := (overlays t.held tr.off tr.text).map fun held => .more (deliver { t with held })
    if tr.off == 0 || tr.text.isEmpty then taken else taken ++ [.more t]

/-- Eighth, check the FIN bit, if the FIN lies in the window and all text
before it has been taken: advance RCV.NXT over it, and

- ESTABLISHED enters CLOSE-WAIT;
- FIN-WAIT-1, our FIN not yet acknowledged (or the fifth step would have
  entered FIN-WAIT-2), enters CLOSING;
- FIN-WAIT-2 enters TIME-WAIT, starting the time-wait timer;
- the others stay.

In the states that stay, the peer's FIN has already been received. The RFC says
"Remain in the CLOSE-WAIT state" (and likewise for the others), which fits a
retransmission of that FIN. A retransmission lies before RCV.NXT. The RFC does
not cover a second FIN at RCV.NXT, and advancing over it would move RCV.NXT past
the end of the peer's stream twice. So it is ignored, as text is in these
states. In TIME-WAIT it may restart the timer or not. -/
def processFin (now : Instant) (tr : Trimmed) (t : Tcb) : List Phase :=
  if !tr.fin || tr.finSeq != t.rcvNxt then [.more t] else
  if !t.state.takesText then
    if t.state == .timeWait then [.done { t with timeWaitFrom := now }, .done t] else [.done t]
  else
  let t := { t with rcvNxt := t.rcvNxt.add 1, rcvWnd := t.rcvWnd - 1 }
  match t.state with
  | .established => [.done { t with state := .closeWait }]
  | .finWait1 => [.done { t with state := .closing }]
  | .finWait2 => [.done { t with state := .timeWait, timeWaitFrom := now }]
  | _ => [.done t]

/-- Relaxed (`closeAfterSynAcked`), a CLOSE queued in SYN-RECEIVED is
carried out once the segment that left it has been processed: ESTABLISHED
enters FIN-WAIT-1, and CLOSE-WAIT, after the peer's FIN, LAST-ACK. -/
def carryOutClose (rs : List Relaxation) (t : Tcb) : Tcb :=
  if t.closeQueued && rs.contains .closeAfterSynAcked then
    match t.state with
    | .established => { t with state := .finWait1, closeQueued := false }
    | .closeWait => { t with state := .lastAck, closeQueued := false }
    | _ => t
  else t

/-- A segment for a TCB in SYN-RECEIVED or a synchronized state. -/
def arriveOther (rs : List Relaxation) (now : Instant) (t : Tcb) (p : Packet) : List Tcb :=
  let seg := p.seg
  -- Relaxed (`resetBadAckInSynReceived`): §3.5.2's reset, before the first step.
  let badAck := match seg.ack with
    | some ack => !(SeqNum.slt t.sndUna ack && !SeqNum.slt t.sndNxt ack)
    | none => false
  if rs.contains .resetBadAckInSynReceived && t.state == .synReceived && !seg.rst && badAck then
    [t.owe (p.resetFor (seg.ack.getD ⟨0⟩))] else
  let tr := t.trim seg
  let tr := if rs.contains .finPastWindow && t.finJustPast seg then { tr with fin := true } else tr
  let ps := t.checkSeq rs now seg
  let ps := andThen ps (checkRst seg)
  let ps := andThen ps (checkSyn seg)
  let ps := andThen ps (checkAck rs now p)
  let ps := andThen ps (processText tr)
  let ps := andThen ps (processFin now tr)
  ps.map fun ph => carryOutClose rs ph.tcb

/-! ## SEGMENT ARRIVES in SYN-SENT (§3.10.7.3) -/

/-- A segment for a TCB in SYN-SENT.

1. An ACK with SEG.ACK =< ISS or SEG.ACK > SND.NXT is answered with
   `<SEQ=SEG.ACK><CTL=RST>`, unless the segment is an RST, and the
   segment dropped.
2. An RST with an acceptable ACK deletes the TCB; without an ACK it is
   dropped. RFC 5961's check of the RST against RCV.NXT is left out: in
   SYN-SENT there is no RCV.NXT yet.
3. A SYN sets RCV.NXT to SEG.SEQ + 1 and IRS to SEG.SEQ, and takes the
   peer's MSS and window-scale options. With an ACK, SND.UNA advances to
   SEG.ACK, the connection enters ESTABLISHED, setting SND.WND, SND.WL1
   and SND.WL2 as RFC 1122 §4.2.2.20 (c) asks, and processing continues
   at the sixth step of §3.10.7.4; relaxed (`synAckTextDropped`), its
   text is dropped. Without one, it enters SYN-RECEIVED,
   setting the same, and its text is queued for after ESTABLISHED: held,
   or dropped, as text out of order is.
4. Anything else is dropped. -/
def arriveSynSent (rs : List Relaxation) (now : Instant) (t : Tcb) (p : Packet) : List Tcb :=
  let seg := p.seg
  let badAck := match seg.ack with
    | some ack => SeqNum.sle ack t.iss || SeqNum.slt t.sndNxt ack
    | none => false
  if badAck then
    if seg.rst then [t] else [t.owe (p.resetFor (seg.ack.getD ⟨0⟩))]
  else if seg.rst then
    if seg.ack.isSome then [t.deleted] else [t]
  else if seg.syn then
    let t1 := { t with irs := seg.seq, rcvNxt := seg.seq.add 1,
                       sndMss := sendMssOf rs seg p.src.addr, peerScale := seg.scale }
    match seg.ack with
    | some ack =>
      let t2 := { t1 with
        state := .established, sndUna := ack, synAcked := true,
        sendQueue := t1.sendQueue.drop (SeqNum.dist (t1.iss.add 1) ack) }
      let t2 := t2.takeWindow seg.wnd.toNat seg.seq ack
      let tr := t2.trim seg
      let tr := if rs.contains .synAckTextDropped then { tr with text := [] } else tr
      let ps := andThen [Phase.more t2] (processText tr)
      let ps := andThen ps (processFin now tr)
      ps.map (·.tcb)
    | none =>
      let t2 := { t1 with state := .synReceived }.takeWindow seg.wnd.toNat seg.seq t1.iss
      let tr := t2.trim seg
      if tr.text.isEmpty then [t2] else [{ t2 with held := overlay [] tr.off tr.text }, t2]
  else [t]

/-- SEGMENT ARRIVES (§3.10.7), with the ISS the label gives for a SYN in
LISTEN. A segment that is not for the connection is no event of it. In
CLOSED there is no connection: §3.10.7.1 is the interface's. -/
def arrive (rs : List Relaxation) (now : Instant) (t : Tcb) (p : Packet) (iss : SeqNum) :
    List Tcb :=
  match t.state with
  | .closed => []
  | .listen => t.arriveListen rs p iss
  | .synSent => if t.receives p then t.arriveSynSent rs now p else []
  | _ => if t.receives p then t.arriveOther rs now p else []

/-! ## Timeouts (§3.10.8) -/

/-- A timeout at `now`.

- USER TIMEOUT: "For any state if the user timeout expires, flush all
  queues, ... delete the TCB, enter the CLOSED state". The user sets the
  timeout, so it may expire at any time. Relaxed, it may owe an RST first
  (`resetOnAbandon`), and the unread octets may be kept
  (`unreadOutlastsClose`). In CLOSED it flushes any octets kept.
- RETRANSMISSION TIMEOUT: the retransmission it calls for is a send step,
  which the spec allows at any time, so it changes nothing.
- TIME-WAIT TIMEOUT: only in TIME-WAIT, and only 2×MSL after it began or
  last restarted. "When a connection is closed actively, it MUST linger in
  the TIME-WAIT state for a time 2xMSL" (§3.6.1, MUST-13). -/
def timeout (rs : List Relaxation) (now : Instant) (t : Tcb) : Timeout → List Tcb
  | .user =>
    let ts := t :: if rs.contains .resetOnAbandon then [t.oweReset t.sndNxt] else []
    ts.flatMap fun t =>
      t.deleted :: if rs.contains .unreadOutlastsClose then [t.deletedKeepingUnread] else []
  | .retransmission => [t]
  | .timeWait =>
    if t.state == .timeWait && t.timeWaitFrom + msl * 2 ≤ now then [t.deleted] else []

end Tcb

/-! ## Labels and steps -/

/-- An event of §3.10, with what a user call returned. -/
inductive Event where
  /-- A passive OPEN on a local socket. -/
  | openPassive (localSocket : LocalSocket) (result : Except Error Unit)
  /-- An active OPEN from a local endpoint to the remote socket, if one is
  given, with the ISS the endpoint selects. -/
  | openActive (localEp : Endpoint) (remote : Option Endpoint) (iss : SeqNum)
      (result : Except Error Unit)
  /-- A SEND of the octets it queued. -/
  | send (data : List UInt8) (result : Except Error Unit)
  /-- A RECEIVE, and the octets it returned. -/
  | receive (result : Except Error (List UInt8))
  | close (result : Except Error Unit)
  | abort (result : Except Error Unit)
  | status (result : Except Error State)
  /-- A segment arrives, with the ISS a SYN in LISTEN selects. -/
  | arrive (p : Packet) (iss : SeqNum)
  /-- A segment is sent. -/
  | transmit (p : Packet)
  | timeout (kind : Timeout)

/-- An event at an instant. -/
structure Label where
  now : Instant
  event : Event

/-- The relaxations smollet keeps: the departures from RFC 9293 that an
ADR keeps for good. `Socket.refines` (slice 6) is stated against these. -/
def kept : List Relaxation :=
  [.closeAfterSynAcked, .resetBadAckInSynReceived, .synAckTextDropped, .peerMssFloor,
    .unreadOutlastsClose, .resetOnAbandon, .activeOpenInListenRefused,
    .callsRefusedBeforeEstablished, .ackBeforeProbe, .finPastWindow]

/-- Every TCB the spec may reach from `t` on `l`, with the relaxations `rs`
enabled. -/
def next (rs : List Relaxation) (t : Tcb) (l : Label) : List Tcb :=
  match l.event with
  | .openPassive ls r => t.openPassive ls r
  | .openActive le remote iss r => t.openActive rs le remote iss r
  | .send data r => t.send rs data r
  | .receive r => t.receive rs r
  | .close r => t.close rs r
  | .abort r => t.abort rs r
  | .status r => t.status r
  | .arrive p iss => t.arrive rs l.now p iss
  | .transmit p => t.transmit rs p
  | .timeout k => t.timeout rs l.now k

/-- The spec, with the relaxations `rs`, steps from `t` to `t'` on `l`. -/
def Step (rs : List Relaxation) (t : Tcb) (l : Label) (t' : Tcb) : Prop := t' ∈ next rs t l

instance (rs : List Relaxation) (t : Tcb) (l : Label) (t' : Tcb) : Decidable (Step rs t l t') :=
  inferInstanceAs (Decidable (t' ∈ next rs t l))

/-- The spec steps from `t` to `t'` through the labels `ls`, one step for
each, in order. An engine step shows zero or more labels (`Socket.LStep`):
none for a setter, a segment's arrival and the reply sent at once, a timeout
and the segment that follows it. -/
inductive Steps (rs : List Relaxation) : Tcb → List Label → Tcb → Prop where
  | nil {t : Tcb} : Steps rs t [] t
  | cons {t t₁ t₂ : Tcb} {l : Label} {ls : List Label} :
      Step rs t l t₁ → Steps rs t₁ ls t₂ → Steps rs t (l :: ls) t₂

/-! ## Following the engine

The refinement check (`Tests/Refinement.lean`), and the simulation proofs
after it, choose which successor the spec takes. `next` lists more than one
only for choices no label shows (the module's note), so the choice is made
by what the engine's socket holds after the step: `keep` says which TCBs
are related to it. -/

/-- The first successor of `t` on `l` that `keep` accepts. -/
def follow (rs : List Relaxation) (t : Tcb) (l : Label) (keep : Tcb → Bool) : Option Tcb :=
  (next rs t l).find? keep

/-- `follow` chooses only a successor `next` lists. -/
theorem follow_mem {rs : List Relaxation} {t : Tcb} {l : Label} {keep : Tcb → Bool} {t' : Tcb}
    (h : follow rs t l keep = some t') : Step rs t l t' ∧ keep t' = true :=
  ⟨List.mem_of_find?_eq_some h, List.find?_some h⟩

/-- A TCB the spec reaches from `t` through the labels `ls` that `keep`
accepts, searching every successor at every label: a successor a later label
refuses is passed over for another. With one label it is `follow`. -/
def followAll (rs : List Relaxation) (keep : Tcb → Bool) : Tcb → List Label → Option Tcb
  | t, [] => if keep t then some t else none
  | t, l :: ls => (next rs t l).findSome? fun t₁ => followAll rs keep t₁ ls

/-- With one label, `followAll` is `follow`. -/
theorem followAll_single {rs : List Relaxation} {keep : Tcb → Bool} {t : Tcb} {l : Label} :
    followAll rs keep t [l] = follow rs t l keep := by
  simp only [followAll, follow]
  induction next rs t l with
  | nil => rfl
  | cons x xs ih => cases hk : keep x <;> simp_all

/-- `followAll` chooses only a TCB the spec reaches through the labels. -/
theorem followAll_steps {rs : List Relaxation} {keep : Tcb → Bool} :
    ∀ {t : Tcb} {ls : List Label} {t' : Tcb},
      followAll rs keep t ls = some t' → Steps rs t ls t' ∧ keep t' = true
  | t, [], t', h => by
    unfold followAll at h
    split at h
    · cases h; exact ⟨.nil, by assumption⟩
    · cases h
  | t, l :: ls, t', h => by
    unfold followAll at h
    obtain ⟨t₁, hmem, h₁⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨hs, hk⟩ := followAll_steps h₁
    exact ⟨.cons hmem hs, hk⟩

end Smollet.Spec
