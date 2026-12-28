import Smollet.TCP.LStep
import Smollet.TCP.Invariants

/-!
# The refinement relation

`Socket.Refines s t` relates an engine socket to a TCB of RFC 9293's spec
(`Smollet.Spec.Rfc9293`), as ADR 0017 maps the one onto the other. It is a
relation, not a function of the socket: the spec keeps what the engine does
not, the RSTs it owes above all, and leaves free what no step of it reads
(the ISS once our SYN is acknowledged, the IRS). No ghost
field is added to `Socket`.

`Spec.seed` gives a TCB related to a socket, and the refinement check
(`Tests/Refinement.lean`) starts from it. `Socket.refines`, the forward
simulation over `Socket.LStep`, is in `Smollet.TCP.Refinement.Simulation`.

The map, by the field comments of `Socket`:

- the state, one to one, and a close queued in SYN-RECEIVED (ADR 0014);
- the endpoints, and in LISTEN, SYN-SENT and SYN-RECEIVED whether the open
  was passive, and on what local socket (MUST-11). SYN-SENT is there so
  that a simultaneous open enters SYN-RECEIVED as an active one;
- SND.UNA is `localSeqNo`, and SND.NXT is `sndMax`, with `remoteLastSeq`,
  where sending resumes, between them. While our SYN is unacknowledged,
  SND.UNA is the ISS, and SND.NXT the ISS until the SYN has gone and then
  the ISS + 1;
- SND.WND is `remoteWinLen`, and SND.WL1 and SND.WL2 are `sndWl1` and
  `sndWl2`, once the spec has taken a window; MAX.SND.WND is `maxSndWnd`,
  before then too, as taking the first window reads it;
- RCV.NXT is `remoteSeqNo` plus the octets queued, which are the octets
  received and not yet read; the octets held out of order are the
  assembler's, in the receive buffer's free space;
- RCV.NXT + RCV.WND is `advertisedEdge`, the furthest edge advertised, once
  an ACK has gone. If a FIN just past that edge was taken (ADR 0027), RCV.NXT
  is one past it and RCV.WND is 0. In SYN-SENT RCV.WND is the window our SYN
  advertised, and before any ACK, LISTEN included, it is 0;
- the octets queued to send are the transmit buffer's;
- the send MSS is at most the spec's, and once synchronized the window
  scales are the spec's. Before then the scales offered agree: ours once
  our SYN has gone, the peer's in SYN-RECEIVED;
- the octets received are kept in CLOSED too, until a `reset`, for a RECEIVE
  there to return, and there are none before ESTABLISHED;
- in TIME-WAIT the close timer runs out no sooner than 2×MSL after the
  spec's TIME-WAIT began;
- an aborted socket, CLOSED with its tuple, owes the peer an RST, at SND.NXT
  and with an ACK of RCV.NXT;
- and `Socket.invariants` hold, so that the M3 proofs supply the facts the
  simulation proofs need.
-/

namespace Smollet.TCP

open Smollet.Storage

namespace Socket

/-- The out-of-order octets held, as the spec holds them: by their distance
from RCV.NXT, `none` for an octet not yet received. The assembler records
the ranges, and the octets are in the receive buffer's free space. -/
def heldOctets (s : Socket) : List (Option UInt8) :=
  let ranges := s.assembler.ranges
  let size := (ranges.getLast?.map (·.2)).getD 0
  (List.range size).map fun o =>
    if ranges.any fun (a, b) => a ≤ o && o < b then (s.rxBuffer.getUnallocated o 1).toList.head?
    else none

/-- Whether our SYN is acknowledged, in a state with a connection. -/
def synAcked (s : Socket) : Bool :=
  match s.state with
  | .synSent | .synReceived => false
  | _ => true

/-- Whether the peer's SYN has been received: SYN-RECEIVED and the
synchronized states. -/
def synReceived (s : Socket) : Bool :=
  match s.state with
  | .closed | .listen | .synSent => false
  | _ => true

/-- Whether the socket was aborted and its RST is still to go: CLOSED with
the connection's endpoints. -/
def aborted (s : Socket) : Bool := s.state == .closed && s.tuple.isSome

/-- The local socket, as the spec records it: the connection's, or the one
listened on. -/
def localSocket (s : Socket) : Spec.LocalSocket :=
  match s.tuple with
  | some tp => { addr := some tp.localEp.addr, port := tp.localEp.port }
  | none => s.listenEndpoint.toSpec

/-- How the connection was opened: passively from the endpoint listened on,
which `listen` sets and `connect` clears. -/
def origin (s : Socket) : Spec.Origin :=
  if s.listenEndpoint.port != 0 then .passive s.listenEndpoint.toSpec else .active

/-- RCV.WND, as the engine records it: the length of `receiveWindow` once an ACK
has gone. -/
def rcvWnd (s : Socket) : Nat :=
  if s.state == .synSent then s.remoteLastWin.toNat
  else if s.remoteLastAck.isSome then s.rcvNxt.dist (s.rcvNxt.max s.advertisedEdge)
  else 0

/-- The RST an aborted socket owes, as the spec owes it (`Spec.Tcb.oweReset`):
at SND.NXT, which `sndMax` keeps in CLOSED, with the ACK it carries. -/
def abortReset (s : Socket) : List Spec.Packet :=
  match s.tuple with
  | some tp =>
    if s.state == .closed then
      [{ src := tp.localEp.toSpec, dst := tp.remoteEp.toSpec,
         seg := { seq := s.sndMax, ack := some s.rcvNxt, rst := true } }]
    else []
  | none => []

/-- Each part of the relation between `s` and `t`, by name. -/
def related (s : Socket) (t : Spec.Tcb) : List (String × Bool) :=
  let conn := s.state != .closed
  [("state", t.state == s.state.toSpec),
   ("close queued",
     !conn || t.closeQueued == s.closeQueued && (!s.closeQueued || s.state == .synReceived)),
   ("endpoints",
     !conn || t.localSocket == s.localSocket &&
       t.remote == (if s.state == .listen then none else s.tuple.map (·.remoteEp.toSpec))),
   ("passive or active",
     !(s.state == .listen || s.state == .synSent || s.state == .synReceived) ||
       t.origin == s.origin),
   ("SYN acknowledged", !conn || s.state == .listen || t.synAcked == s.synAcked),
   ("ISS", !conn || s.synAcked || t.iss == s.localSeqNo),
   ("SND.UNA", !conn || s.state == .listen || t.sndUna == s.localSeqNo),
   ("SND.NXT",
     !conn || s.state == .listen ||
       t.sndNxt == s.sndMax &&
         (s.synAcked || s.sndMax == s.localSeqNo || s.sndMax == s.localSeqNo.add 1)),
   ("SND.UNA ≤ remoteLastSeq ≤ SND.NXT",
     !conn || s.state == .listen ||
       SeqNum.sle s.localSeqNo s.remoteLastSeq && SeqNum.sle s.remoteLastSeq s.sndMax),
   ("SND.WND, SND.WL1, SND.WL2",
     match t.sndWnd with
     | some w => w == s.remoteWinLen && t.sndWl1 == s.sndWl1 && t.sndWl2 == s.sndWl2
     | none => !conn || s.state == .listen || !s.synAcked),
   ("MAX.SND.WND", !conn || s.state == .listen || t.maxSndWnd == s.maxSndWnd),
   ("RCV.NXT", !conn || s.state == .listen || t.rcvNxt == s.rcvNxt),
   ("RCV.WND",
     !conn || if s.state == .listen then t.rcvWnd == 0 else
       t.rcvWnd == s.rcvWnd),
   ("received", t.received == s.rxBuffer.contents.toList),
   ("nothing received before ESTABLISHED",
     !(s.state == .listen || s.state == .synReceived) || s.rxBuffer.isEmpty),
   ("held", !conn || t.held == s.heldOctets),
   ("send queue", !conn || t.sendQueue == s.txBuffer.contents.toList),
   ("send MSS", !s.synReceived || s.remoteMss ≤ t.sndMss),
   ("window scales",
     !(s.synReceived && s.synAcked) ||
       t.sndShift == (s.remoteWinScale.getD 0).toNat && t.rcvShift == s.remoteWinShift.toNat),
   ("window scales offered",
     let sent := s.sndMax != s.localSeqNo
     (s.state != .synSent || !sent || t.ourScale == some s.remoteWinShift.toNat) &&
       (s.state != .synReceived ||
         t.peerScale == s.remoteWinScale.map (·.toNat) &&
           if s.remoteWinScale.isSome then !sent || t.ourScale == some s.remoteWinShift.toNat
           else s.remoteWinShift == 0)),
   ("TIME-WAIT",
     s.state != .timeWait ||
       match s.timer with
       | .close e => t.timeWaitFrom + Spec.msl * 2 ≤ e
       | _ => false),
   ("RST owed", s.abortReset.all t.owed.contains)] ++
  s.invariants.map fun (name, ok) => (s!"invariant: {name}", ok)

/-- The parts of the relation between `s` and `t` that fail. -/
def unrelated (s : Socket) (t : Spec.Tcb) : List String :=
  ((s.related t).filter (!·.2)).map (·.1)

/-- `s` refines `t`: every part of the relation holds. -/
def Refines (s : Socket) (t : Spec.Tcb) : Prop := (s.related t).all (·.2) = true

instance (s : Socket) (t : Spec.Tcb) : Decidable (Refines s t) :=
  inferInstanceAs (Decidable (_ = true))

end Socket

end Smollet.TCP

namespace Smollet.Spec

open Smollet.TCP

/-- A TCB related to `s`, if any is (`Socket.Refines`): what the socket
holds, and for what it does not, the choice the relation leaves open that
narrows the spec least. An aborted socket owes `<SEQ=SND.NXT><CTL=RST>`, as ABORT does, and a closed one
keeps its unread octets. -/
def seed (s : Socket) : Tcb :=
  if s.state == .closed then
    { owed := s.abortReset, received := s.rxBuffer.contents.toList }
  else
  { state := s.state.toSpec
    origin := s.origin
    localSocket := s.localSocket
    remote := if s.state == .listen then none else s.tuple.map (·.remoteEp.toSpec)
    iss := s.localSeqNo
    irs := s.remoteSeqNo.sub 1
    sndUna := s.localSeqNo
    sndNxt := s.sndMax
    sndWnd :=
      if s.synAcked && s.state != .listen then some s.remoteWinLen
      else if s.state == .synReceived && s.origin == .active then some s.remoteWinLen
      else none
    sndWl1 := s.sndWl1
    sndWl2 := s.sndWl2
    maxSndWnd := s.maxSndWnd
    rcvNxt := if s.state == .listen then ⟨0⟩ else s.rcvNxt
    rcvWnd := if s.state == .listen then 0 else s.rcvWnd
    synAcked := s.synAcked && s.state != .listen
    sndMss := s.remoteMss
    peerScale := s.remoteWinScale.map (·.toNat)
    ourScale :=
      if s.remoteWinScale.isSome || s.state == .synSent then some s.remoteWinShift.toNat
      else none
    sendQueue := s.txBuffer.contents.toList
    closeQueued := s.closeQueued
    received := s.rxBuffer.contents.toList
    held := s.heldOctets
    timeWaitFrom :=
      match s.timer with
      | .close e => ⟨e.micros - (msl * 2).micros⟩
      | _ => ⟨0⟩ }

end Smollet.Spec
