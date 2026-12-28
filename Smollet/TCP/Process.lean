import Smollet.TCP.Socket

/-!
# Processing an arriving segment

smoltcp 0.14.0's `Socket::accepts` and `Socket::process`, with the replies
they build (`reply`, `rst_reply`, `ack_reply` and `challenge_ack_reply`).

`process` is split into the phases smoltcp's comments mark. Each phase
either continues with the socket as changed so far, or ends processing with
the socket and the reply to send, as smoltcp's early `return`s do. A phase
that ends processing keeps every change made before it.

Two flags are read in two forms, as smoltcp does. The checks on the ACK and
the window scale see the segment's control as it arrived, so PSH is distinct
from none there. The state transitions see it with PSH removed, and with a
FIN removed too unless it lies at RCV.NXT once the segment's text is queued
(`finInOrder`).
-/

namespace Smollet.TCP

open Smollet.Storage Smollet.Wire
open Std.Net (IPAddr)

/-- smoltcp's `TcpControl::quash_psh`. -/
def _root_.Smollet.Wire.Control.quashPsh : Control → Control
  | .psh => .none
  | c => c

/-- smoltcp's `Repr::is_empty`: no data, and no flag but PSH. -/
def _root_.Smollet.Wire.TcpRepr.isEmpty (r : TcpRepr) : Bool :=
  r.payload.isEmpty && (r.control == .none || r.control == .psh)

namespace Socket

/-- How processing a segment ends: the socket, and the reply to send. -/
abbrev Outcome := Socket × Option Packet

/-- The skeleton of a reply to `repr`, which arrived from `src` to `dst`.
smoltcp sends immediate replies with hop limit 64, whatever the socket's
`hopLimit` says; only `dispatch` uses that. -/
def reply (src dst : IPAddr) (repr : TcpRepr) : Packet :=
  { src := dst, dst := src, hopLimit := 64,
    segment := { srcPort := repr.dstPort, dstPort := repr.srcPort, seqNumber := ⟨0⟩,
                 windowLen := 0 } }

/-- An RST answering `repr`: RST|ACK to a bare SYN, a plain RST otherwise. -/
def rstReply (src dst : IPAddr) (repr : TcpRepr) : Packet :=
  let p := reply src dst repr
  let ack := if repr.control == .syn && repr.ackNumber.isNone then
      some (repr.seqNumber.add repr.segmentLen)
    else none
  { p with segment.control := .rst, segment.seqNumber := repr.ackNumber.getD ⟨0⟩,
           segment.ackNumber := ack }

/-- The SACK block to report: the received range holding the last segment's
start, or else the lowest range. smoltcp reports one block. -/
def sackBlock (s : Socket) (ack : SeqNum) : List (UInt32 × UInt32) :=
  let ranges := s.assembler.ranges.map fun (l, r) => (ack.add l, ack.add r)
  let containing := s.localRxLastSeq.bind fun last =>
    ranges.find? fun (l, r) => SeqNum.sle l last && SeqNum.sge r last
  (containing <|> ranges.head?).toList.map fun (l, r) => (l.val, r.val)

/-- An ACK of everything received, sent at once in answer to `repr`. It
records the ACK and window it advertises. -/
def ackReply (s : Socket) (cx : Context) (src dst : IPAddr) (repr : TcpRepr) : Outcome :=
  let p := reply src dst repr
  let ack := s.remoteSeqNo.add s.rxBuffer.len
  let win := s.scaledWindow
  let ts := repr.timestamp.bind fun t =>
    if s.timestampsEnabled then some { tsval := cx.tsval, tsecr := t.tsval } else none
  let sack := if s.remoteHasSack then s.sackBlock ack else []
  ({ s with remoteLastAck := some ack, remoteLastWin := win,
             advertisedEdge := s.edgeAfter ack (win.toNat <<< s.remoteWinShift.toNat) },
   some { p with segment.seqNumber := s.ackSeq, segment.ackNumber := some ack,
                 segment.windowLen := win, segment.sackRanges := sack, segment.timestamp := ts })

/-- An ACK sent to challenge a suspicious segment, at most one a second. -/
def challengeAckReply (s : Socket) (cx : Context) (src dst : IPAddr) (repr : TcpRepr) :
    Outcome :=
  if cx.now < s.challengeAckTimer then (s, none)
  else
    let s := { s with challengeAckTimer := cx.now + Duration.ofMillis 1000 }
    s.ackReply cx src dst repr

/-- Whether a segment from `src` to `dst` is for this socket. Addresses of
two families are for no socket: no IP header carries such a pair, and
smoltcp's `IpRepr`, which `accepts` takes there, cannot hold one. A
connection's endpoints therefore share a family, as `connect`'s do. -/
def accepts (s : Socket) (src dst : IPAddr) (repr : TcpRepr) : Bool :=
  s.state != .closed && src.family == dst.family &&
  -- A listening socket takes only SYNs; another may own the rest.
  !(s.state == .listen && (repr.ackNumber.isSome || repr.control == .rst)) &&
  match s.tuple with
  | some t =>
    dst == t.localEp.addr && repr.dstPort == t.localEp.port &&
      src == t.remoteEp.addr && repr.srcPort == t.remoteEp.port
  | none =>
    s.listenEndpoint.addr.all (dst == ·) && repr.dstPort != 0 &&
      repr.dstPort == s.listenEndpoint.port

/-! ## The phases of `process` -/

/-- Whether a SYN and a FIN of ours are in flight in this state.

This holds because no state after SYN-RECEIVED is entered before our SYN is
acknowledged. smoltcp's `close` breaks that, moving from SYN-RECEIVED to
FIN-WAIT-1 at once, and this then answers a FIN in flight and no SYN (#35);
smollet's queues the close until the SYN is acknowledged (`Socket.close`). -/
def sentFlags : State → Bool × Bool
  | .synSent | .synReceived => (true, false)
  | .finWait1 | .lastAck | .closing => (false, true)
  | _ => (false, false)

/-- Whether `a` acknowledges our SYN, in SYN-SENT and SYN-RECEIVED: it is
ISS + 1, and the SYN has gone (`sndMax`). smoltcp does not ask the second, and
takes an ACK that arrives before our SYN has gone, which a peer can only
have guessed (#120). RFC 9293 §3.5.2: if "the incoming segment acknowledges something
not yet sent (the segment carries an unacceptable ACK) ... a reset is sent". -/
def acksSyn (s : Socket) (a : SeqNum) : Bool :=
  a == s.localSeqNo.add 1 && s.sndMax != s.localSeqNo

/-- The receive window: from what has been queued to the furthest right edge
advertised (`advertisedEdge`).

smoltcp works the edge out as `remote_last_ack + (remote_last_win <<
remote_win_shift)`, which is wrong after a SYN (ADR 0010). A SYN's window
goes unscaled, so until the next ACK smoltcp accepts data up to `2 ^
remoteWinShift` times too far (smoltcp-rs/smoltcp#1227, #6). And after a
SYN|ACK in SYN-SENT it measures our SYN's window from the peer's SYN rather
than from the byte after it, one short.

A FIN just past the window is taken, and puts RCV.NXT one past the edge until
the next ACK goes. The window is then empty. smoltcp sees two different ends and
takes the window for one with room: it drops the peer's next segment, and accepts
one about 2³¹ further on (#153). -/
def receiveWindow (s : Socket) : SeqNum × SeqNum :=
  let start := s.remoteSeqNo.add s.rxBuffer.len
  match s.remoteLastAck with
  | some _ => (start, start.max s.advertisedEdge)
  | none => (start, start)

/-- Whether a segment's own sequence number, which a SYN takes, lies inside the
receive window. The text that follows it does not count: the peer's own SYN,
sent again with text, lies before the window though its text reaches in. -/
def startsInWindow (s : Socket) (repr : TcpRepr) : Bool :=
  let (winStart, winEnd) := s.receiveWindow
  SeqNum.sle winStart winEnd && repr.seqNumber.inWindow winStart (winEnd.diff winStart)

/-- Whether an ACK is owed: data has been queued since the last ACK sent. -/
def ackToTransmit (s : Socket) : Bool :=
  match s.remoteLastAck with
  | some last => SeqNum.slt last (s.remoteSeqNo.add s.rxBuffer.len)
  | none => false

/-- What an RST makes of a socket in SYN-RECEIVED, and a SYN in the window
after a passive open. It goes back to LISTEN, if that is where it came from
and not from a simultaneous open. One closed in SYN-RECEIVED goes to CLOSED,
as it would from FIN-WAIT-1. -/
def leaveSynReceived (s : Socket) : Socket :=
  if s.listenEndpoint.port != 0 && !s.closeQueued then
    { s with tuple := none, state := .listen }
  else { s with state := .closed, tuple := none, closeQueued := false }

/-- Reject unacceptable acknowledgements, and answer a SYN once the peer's
has come. -/
def checkAck (s : Socket) (cx : Context) (src dst : IPAddr) (repr : TcpRepr) :
    Except Outcome Unit :=
  let (sentSyn, sentFin) := sentFlags s.state
  match s.state, repr.control, repr.ackNumber with
  -- An RST answering our SYN must acknowledge it.
  | .synSent, .rst, none => throw (s, none)
  | .synSent, .rst, some a => if !s.acksSyn a then throw (s, none) else pure ()
  -- Any other RST need only be in the window.
  | _, .rst, _ => pure ()
  | .listen, _, none => pure ()
  -- `accepts` rules this out; smoltcp has `unreachable!()` here.
  | .listen, _, some _ => throw (s, none)
  | .synSent, .syn, some a =>
    if !s.acksSyn a then throw (s, some (rstReply src dst repr)) else pure ()
  -- Simultaneous open.
  | .synSent, .syn, none => pure ()
  -- An ACK of our SYN without a SYN is ignored, as Linux does; any other ACK
  -- is reset. RFC 9293 (3.10.7.3): "If SEG.ACK =< ISS or SEG.ACK > SND.NXT,
  -- send a reset (unless the RST bit is set ...)". smoltcp does so for a bare
  -- ACK alone, and drops one with PSH or FIN without an answer (#123).
  | .synSent, _, some a =>
    if s.acksSyn a then throw (s, none) else throw (s, some (rstReply src dst repr))
  | .synSent, _, none => throw (s, none)
  -- RFC 9293 (3.10.7.4): "If the connection was initiated with a passive
  -- OPEN, then return this connection to the LISTEN state and return.
  -- Otherwise, handle per the directions for synchronized states below", with
  -- a challenge ACK. That also answers a SYN outside the window, as the peer's
  -- own is when it comes again. A bad ACK is reset first (ADR 0019). A SYN with
  -- no ACK that comes while our SYN|ACK is still to go draws no challenge: the
  -- SYN|ACK is about to answer it, and an ACK sent first would hold it back
  -- until our SYN is retransmitted (`ackToTransmit`).
  -- smoltcp drops a SYN here, but for a SYN|ACK outside the window (#152).
  | .synReceived, .syn, ack =>
    if ack.any (!s.acksSyn ·) then throw (s, some (rstReply src dst repr))
    else if ack.isNone && (s.sndMax == s.localSeqNo || s.ackToTransmit) then throw (s, none)
    else if s.listenEndpoint.port != 0 && s.startsInWindow repr then
      throw (s.leaveSynReceived, none)
    else throw (s.challengeAckReply cx src dst repr)
  | .synReceived, _, none => throw (s, none)
  | .synReceived, _, some a =>
    if !s.acksSyn a then throw (s, some (rstReply src dst repr)) else pure ()
  -- RFC 9293 (3.10.7.4), for the synchronized states: "if the SYN bit is set,
  -- irrespective of the sequence number, TCP endpoints MUST send a "challenge
  -- ACK" to the remote peer", and drop the segment. A peer that restarted and
  -- connects again from the same port answers with an RST, which ends the old
  -- connection. smoltcp answers only a SYN|ACK, if it is outside the window or
  -- acknowledges something not sent (#147).
  | _, .syn, _ => throw (s.challengeAckReply cx src dst repr)
  -- Any other segment must carry an ACK.
  | _, _, none => throw (s, none)
  -- An ACK must be for something sent: no more than SND.UNA plus everything
  -- queued and our FIN. One below SND.UNA is an old duplicate, as a segment
  -- that was overtaken by a later one carries: `takeAck` ignores it, and the
  -- segment's text is taken.
  | _, _, some a =>
    let controlLen := (if sentSyn then 1 else 0) + (if sentFin then 1 else 0)
    let ackMax := s.localSeqNo.add (s.txBuffer.len + controlLen)
    -- smoltcp drops the segment, text and all, for any ACK below SND.UNA
    -- (#99). RFC 9293 (3.10.7.4): "If the ACK is a duplicate (SEG.ACK =<
    -- SND.UNA), it can be ignored." RFC 5961's check (MAY-12) drops only
    -- one below SND.UNA - MAX.SND.WND, with "an ACK sent back".
    if SeqNum.slt a (s.localSeqNo.sub s.maxSndWnd) then
      throw (s.challengeAckReply cx src dst repr)
    else if SeqNum.sgt a ackMax then throw (s.challengeAckReply cx src dst repr)
    -- smoltcp stops at `ackMax`, everything queued, sent or not, and so
    -- takes an ACK for data never sent as delivered (#85). RFC 9293
    -- (3.10.7.4): "If the ACK acks something not yet sent (SEG.ACK >
    -- SND.NXT), then send an ACK, drop the segment, and return."
    else if SeqNum.sgt a s.sndMax then throw (s.challengeAckReply cx src dst repr)
    else pure ()

/-- RFC 9293's segment acceptability test, as smoltcp orders its cases, for a
segment measured by its text alone. `finAlone` allows for the peer's FIN, and
`laterFinLen` for a second one. The first case, an empty segment just before the
window (a keep-alive), answers false as the later cases would; smoltcp has it
only to log the keep-alive. -/
def segmentInWindow (segStart segEnd winStart winEnd : SeqNum) : Bool :=
  if segStart == segEnd then
    if segEnd == winStart.sub 1 then false
    else if winStart == winEnd then winStart == segStart
    else SeqNum.sle winStart segStart && SeqNum.slt segStart winEnd
  else if winStart == winEnd then false
  else (SeqNum.sle winStart segStart && SeqNum.slt segStart winEnd) ||
    (SeqNum.slt winStart segEnd && SeqNum.sle segEnd winEnd)

/-- Whether a segment's FIN is all of it that is new: its text ends at
RCV.NXT, where the FIN lies, in a window with room.

`segmentInWindow` measures the segment by its text, as smoltcp does, and so
puts such a segment before the window: smoltcp ignores a FIN sent again with
text already received (#112). RFC 9293 counts the FIN in SEG.LEN (§3.4), and
so accepts the segment for its last sequence number, the FIN's (§3.10.7.4,
Table 6). With a zero window Table 6 accepts no segment that has a length:
this one is answered with an ACK, after which the peer has only its FIN to
send.

Once the peer's FIN is received there is no other to take, wherever it
lies. -/
def finAlone (s : Socket) (repr : TcpRepr) (winStart winEnd : SeqNum) : Bool :=
  repr.control == .fin && !s.rxFinReceived && winStart != winEnd &&
    repr.seqNumber.add repr.payload.size == winStart

/-- The length a second FIN adds to its segment in the window test: 1 if it is
counted, and 0 if not.

The FIN itself is ignored (`finInOrder`), but the segment's ACK and window are
taken if the segment is acceptable, and RFC 9293 counts the FIN when it decides
that (§3.4, and Table 6 in §3.10.7.4). Leaving it out would give the wrong
answer twice (#151):

- a segment whose text ends at RCV.NXT would be refused;
- a segment that starts before RCV.NXT and ends just past the window would be
  accepted.

There are two cases where the FIN is not counted:

- The window is zero. Table 6 then accepts no segment that has a length, but
  the RFC adds that "special allowance should be made to accept valid ACKs".
- The connection is in TIME-WAIT, which uses neither the ACK nor the window. A
  segment whose text ends at RCV.NXT is refused, which sends an ACK and
  restarts the timer. -/
def laterFinLen (s : Socket) (repr : TcpRepr) (winStart winEnd : SeqNum) : Nat :=
  if repr.control == .fin && s.rxFinReceived && s.state != .timeWait && winStart != winEnd then 1
  else 0

/-- Whether an RST is one to take: at RCV.NXT, whatever the window, or inside
the window. RFC 9293 §3.5.3: "A reset is valid if its sequence number is in
the window", and §3.4 has it processed "even when the receive window is zero"
(MUST-66). Text it carries does not count.

smoltcp puts an RST through `segmentInWindow`, by the range its text covers
(#128). So it drops one at RCV.NXT with text when the window is zero, and
takes one before RCV.NXT whose text reaches into the window. After the peer's
FIN at the window's edge, RCV.NXT is one past the edge: smoltcp then drops
every RST there, and takes one 2³¹ further on. -/
def rstValid (s : Socket) (repr : TcpRepr) : Bool :=
  repr.seqNumber == s.receiveWindow.1 || s.startsInWindow repr

/-- Trim the payload to the receive window. Returns the part to keep and its
offset from the window's start. Out-of-window segments end processing,
answered with an ACK or a challenge ACK. An RST keeps no text: it goes on if
it is valid (`rstValid`), and is otherwise dropped without an answer.

Once the peer's FIN is received, nothing is kept: RFC 9293 has the segment
text ignored in CLOSE-WAIT, CLOSING, LAST-ACK and TIME-WAIT. smoltcp keeps it,
queuing bytes after the end of the peer's stream. After a FIN at the window's
edge, RCV.NXT is one past the edge, and smoltcp's window test then accepts a
segment about 2³¹ on, whose bytes the assembler records but the buffer has no
room for: smoltcp 0.14.0 fails `len_written == payload_len` in debug builds,
and records bytes it never received in release ones (ADR 0011). -/
def trimToWindow (s : Socket) (cx : Context) (src dst : IPAddr) (repr : TcpRepr) :
    Except Outcome (Socket × ByteArray × Nat) := do
  match s.state with
  -- Not yet synchronized: nothing is received.
  | .listen | .synSent => return (s, .empty, 0)
  | _ =>
    -- RFC 9293 and RFC 5961: an out-of-window RST is dropped silently.
    if repr.control == .rst then
      if s.rstValid repr then
        return ({ s with localRxLastSeq := some repr.seqNumber }, .empty, 0)
      else throw (s, none)
    else
      let (winStart, winEnd) := s.receiveWindow
      let segStart := repr.seqNumber
      let segEnd := repr.seqNumber.add repr.payload.size
      let finLen := s.laterFinLen repr winStart winEnd
      if segmentInWindow segStart (segEnd.add finLen) winStart winEnd ||
          s.finAlone repr winStart winEnd then
        let overlapStart := winStart.max segStart
        let overlapEnd := winEnd.min segEnd
        let s := { s with localRxLastSeq := some repr.seqNumber }
        -- The acceptability test puts the overlap inside the segment. Nothing
        -- follows the peer's FIN: ignore the text (ADR 0011).
        let payload := if s.rxFinReceived then .empty
          else repr.payload.extract (overlapStart.diff segStart) (overlapEnd.diff segStart)
        return (s, payload, overlapStart.diff winStart)
      else
        -- The peer may not know we closed: restart TIME-WAIT.
        let s := if s.state == .timeWait then { s with timer := Timer.setForClose cx.now } else s
        -- RFC 9293 (3.10.7.4): "If an incoming segment is not acceptable, an
        -- acknowledgment should be sent in reply". A FIN or text is answered
        -- every time. The peer sends either again because our ACK was lost, and
        -- its retransmission timer sets the pace. Our ACK has no FIN and no
        -- text, so it cannot start a loop of ACKs.
        --
        -- Any other segment is answered at most once a second. A keep-alive
        -- looks the same as any other empty ACK, and two peers out of step
        -- could answer each other's empty ACKs for ever.
        --
        -- smoltcp limits a FIN with no text too, though its comment says that a
        -- FIN is exempt (#171).
        if repr.control == .fin ||
            !repr.payload.isEmpty && (repr.control == .none || repr.control == .psh) then
          throw (s.ackReply cx src dst repr)
        throw (s.challengeAckReply cx src dst repr)

/-- What a segment acknowledges. -/
structure Acked where
  /-- How many bytes of our data. -/
  len : Nat
  /-- Whether our FIN. -/
  ofFin : Bool
  /-- Whether everything sent. -/
  all : Bool

/-- What the segment acknowledges. -/
def ackedBy (s : Socket) (repr : TcpRepr) : Acked :=
  let (sentSyn, sentFin) := sentFlags s.state
  match repr.control, repr.ackNumber with
  | .rst, _ | _, none => ⟨0, false, false⟩
  | _, some a =>
    -- Our SYN occupies the sequence number before the first byte of data.
    let txStart := s.localSeqNo.add (if sentSyn then 1 else 0)
    if SeqNum.sge a txStart then
      let len := a.diff txStart
      -- The FIN counts only once all the data before it is acknowledged.
      let (len, ofFin) := if sentFin && s.txBuffer.len + 1 == len then (len - 1, true)
        else (len, false)
      ⟨len, ofFin, SeqNum.sle s.remoteLastSeq a⟩
    else ⟨0, false, false⟩

/-- Take the peer's MSS option. A zero MSS counts as absent, as Linux does.
Without one the MSS is `defaultMss` (RFC 9293 §3.7.1, MUST-15), where smoltcp
keeps what the socket held: a listener's last peer may have sent one before its
RST (#119). The congestion controller keeps its own MSS, as in smoltcp. -/
def takeMss (s : Socket) (repr : TcpRepr) : Socket :=
  match repr.maxSegSize with
  | some m =>
    if m == 0 then { s with remoteMss := defaultMss }
    else
      let mss := max m.toNat minRemoteMss
      { s with remoteMss := mss, congestion := s.congestion.setMss mss }
  | none => { s with remoteMss := defaultMss }

/-- Take the peer's SYN options: SACK, window scaling and timestamps. Without
window scaling from the peer we scale nothing, and without timestamps from
it we send none. -/
def takeSynOptions (s : Socket) (repr : TcpRepr) : Socket :=
  { s with
    remoteHasSack := repr.sackPermitted
    remoteWinScale := repr.windowScale
    remoteWinShift := if repr.windowScale.isNone then 0 else s.remoteWinShift
    timestampsEnabled := if repr.timestamp.isNone then false else s.timestampsEnabled }

/-- Where sending resumes once the peer's SYN is taken in SYN-SENT: after our
SYN, unless the peer's is a simultaneous open's and ours has not gone. smoltcp
resumes after our SYN whether it has gone or not. -/
def resumeAfterSyn (s : Socket) (repr : TcpRepr) : SeqNum :=
  if repr.ackNumber.isNone && s.sndMax == s.localSeqNo then s.localSeqNo
  else s.localSeqNo.add 1

/-- Validate the segment against the state and make the transition. -/
def transition (s : Socket) (cx : Context) (src dst : IPAddr) (repr : TcpRepr)
    (control : Control) (ackOfFin : Bool) : Except Outcome Socket :=
  let finReceived (s : Socket) : Socket :=
    { s with remoteSeqNo := s.remoteSeqNo.add 1, rxFinReceived := true }
  let timeWait (s : Socket) : Socket :=
    { s with state := .timeWait, timer := Timer.setForClose cx.now }
  match s.state, control with
  | .listen, .rst => throw (s, none)
  | .synReceived, .rst => throw (s.leaveSynReceived, none)
  | _, .rst => throw ({ s with state := .closed, tuple := none }, none)
  -- Nothing is advertised to a new peer yet. smoltcp keeps the last ACK
  -- sent, which an RST in SYN-RECEIVED leaves from the connection before,
  -- and so measures this one's window from that connection's (ADR 0010).
  | .listen, .syn =>
    let s := (s.takeMss repr).takeSynOptions repr
    pure { s with
      tuple := some { localEp := { addr := dst, port := repr.dstPort },
                      remoteEp := { addr := src, port := repr.srcPort } }
      localSeqNo := cx.isn
      remoteSeqNo := repr.seqNumber.add 1
      remoteLastSeq := cx.isn
      sndMax := cx.isn
      maxSndWnd := 0
      remoteLastAck := none
      state := .synReceived
      timer := Timer.setForIdle cx.now s.keepAlive }
  -- A close queued in SYN-RECEIVED is carried out once our SYN is
  -- acknowledged (#35).
  --
  -- RFC 9293 (3.10.7.4) takes the window of the segment that acknowledges our
  -- SYN with no test of SND.WL1 and SND.WL2, even if it starts before the
  -- peer's SYN (#148). They are set here so that `windowFresh` allows it, as
  -- its ACK is ISS + 1 (`checkAck`), and `takeAck` then takes all three.
  | .synReceived, .none =>
    pure { s with state := if s.closeQueued then .finWait1 else .established,
                  closeQueued := false, sndWl1 := repr.seqNumber, sndWl2 := s.localSeqNo }
  -- RFC 793's "SEGMENT ARRIVES" steps 7 and 8 allow a FIN here.
  | .synReceived, .fin =>
    pure { finReceived s with state := if s.closeQueued then .lastAck else .closeWait,
                              closeQueued := false, sndWl1 := repr.seqNumber,
                              sndWl2 := s.localSeqNo }
  -- SYN|ACK completes our open; a bare SYN is a simultaneous open.
  -- smoltcp records the peer's SYN as the last ACK sent, so that an ACK is
  -- owed (`ackToTransmit`). Our SYN's window, unscaled, runs from the byte
  -- after the peer's SYN. In a simultaneous open our SYN may not have gone
  -- yet: then the window is the 0 that `reset` left (ADR 0010), and our
  -- SYN|ACK is still to go from the ISS.
  | .synSent, .syn =>
    let s := (s.takeMss repr).takeSynOptions repr
    pure { s with
      remoteSeqNo := repr.seqNumber.add 1
      remoteLastSeq := s.resumeAfterSyn repr
      remoteLastAck := some repr.seqNumber
      advertisedEdge := (repr.seqNumber.add 1).add s.remoteLastWin.toNat
      state := if repr.ackNumber.isSome then .established else .synReceived }
  | .established, .none => pure s
  | .established, .fin => pure { finReceived s with state := .closeWait }
  | .finWait1, .none => pure (if ackOfFin then { s with state := .finWait2 } else s)
  | .finWait1, .fin =>
    let s := finReceived s
    pure (if ackOfFin then timeWait s else { s with state := .closing })
  | .finWait2, .none => pure s
  | .finWait2, .fin => pure (timeWait (finReceived s))
  | .closing, .none => pure (if ackOfFin then timeWait s else s)
  | .closeWait, .none => pure s
  | .lastAck, .none =>
    -- Forget the peer once our FIN is acknowledged, or we would send it an RST.
    -- Any other ACK is taken as usual: data can still be queued before our FIN.
    pure (if ackOfFin then { s with state := .closed, tuple := none } else s)
  | _, _ => throw (s, none)

/-- The segment's ACK, unless it lies below SND.UNA: an old duplicate, which
is ignored (#99, `checkAck`). -/
def currentAck (s : Socket) (repr : TcpRepr) : Option SeqNum :=
  repr.ackNumber.filter fun a => !SeqNum.slt a s.localSeqNo

/-- Whether a segment's window may be taken: RFC 9293 §3.10.7.4 takes it
"If (SND.WL1 < SEG.SEQ or (SND.WL1 = SEG.SEQ and SND.WL2 =< SEG.ACK))",
so that an old segment does not replace a newer window, and only if
SND.UNA =< SEG.ACK, so that a segment with an old ACK does not either (#99).
smoltcp takes every acceptable segment's window (#86).

A SYN's window is always taken. In SYN-SENT that is the RFC's: RFC 1122
§4.2.2.20 (c) sets SND.WND, SND.WL1 and SND.WL2 from a SYN|ACK, which RFC
9293 left out, and RFC 9293 sets them from a bare SYN. In LISTEN no RFC sets
them, and taking the SYN's window there is smoltcp's, kept.

The window of the segment that completes SYN-RECEIVED is always taken too, as
RFC 9293 and RFC 1122 §4.2.2.20 (f) ask: `transition` sets SND.WL1 and SND.WL2
so that it passes, wherever it starts (#148).

SND.WL2 is never above SND.UNA, so the SND.WL2 test passes whenever
SND.UNA =< SEG.ACK does; it is kept as the RFC states it. -/
def windowFresh (s : Socket) (repr : TcpRepr) : Bool :=
  repr.control == .syn ||
    match s.currentAck repr with
    | some a => SeqNum.slt s.sndWl1 repr.seqNumber ||
        (s.sndWl1 == repr.seqNumber && SeqNum.sle s.sndWl2 a)
    | none => false

/-- Take the peer's window and acknowledgement: free acknowledged data, count
duplicate ACKs, feed the RTT estimator and congestion control, and advance
SND.UNA. The window is taken only from a segment `windowFresh` allows, and
an ACK below SND.UNA is ignored (`currentAck`): it neither moves SND.UNA back
nor counts among the duplicate ACKs, which it does not interrupt either. -/
def takeAck (s : Socket) (cx : Context) (repr : TcpRepr) (ackLen : Nat) : Socket := Id.run do
  let mut s := { s with remoteLastTs := some cx.now }
  -- RFC 1323: every window but a SYN's is scaled.
  let scale := if repr.control == .syn then 0 else (s.remoteWinScale.getD 0).toNat
  let newWin := repr.windowLen.toNat <<< scale
  let fresh := s.windowFresh repr
  let ack := s.currentAck repr
  -- RFC 5681 §2 (e): an ACK with another window is no duplicate, taken or
  -- not.
  let isWindowUpdate := newWin != s.remoteWinLen
  if fresh then
    s := { s with remoteWinLen := newWin, congestion := s.congestion.setRemoteWindow newWin,
                  sndWl1 := repr.seqNumber, sndWl2 := repr.ackNumber.getD s.localSeqNo,
                  maxSndWnd := max s.maxSndWnd newWin }
  if ackLen > 0 then
    s := { s with txBuffer := s.txBuffer.dequeueAllocated ackLen }
  if let some a := ack then
    -- RFC 5681 §2 (c): in a duplicate ACK "the SYN and FIN bits are both off".
    -- smoltcp counts the peer's bare FIN (#139). No SYN comes here with data in
    -- flight (`checkAck`).
    let duplicate : Bool := match s.localRxLastAck with
      | some last => repr.payload.isEmpty && repr.control != .fin && last == a &&
          SeqNum.slt a s.remoteLastSeq && !isWindowUpdate
      | none => false
    if duplicate then
      let dups := if s.localRxDupAcks == 255 then 255 else s.localRxDupAcks + 1
      s := { s with localRxDupAcks := dups }
      if dups == 3 then
        s := { s with timer := Timer.setForFastRetransmit }
      s := { s with congestion := s.congestion.onDupAck s.remoteMss }
    else
      -- RFC 5681 §3.2 takes three duplicates for a loss "without any intervening
      -- ACKs which move SND.UNA". So text, a window update or a FIN with the
      -- same ACK leaves the count alone, where smoltcp starts it again (#161).
      let dups := if a == s.localSeqNo then s.localRxDupAcks else 0
      s := { s with localRxDupAcks := dups, localRxLastAck := some a,
                    rtte := s.rtte.onAck cx.now a, congestion := s.congestion.onAck ackLen }
    -- A fast retransmission still to go has nothing to send once everything sent
    -- is acknowledged. After an ACK of less it still goes, as the retransmission
    -- timer may be idle and nothing else would send the rest (#177).
    s := { s with localSeqNo := a
                  pendingFastRetransmit := s.pendingFastRetransmit && a != s.sndMax }
    -- A retransmission can be overtaken by an ACK of later data, which is
    -- gone from the buffer: never send it again.
    if SeqNum.slt s.remoteLastSeq s.localSeqNo then
      s := { s with remoteLastSeq := s.localSeqNo }
  return s

/-- Update the timers after an acceptable segment. -/
def updateTimers (s : Socket) (cx : Context) (repr : TcpRepr) (ackLen : Nat) (ackAll : Bool) :
    Socket := Id.run do
  let mut s := s
  if let some t := repr.timestamp then
    s := { s with lastRemoteTsval := t.tsval }
  match s.timer with
  | .retransmit _ | .fastRetransmit =>
    -- RFC 6298 (5.2) and (5.3).
    if ackAll then s := { s with timer := Timer.setForIdle cx.now s.keepAlive }
    else if ackLen > 0 then
      s := { s with timer := s.timer.setForRetransmit cx.now s.rtte.retransmissionTimeout }
  | .idle _ => s := { s with timer := Timer.setForIdle cx.now s.keepAlive }
  | _ => pure ()
  -- Probe a zero window once nothing is in flight. Until then the
  -- retransmission timer runs on (RFC 6298 (5.2)), and probes the window if it
  -- expires (`runTimers`). smoltcp probes after any ACK of new data, and so
  -- can leave what was lost behind it unsent (#134).
  --
  -- Our FIN waits for the window as data does (#130).
  if s.remoteWinLen == 0 && (!s.txBuffer.isEmpty || s.wantsFin) &&
      (s.timer.isIdle || (ackLen > 0 && s.remoteLastSeq == s.localSeqNo)) then
    s := { s with timer := Timer.setForZeroWindowProbe cx.now s.rtte.retransmissionTimeout }
  if s.remoteWinLen != 0 && s.timer.isZeroWindowProbe then
    s := { s with timer := Timer.setForIdle cx.now s.keepAlive }
  return s

/-- Whether more than an MSS has been queued since the last ACK sent. -/
def immediateAckToTransmit (s : Socket) : Bool :=
  match s.remoteLastAck with
  | some last => SeqNum.slt (last.add s.remoteMss) (s.remoteSeqNo.add s.rxBuffer.len)
  | none => false

/-- Store the payload, queue what is now contiguous, start or force the
delayed ACK, and ACK at once around out-of-order data (RFC 5681). -/
def receive (s : Socket) (cx : Context) (src dst : IPAddr) (repr : TcpRepr)
    (payload : ByteArray) (offset : Nat) : Outcome :=
  if payload.size == 0 then (s, none)
  else
    let assemblerWasEmpty := s.assembler.isEmpty
    match s.assembler.addThenRemoveFront offset payload.size with
    -- Too many holes: drop the data, keeping the ACK processing. RFC 5681 (4.2):
    -- "the receiver SHOULD send an immediate duplicate ACK when it receives a
    -- data segment above a gap in the sequence space". smoltcp sends nothing
    -- (#167).
    | .error _ => s.ackReply cx src dst repr
    | .ok (assembler, contigLen) =>
      let (rx, _) := s.rxBuffer.writeUnallocated offset payload
      let rx := if contigLen != 0 then rx.enqueueUnallocated contigLen else rx
      let s := { s with assembler, rxBuffer := rx }
      let s := match s.ackDelay with
        | some delay =>
          if s.ackToTransmit then
            { s with ackDelayTimer := match s.ackDelayTimer with
              | .idle => .waiting (cx.now + delay)
              | .waiting t => if s.immediateAckToTransmit then .immediate else .waiting t
              | .immediate => .immediate }
          else s
        | none => s
      if !s.assembler.isEmpty || !assemblerWasEmpty then s.ackReply cx src dst repr
      else (s, none)

/-- Whether a FIN in `repr` lies at RCV.NXT once the segment's text is
queued: the part of it kept by `trimToWindow`, `payload`, `offset` past
RCV.NXT. RFC 9293 takes a FIN only once all the text before it is received
(§3.10.7.4). It does not lie there

- after a hole, until the hole is filled;
- if text before it was cut, as past the receive window: the RFC trims off
  "any portions that lie outside the window (including SYN and FIN)".
  smoltcp takes the FIN, and the text cut is lost (#115);
- if text past it was held already, which no peer that keeps to the RFC
  sends.

The rest of the segment is processed, and the peer sends the FIN again. If the
segment has no text, a duplicate ACK answers it (`finAfterGap`).

A FIN just past the window's edge, with none of its text cut, is taken, as
smoltcp takes it (ADR 0027).

Once the peer's FIN has been taken, its stream has ended, and a second FIN is
ignored. The rest of its segment is still processed. smoltcp drops the whole
segment, and loses its ACK and window (#151). -/
def finInOrder (s : Socket) (repr : TcpRepr) (payload : ByteArray) (offset : Nat) : Bool :=
  let queued := match s.assembler.addThenRemoveFront offset payload.size with
    | .ok (_, contigLen) => contigLen
    | .error _ => 0
  !s.rxFinReceived &&
    repr.seqNumber.add repr.payload.size == (s.remoteSeqNo.add s.rxBuffer.len).add queued

/-- Whether the segment is one that smoltcp answers with a challenge ACK in
LAST-ACK: an ACK of nothing new. smoltcp says that RFC 9293 §3.10.7.4 asks for
the reply, but it does not: a duplicate ACK "can be ignored". The RFC leaves it
open, so it is kept (ADR 0013).

smoltcp ends processing there, and so ignores the window of such a segment and
never counts it as a duplicate ACK. Data queued before our FIN then waits for a
zero-window probe although the peer has opened its window (#113). -/
def challengedInLastAck (s : Socket) (acked : Acked) : Bool :=
  s.state == .lastAck && acked.len == 0 && !acked.ofFin

/-- Whether the segment is a FIN with no text, past a gap in the text before it.
`payload` is the text that `trimToWindow` keeps.

The FIN is ignored (`finInOrder`), and `receive` has no text to answer. RFC 5681
§3.2 asks for an answer all the same: "A TCP receiver SHOULD send an immediate
duplicate ACK when an out-of-order segment arrives." smoltcp sends nothing
(#169).

There are two cases where this is false:

- The segment has text to receive. `receive` answers that text.
- The peer's FIN is already received. Another FIN is then no sign of a gap
  (#151). -/
def finAfterGap (s : Socket) (repr : TcpRepr) (payload : ByteArray) (offset : Nat) : Bool :=
  repr.control == .fin && !s.rxFinReceived && payload.size == 0 &&
    !s.finInOrder repr payload offset

/-- The phases of `process` in order. A phase that ends processing early
throws its outcome. -/
def processPhases (s : Socket) (cx : Context) (src dst : IPAddr) (repr : TcpRepr) :
    Except Outcome Outcome := do
  s.checkAck cx src dst repr
  let (s, payload, offset) ← s.trimToWindow cx src dst repr
  let acked := s.ackedBy repr
  -- PSH is not acted on, and a FIN is ignored until all the text before it
  -- is received.
  let control := repr.control.quashPsh
  let control := if control == .fin && !s.finInOrder repr payload offset then .none
    else control
  let challenged := s.challengedInLastAck acked
  let afterGap := s.finAfterGap repr payload offset
  let s ← s.transition cx src dst repr control acked.ofFin
  let s := (s.takeAck cx repr acked.len).updateTimers cx repr acked.len acked.all
  -- After the peer's FIN there is no text to receive.
  if challenged then return s.challengeAckReply cx src dst repr
  -- With no text, `receive` would send nothing. So one segment never draws two
  -- ACKs, which RFC 5681 (4.2) forbids.
  if afterGap then return s.ackReply cx src dst repr
  return s.receive cx src dst repr payload offset

/-- Process a segment from `src` to `dst` that the socket `accepts`,
returning the new socket and the reply to send at once, if any. -/
def process (s : Socket) (cx : Context) (src dst : IPAddr) (repr : TcpRepr) : Outcome :=
  match s.processPhases cx src dst repr with
  | .ok o | .error o => o

end Socket

end Smollet.TCP
