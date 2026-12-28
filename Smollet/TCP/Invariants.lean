import Smollet.TCP.Dispatch

/-!
# Step invariants

Properties every engine step preserves (ADR 0003): if a socket satisfies
them, so does the socket `process`, `dispatch` or any user call returns.
They are executable predicates. Milestone 1 checks them before and after
every step of every replayed test vector (`Tests/Invariants.lean`), and
milestone 3 proves them, for every step `Socket.Step` lists, some given
others (`PROOF_DEBT.md` lists what each proof assumes). The proofs are in
`Smollet.TCP.Invariants.Buffers`, `.Assembler`, `.WindowScale`,
`.RemoteMss`, `.State`, `.ReceiveSequence`, `.SendSequence` and
`.ReceiveWindow`; `.QueuedData` proves `sendsQueuedData` of every segment
`prepare` builds.

The engine never calls them: they cost a running stack nothing.

Most of them are what smoltcp's own code assumes. smoltcp asserts some
(`debug_assert!(self.tx_buffer.len() >= ack_len)`), panics on others in
debug builds (subtracting sequence numbers, or `usize`s, that would go
negative), and leaves the rest implicit. Where Rust would panic, the Lean
port clamps or wraps, so a broken assumption would pass unnoticed; these
predicates make each one explicit.
-/

namespace Smollet.TCP

open Smollet.Storage Smollet.Wire

namespace Socket

/-! ## Buffers -/

/-- Both buffers are well formed (`RingBuffer.wellFormed`). -/
def buffersWellFormed (s : Socket) : Bool :=
  s.rxBuffer.wellFormed && s.txBuffer.wellFormed

/-- The contigs are as the socket leaves them (`Assembler.wellFormed`): no
more than the assembler's capacity, none empty, and each after a hole. The
first has one too: data at the front is queued at once
(`add_then_remove_front`). -/
def assemblerWellFormed (s : Socket) : Bool := s.assembler.wellFormed

/-- The out-of-order data fits in the receive buffer's free space, so
writing it never truncates. smoltcp asserts as much when it writes a
segment's payload (`len_written == payload_len`), and breaks it after a SYN
(see `advertisedFitsBuffer`) and after the peer's FIN at the window's edge,
where it takes text from past the end of the peer's stream (ADR 0011). -/
def assemblerFitsWindow (s : Socket) : Bool :=
  (s.assembler.contigs.map Contig.total).sum ≤ s.rxBuffer.window

/-! ## Sequence space -/

/-- Whether the state may have a SYN of ours unacknowledged. An aborted
socket keeps whatever it had in flight. -/
def mayHaveSynInFlight : State → Bool
  | .synSent | .synReceived | .closed => true
  | _ => false

/-- Whether the state may have a FIN of ours in sequence space. -/
def mayHaveFinSent : State → Bool
  | .finWait1 | .finWait2 | .closing | .lastAck | .timeWait | .closed => true
  | _ => false

/-- With a peer, SND.UNA ≤ SND.NXT, and what is in flight is queued data
plus at most our SYN and FIN. smoltcp subtracts SND.UNA from SND.NXT
unguarded (`flight_size`), and frees acknowledged data assuming it is
queued.

Without a peer the sequence numbers are not used, and need not agree: an
RST in SYN-RECEIVED returns to LISTEN with our SYN still counted in flight,
until the next SYN sets them afresh. -/
def sendSequence (s : Socket) : Bool :=
  s.tuple.isNone ||
  SeqNum.sle s.localSeqNo s.remoteLastSeq &&
    s.flightSize ≤ s.txBuffer.len + (if mayHaveSynInFlight s.state then 1 else 0) +
      (if mayHaveFinSent s.state then 1 else 0)

/-- RCV.NXT: the sequence number after everything received in order. -/
def rcvNxt (s : Socket) : SeqNum := s.remoteSeqNo.add s.rxBuffer.len

/-- No ACK sent is beyond what has been received, and RCV.NXT is not past
the furthest right edge advertised, but for the peer's FIN taken at it.
Measured from the last ACK sent: RCV.NXT is no further than the edge, or
one further after the FIN, and the edge is under 2³⁰ bytes on, as a window
scale of at most 14 keeps it. In SYN-SENT nothing has been received yet.
smoltcp subtracts RCV.NXT from the edge unguarded (`last_scaled_window`). -/
def receiveSequence (s : Socket) : Bool :=
  (s.state != .synSent || s.rxBuffer.len == 0) &&
  match s.remoteLastAck with
  | none => true
  | some lastAck =>
    lastAck.dist s.advertisedEdge ≤ 2 ^ 30 &&
      lastAck.dist s.rcvNxt ≤ lastAck.dist s.advertisedEdge + (if s.rxFinReceived then 1 else 0)

/-- The window advertised, up to its furthest right edge, fits the receive
buffer's free space, so data accepted inside it can always be written.
smoltcp asserts as much when it writes a segment's payload
(`len_written == payload_len`).

smoltcp breaks this. A SYN's window goes unscaled (RFC 7323), but smoltcp
scales it to find the window's right edge, so until its next ACK a socket
whose window scale is `n` accepts data up to `2ⁿ` times further than its
buffer has room for, and smoltcp 0.14.0 either panics or delivers bytes it
never received (smoltcp-rs/smoltcp#1227). smollet records the edge as the
peer reads it (`Socket.advertisedEdge`, ADR 0010) and keeps this;
`Tests/Invariants.lean` pins the case.

In SYN-SENT nothing has been acknowledged yet, and the window last advertised
is the one our SYN carried, `remoteLastWin`: the peer's SYN|ACK makes it the
window's edge, so it must fit too. -/
def advertisedFitsBuffer (s : Socket) : Bool :=
  (s.state != .synSent || s.remoteLastWin.toNat ≤ s.rxBuffer.window) &&
    let (start, edge) := s.receiveWindow
    (!SeqNum.slt start edge || edge.diff start ≤ s.rxBuffer.window)

/-! ## Connection state -/

/-- RFC 7323 caps window scaling at 14. smoltcp breaks this for a receive
buffer of exactly 2³⁰ bytes, whose scale it makes 15; smollet clamps the
scale (`Smollet.TCP.Socket.winShiftFor`, #27). -/
def windowScalesInRange (s : Socket) : Bool :=
  s.remoteWinShift ≤ 14 && s.remoteWinScale.all (· ≤ 14)

/-- The peer's MSS is at least `minRemoteMss`, so every segment can carry
data after its options. -/
def remoteMssInRange (s : Socket) : Bool := s.remoteMss ≥ minRemoteMss

/-- A listening socket has an endpoint and no peer; a synchronizing or
synchronized one has a peer. -/
def tupleMatchesState (s : Socket) : Bool :=
  match s.state with
  | .listen => s.tuple.isNone && s.listenEndpoint.port != 0
  | .closed => true
  | _ => s.tuple.isSome

/-- The states after the peer's FIN are exactly those with it received,
but for CLOSED, which a socket reaches either way. -/
def finMatchesState (s : Socket) : Bool :=
  match s.state with
  | .closeWait | .closing | .lastAck | .timeWait => s.rxFinReceived
  | .closed => true
  | _ => !s.rxFinReceived

/-! ## All of them -/

/-- Every invariant, by name. -/
def invariants (s : Socket) : List (String × Bool) := [
  ("buffers well formed", s.buffersWellFormed),
  ("assembler well formed", s.assemblerWellFormed),
  ("assembler fits the window", s.assemblerFitsWindow),
  ("advertised window fits the buffer", s.advertisedFitsBuffer),
  ("send sequence", s.sendSequence),
  ("receive sequence", s.receiveSequence),
  ("window scales in range", s.windowScalesInRange),
  ("remote MSS in range", s.remoteMssInRange),
  ("tuple matches state", s.tupleMatchesState),
  ("FIN matches state", s.finMatchesState)]

/-- The names of the invariants `s` breaks. -/
def broken (s : Socket) : List String := (s.invariants.filter (!·.2)).map (·.1)

/-! ## What is sent -/

/-- A data segment `prepare` builds is the queued data at its sequence
number, and stays inside the peer's window, but for a zero-window probe's
one byte and what a fast retransmission sends again: past the window, that
holds nothing beyond the highest sequence number sent (`sentLen`, #140).
Keep-alives are not data. -/
def sendsQueuedData (s : Socket) (sent : Sent) : Bool :=
  let seg := sent.packet.segment
  if sent.isKeepAlive || seg.payload.isEmpty then true
  else
    let start := s.localSeqNo.add (if seg.control == .syn then 1 else 0)
    let offset := seg.seqNumber.diff start
    let inBuffer := SeqNum.sle start seg.seqNumber &&
      seg.payload == s.txBuffer.readAllocated offset seg.payload.size &&
      offset + seg.payload.size ≤ s.txBuffer.len
    let inWindow := sent.isZeroWindowProbe || offset + seg.payload.size ≤ s.remoteWinLen ||
      (sent.isFastRetransmit && offset + seg.payload.size ≤ s.sentLen)
    inBuffer && inWindow

end Socket

end Smollet.TCP
