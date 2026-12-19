import Smollet.TCP.Dispatch

/-!
# Step invariants

Properties every engine step preserves (ADR 0003): if a socket satisfies
them, so does the socket `process`, `dispatch` or any user call returns.
They are executable predicates. Milestone 1 checks them before and after
every step of every replayed test vector (`Tests/Invariants.lean`), and
milestone 3 proves them, for every step `Socket.Step` lists; until then
each is listed in `PROOF_DEBT.md`. The proofs so far are in
`Smollet.TCP.Invariants.Buffers`, `.WindowScale`, `.RemoteMss` and
`.State`.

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

/-- The contigs are as the socket leaves them: no more than the assembler's
capacity, none empty, and each after a hole. The first has one too: data at
the front is queued at once (`add_then_remove_front`). -/
def assemblerWellFormed (s : Socket) : Bool :=
  let cs := s.assembler.contigs
  cs.length ≤ s.assembler.capacity && cs.all fun c => c.data > 0 && c.hole > 0

/-- The out-of-order data fits in the receive buffer's free space, so
writing it never truncates. smoltcp asserts as much when it writes a
segment's payload (`len_written == payload_len`).

smoltcp does not keep this against a peer that sends past its window just
after the handshake (see `advertisedFitsBuffer`). The vectors keep it, so it
is checked, but it cannot be proved of the engine as it stands. -/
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
the right edge last advertised, but for a FIN taken at it. smoltcp
subtracts RCV.NXT from that edge unguarded (`last_scaled_window`). -/
def receiveSequence (s : Socket) : Bool :=
  match s.remoteLastAck with
  | none => true
  | some lastAck =>
    let (_, edge) := s.receiveWindow
    SeqNum.sle lastAck s.rcvNxt &&
      SeqNum.sle s.rcvNxt (edge.add (if s.rxFinReceived then 1 else 0))

/-- The window last advertised fits the receive buffer's free space, so data
accepted inside it can always be written. smoltcp asserts as much when it
writes a segment's payload (`len_written == payload_len`).

**smoltcp breaks this, so it is not in `invariants`.** A SYN's window goes
unscaled (RFC 7323), and smoltcp records it in `remote_last_win` as sent,
but `process` scales that value to find the window's right edge. Until our
next ACK, a socket whose window scale is `n` accepts data up to `2ⁿ` times
further than its buffer has room for, and smoltcp 0.14.0 either panics or
delivers bytes it never received:

- in-order data past the free space fails the assertion above in debug
  builds and `enqueue_unallocated`'s `assert!` in release builds;
- out-of-order data past it fails the assertion above in debug builds; in
  release builds the assembler records it unwritten, and once the gap fills
  it is delivered with whatever the buffer held.

smollet's `enqueueUnallocated` clamps where smoltcp asserts, so the engine
never panics, but it delivers the stale bytes too. Reported upstream as
smoltcp-rs/smoltcp#1227; `Tests/Invariants.lean` pins the case. -/
def advertisedFitsBuffer (s : Socket) : Bool :=
  let (start, edge) := s.receiveWindow
  !SeqNum.slt start edge || edge.diff start ≤ s.rxBuffer.window

/-! ## Connection state -/

/-- RFC 7323 caps window scaling at 14. smoltcp breaks this for a receive
buffer of exactly 2³⁰ bytes, whose scale is 15
(`Smollet.TCP.Socket.Step.windowScalesInRange`). -/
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
one byte and a fast retransmission. Keep-alives are not data. -/
def sendsQueuedData (s : Socket) (sent : Sent) : Bool :=
  let seg := sent.packet.segment
  if sent.isKeepAlive || seg.payload.isEmpty then true
  else
    let start := s.localSeqNo.add (if seg.control == .syn then 1 else 0)
    let offset := seg.seqNumber.diff start
    let inBuffer := SeqNum.sle start seg.seqNumber &&
      seg.payload == s.txBuffer.readAllocated offset seg.payload.size &&
      offset + seg.payload.size ≤ s.txBuffer.len
    let inWindow := sent.isZeroWindowProbe || sent.isFastRetransmit ||
      offset + seg.payload.size ≤ s.remoteWinLen
    inBuffer && inWindow

end Socket

end Smollet.TCP
