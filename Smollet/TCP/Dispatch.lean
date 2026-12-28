import Smollet.TCP.Process

/-!
# Transmitting

smoltcp 0.14.0's `Socket::dispatch` and `Socket::poll_at`, with the tests
they share (`seq_to_transmit`, `window_to_update` and the rest).

`dispatch` is split in two. `prepare` runs the timers, decides whether to
send and builds the segment. `afterSend` records that the segment went out.
smoltcp skips the second part when its `emit` callback fails, so a shell
whose link can refuse a packet keeps the socket `prepare` returned and drops
the one `afterSend` would give.
-/

namespace Smollet.TCP

open Smollet.Storage Smollet.Wire

namespace Socket

/-- Whether the peer has been silent past the user timeout. -/
def timedOut (s : Socket) (now : Instant) : Bool :=
  match s.remoteLastTs, s.timeout with
  | some last, some timeout => last + timeout ≤ now
  | _, _ => false

/-- Whether there is data, a SYN or a FIN to send now. smoltcp unwraps the
tuple here; callers only ask with one. -/
def seqToTransmit (s : Socket) (cx : Context) : Bool := Id.run do
  -- A fast retransmission goes whatever the windows say, though it takes new
  -- data only from inside the peer's (`prepare`). It may be of our FIN alone.
  -- smoltcp asks only for data, so three duplicate ACKs stop such a FIN:
  -- nothing goes, and the timer is left idle (#135).
  if s.pendingFastRetransmit && (!s.txBuffer.isEmpty || s.wantsFin) then return true
  let optionsLen := if s.timestampsEnabled then 12 else 0
  let localAddr := match s.tuple with
    | some t => t.localEp.addr
    | none => default
  let effectiveMss := s.effectiveMss cx localAddr optionsLen
  let dataInFlight := s.remoteLastSeq != s.localSeqNo
  -- Our SYN has not gone yet.
  if (s.state == .synSent || s.state == .synReceived) && !dataInFlight then return true
  let maxSendSeq := s.localSeqNo.add (min s.remoteWinLen s.txBuffer.len)
  let cappedSend :=
    if SeqNum.sge maxSendSeq s.remoteLastSeq then maxSendSeq.diff s.remoteLastSeq else 0
  let maxSend := min cappedSend s.cwndRemaining
  let mut canSend := maxSend != 0
  let canSendFull := maxSend ≥ effectiveMss
  -- Nagle: hold a small segment while data is in flight, unless closing.
  if s.nagle && dataInFlight && !canSendFull && !s.wantsFin then canSend := false
  -- The FIN can go once everything before it has, if the window has room.
  let canFin := s.wantsFin && s.remoteLastSeq == s.localSeqNo.add s.txBuffer.len && s.finMayGo
  return canSend || canFin

def delayedAckExpired (s : Socket) (now : Instant) : Bool :=
  match s.ackDelayTimer with
  | .idle | .immediate => true
  | .waiting t => t ≤ now

/-- Whether the receive window has opened enough to be worth announcing:
to at least twice what is left of the window advertised.

smoltcp asks in SYN-SENT and SYN-RECEIVED too, where the only segment to
send is a SYN, whose window goes unscaled and so stays at most 65535. With
the edge recorded as the peer reads it (ADR 0010), a buffer that needs
scaling would then have a window to announce after every SYN|ACK, and send
the SYN|ACK again at every poll. With smoltcp's own edge the question
answers false in those states but in a simultaneous open with a receive
buffer of one or two bytes, so here it is asked only once synchronized. -/
def windowToUpdate (s : Socket) : Bool :=
  match s.state with
  | .established | .finWait1 | .finWait2 =>
    let newWin := s.scaledWindow
    match s.lastScaledWindow with
    | some lastWin => newWin > 0 && newWin / 2 ≥ lastWin
    | none => false
  | _ => false

/-- Whether the peer is owed an ACK or a window update, delayed or not. A
zero-window probe or a keep-alive that is due then waits for a plain ACK to
go first (`prepare`). Either would carry the same ACK and window, but the peer
may drop it unread: a keep-alive lies before its window, and a probe finds the
window closed (RFC 9293 §3.10.7.4). -/
def owesAck (s : Socket) : Bool := s.ackToTransmit || s.windowToUpdate

/-- When the socket next needs `dispatch`: mirrors the start of `dispatch`. -/
def pollAt (s : Socket) (cx : Context) : PollAt :=
  if s.tuple.isNone then .ingress
  -- It has just started talking and needs a time to count the timeout from.
  else if s.remoteLastTs.isNone then .now
  -- Aborted: an RST is due.
  else if s.state == .closed then .now
  else if s.seqToTransmit cx then .now
  else if s.windowToUpdate then .now
  else
    let delayedAck := if !s.ackToTransmit then .ingress
      else match s.ackDelayTimer with
        | .idle | .immediate => .now
        | .waiting t => .time t
    let timeout := match s.remoteLastTs, s.timeout with
      | some last, some timeout => .time (last + timeout)
      | _, _ => .ingress
    (s.timer.pollAt.min timeout).min delayedAck

/-- What `afterSend` needs to know about the segment `prepare` built. -/
structure Sent where
  packet : Packet
  isZeroWindowProbe : Bool
  isKeepAlive : Bool
  /-- A fast retransmission, which may send again what was sent before,
  whatever the peer's window. -/
  isFastRetransmit : Bool

/-- The first part of `prepare`: start the timeout clock, give up on a
timed-out connection, and set up a retransmission that is due. A function
of its own so that proofs about the segment `prepare` builds need not take
it apart. -/
@[irreducible] def runTimers (s : Socket) (now : Instant) : Socket := Id.run do
  let mut s := s
  -- The socket has just started talking: count the timeout from now.
  if s.remoteLastTs.isNone then s := { s with remoteLastTs := some now }
  if s.timedOut now then
    s := { s with state := .closed }
  else if s.timer.shouldRetransmit now then
    match s.timer with
    | .retransmit _ =>
      -- Resend everything unacknowledged, from slow start.
      s := { s with congestion := s.congestion.onRto s.flightSize,
                    remoteLastSeq := s.localSeqNo, rtte := s.rtte.onRto }
    | _ =>
      -- Resend the first unacknowledged segment, entering fast recovery.
      s := { s with congestion := s.congestion.onLoss s.flightSize,
                    pendingFastRetransmit := true }
    s := { s with rtte := s.rtte.onRetransmit }
    -- Change the timer even if nothing can be sent, or `poll_at` would keep
    -- answering now. At a zero window nothing can: probe it, as RFC 9293
    -- (3.8.6) requires (MUST-35). smoltcp leaves the timer idle there too, and
    -- so sends nothing until a segment arrives, or keep-alives with data
    -- outstanding, against MUST-26 (#129).
    s := { s with timer :=
      if s.remoteWinLen == 0 && !s.txBuffer.isEmpty then
        Timer.setForZeroWindowProbe now s.rtte.retransmissionTimeout
      else Timer.setForIdle now s.keepAlive }
  return s

/-- Run the timers, decide whether to send, and build the segment. -/
def prepare (s : Socket) (cx : Context) : Socket × Option Sent := Id.run do
  let some tuple := s.tuple | return (s, none)
  -- Our address has gone from the interface: forget the connection without
  -- sending anything from it.
  if !cx.hasIpAddr tuple.localEp.addr then return (s.reset, none)
  let now := cx.now
  let mut s := s.runTimers now
  let send :=
    s.seqToTransmit cx || (s.ackToTransmit && s.delayedAckExpired now) || s.windowToUpdate ||
      s.state == .closed || s.timer.shouldKeepAlive now || s.timer.shouldZeroWindowProbe now
  if !send then
    -- TIME-WAIT is over.
    if s.timer.shouldClose now then return (s.reset, none)
    return (s, none)
  let mut repr : TcpRepr := {
    srcPort := tuple.localEp.port, dstPort := tuple.remoteEp.port,
    seqNumber := s.remoteLastSeq, ackNumber := some (s.remoteSeqNo.add s.rxBuffer.len),
    windowLen := s.scaledWindow,
    timestamp := if s.timestampsEnabled then some { tsval := cx.tsval, tsecr := s.lastRemoteTsval }
      else none }
  let mut isZeroWindowProbe := false
  let mut isFastRetransmit := false
  match s.state with
  -- Aborted: send an RST, at SND.NXT, wherever sending would resume (#107).
  | .closed => repr := { repr with control := .rst, seqNumber := s.sndMax }
  | .listen => return (s, none)
  | .synSent | .synReceived =>
    -- A SYN's window is never scaled.
    repr := { repr with control := .syn, seqNumber := s.localSeqNo,
                        windowLen := sat16 s.rxBuffer.window }
    if s.state == .synSent then
      repr := { repr with ackNumber := none, windowScale := some s.remoteWinShift,
                          sackPermitted := true }
    else
      repr := { repr with sackPermitted := s.remoteHasSack,
                          windowScale := s.remoteWinScale.map fun _ => s.remoteWinShift }
  | .established | .finWait1 | .closing | .closeWait | .lastAck =>
    let effectiveMss := s.effectiveMss cx tuple.localEp.addr (repr.headerLen - tcpHeaderLen)
    let mut offset := 0
    if s.pendingFastRetransmit then
      -- What was sent before may go again whatever the peer's window (RFC 9293
      -- §3.8.6, MAY-7), but new data only inside it (RFC 7323 §2.4). smoltcp
      -- does not look at the window (#140).
      let size := min (min effectiveMss s.txBuffer.len) (max s.sentLen s.remoteWinLen)
      repr := { repr with seqNumber := s.localSeqNo, payload := s.txBuffer.getAllocated 0 size }
      isFastRetransmit := true
    else
      -- What the peer's window allows. It can have shrunk below what was
      -- already sent, which RFCs discourage but peers do.
      let winRightEdge := s.localSeqNo.add s.remoteWinLen
      let mut winLimit :=
        if SeqNum.sge winRightEdge s.remoteLastSeq then winRightEdge.diff s.remoteLastSeq else 0
      if winLimit == 0 && s.timer.shouldZeroWindowProbe now && !s.owesAck then
        winLimit := 1
        isZeroWindowProbe := true
      -- A zero-window probe ignores the congestion window: it goes exactly
      -- when nothing else can.
      let size := if isZeroWindowProbe then min winLimit effectiveMss
        else min (min winLimit effectiveMss) s.cwndRemaining
      offset := s.flightSize
      repr := { repr with payload := s.txBuffer.getAllocated offset size }
    -- Everything queued is going: follow it with FIN, if it may go, or PSH
    -- (MUST-61). A zero-window probe is one sequence number long: a byte, or
    -- the FIN alone. The FIN then counts as sent, as smoltcp has it, and the
    -- retransmission timer sends it again.
    if offset + repr.payload.size == s.txBuffer.len then
      if s.wantsFin && (if isZeroWindowProbe then repr.payload.isEmpty else s.finMayGo) then
        repr := { repr with control := .fin }
        isZeroWindowProbe := false
      else if !repr.payload.isEmpty then repr := { repr with control := .psh }
  -- Only ACKs for what arrives.
  | .finWait2 | .timeWait => pure ()
  -- An ACK alone is no retransmission, and goes at SND.NXT (#98).
  repr := { repr with seqNumber := if repr.isEmpty then s.ackSeq else repr.seqNumber }
  -- A keep-alive is needed only if nothing else would draw an ACK. RFC 1122
  -- has it carry one garbage byte, from before SND.NXT.
  --
  -- RFC 9293 (3.8.4) has one go only "when no sent data is outstanding"
  -- (MUST-26). smoltcp does not check (#177).
  let isKeepAlive := s.timer.shouldKeepAlive now && repr.isEmpty && !s.owesAck &&
    s.sndMax == s.localSeqNo
  if isKeepAlive then
    repr := { repr with seqNumber := repr.seqNumber.sub 1, payload := ⟨#[0]⟩ }
  -- RFC 6691. smoltcp truncates the MSS to 16 bits.
  if repr.control == .syn then
    repr := { repr with
      maxSegSize := some (cx.ipMtu - ipHeaderLen tuple.localEp.addr - tcpHeaderLen).toUInt16 }
  let packet := { src := tuple.localEp.addr, dst := tuple.remoteEp.addr,
                  hopLimit := s.hopLimit.getD 64, segment := repr }
  return (s, some { packet, isZeroWindowProbe, isKeepAlive, isFastRetransmit })

/-- Record that the segment `prepare` built has been sent. -/
def afterSend (s : Socket) (cx : Context) (sent : Sent) : Socket := Id.run do
  let now := cx.now
  let repr := sent.packet.segment
  -- A fast retransmission is done once it has gone. `prepare` leaves it to go,
  -- as what it builds may not be sent. smoltcp forgets it there, and as the
  -- retransmission timer is idle by then, never sends the data again (#177).
  let mut s := { s with
    timer := s.timer.rewindKeepAlive now s.keepAlive, ackDelayTimer := .idle
    pendingFastRetransmit := s.pendingFastRetransmit && !sent.isFastRetransmit }
  -- Whatever went counts towards what may be acknowledged, a zero-window
  -- probe's byte included. A keep-alive's byte is from before SND.NXT.
  s := { s with sndMax := s.sndMax.max (repr.seqNumber.add repr.segmentLen) }
  -- Before `remoteLastAck` is set, which says whether there is an earlier
  -- edge. A SYN's window goes unscaled (ADR 0010).
  if let some ack := repr.ackNumber then
    let win := if repr.control == .syn then repr.windowLen.toNat
      else repr.windowLen.toNat <<< s.remoteWinShift.toNat
    s := { s with advertisedEdge := s.edgeAfter ack win }
  s := { s with remoteLastAck := repr.ackNumber, remoteLastWin := repr.windowLen }
  -- Probes and keep-alives leave the rest alone: a keep-alive's sequence
  -- number is not a real one. The window they offer is honoured as any other
  -- (RFC 7323 §2.4). smoltcp forgets it (#116).
  if sent.isZeroWindowProbe then
    return { s with timer := s.timer.rewindZeroWindowProbe now }
  if sent.isKeepAlive then return s
  -- An ACK alone goes at SND.NXT, ahead of what a retransmission timeout has
  -- yet to send again, so it leaves where sending resumes (#98).
  if repr.segmentLen > 0 then
    -- `max`, so a fast retransmission does not rewind it.
    s := { s with remoteLastSeq := s.remoteLastSeq.max (repr.seqNumber.add repr.segmentLen) }
    s := { s with rtte := s.rtte.onSend now (repr.seqNumber.add repr.segmentLen) }
    -- RFC 6298 (5.1).
    if !s.timer.isRetransmit then
      s := { s with timer := s.timer.setForRetransmit now s.rtte.retransmissionTimeout }
  -- After the one RST of an abort, forget the peer.
  if s.state == .closed then s := { s with tuple := none }
  return s

/-- Ask the socket for a segment to send, assuming it is sent. -/
def dispatch (s : Socket) (cx : Context) : Socket × Option Packet :=
  match s.prepare cx with
  | (s, some sent) => (s.afterSend cx sent, some sent.packet)
  | (s, none) => (s, none)

end Socket

end Smollet.TCP
