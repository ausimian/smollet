import Tests.Engine

/-!
# Step invariants on the vectors

Replays every recorded socket through the engine, as `Tests/Engine.lean`
does, and checks `Smollet.TCP.Socket.invariants` around each step: a step
from a socket that satisfies them must give one that does too. Every segment
`dispatch` sends must also pass `sendsQueuedData`.

`set` steps are not engine steps: the tests write fields directly to put a
socket in a state, sometimes one the engine could not reach (an MSS below
`minRemoteMss`, or CLOSE-WAIT without the peer's FIN). They are not checked.
A step from such a state is checked on the invariants that held before it:
each must still hold after. The suite reports how many steps start from such
states, and why. Both feature sets' vectors are checked, and counted apart.
-/

namespace Smollet.Tests.Invariants

open Lean (Json)
open Smollet.TCP
open Smollet.Tests.Vectors Smollet.Tests.Replay Smollet.Tests.Engine

structure Tally where
  /-- Steps from a state satisfying every invariant. -/
  checked : Nat := 0
  /-- Steps from a state a test made that breaks some invariant, checked on
  the rest, by the first invariant broken. -/
  fixtureSteps : List (String × Nat) := []
  sends : Nat := 0
  failed : Array String := #[]

def Tally.skip (t : Tally) (why : String) : Tally :=
  let rec bump : List (String × Nat) → List (String × Nat)
    | [] => [(why, 1)]
    | (k, n) :: rest => if k == why then (k, n + 1) :: rest else (k, n) :: bump rest
  { t with fixtureSteps := bump t.fixtureSteps }

/-- Check one socket's steps, replaying them through the engine. -/
def checkSocket (cx : Vectors.Context) (name : String) (s : Vectors.Socket) (t : Tally) :
    Tally := Id.run do
  let subj := subject cx (fieldNames s.initial)
  let mut t := t
  let mut e ← match subj.init cx s.initial with
    | .ok e => e
    | .error err => return { t with failed := t.failed.push s!"{name}: init: {err}" }
  for h : i in [0:s.steps.size] do
    let step := s.steps[i]
    let before := e.socket
    let e' ← match step.action with
      | .set => match subj.set e step.state with
        | .ok e' => pure e'
        | .error err => return { t with failed := t.failed.push s!"{name} step {i}: {err}" }
      | .input time src dst seg _ => pure (subj.input e time src dst seg).1
      | .dispatch time _ _ =>
        let atTime := { e with now := ⟨time⟩ }
        -- Check what is sent against the socket `prepare` sent it from.
        match atTime.socket.prepare atTime.context with
        | (prepared, some sent) =>
          t := { t with sends := t.sends + 1 }
          unless prepared.sendsQueuedData sent do
            let msg := s!"{name} step {i}: sends data that is not queued, or outside the window"
            t := { t with failed := t.failed.push msg }
        | (_, none) => pure ()
        pure (subj.dispatch e time).1
      | .call time n args _ => pure (subj.call e time n args).1
    e := e'
    if let .set := step.action then continue
    let brokenBefore := before.broken
    match brokenBefore with
    | why :: _ => t := t.skip why
    | [] => t := { t with checked := t.checked + 1 }
    for why in e.socket.broken do
      unless brokenBefore.contains why do
        let msg := s!"{name} step {i} ({step.action.op}): breaks {why}"
        t := { t with failed := t.failed.push msg }
  return t

/-- Check one feature set's vectors, reporting its counts. -/
def checkSet (set : FeatureSet) : TestM Unit := do
  let mut t : Tally := {}
  for entry in (← loadIndex set).tests.filter (·.vector) do
    let v ← loadVector set entry.test
    for s in v.sockets do
      t := checkSocket v.context s!"{entry.test}#{s.index}" s t
  let label := s!"{set.name}: invariants"
  for f in t.failed.toList.take 40 do check label false f
  if t.failed.size > 40 then check label false s!"... and {t.failed.size - 40} more"
  let fromFixtures := (t.fixtureSteps.map (·.2)).sum
  let why := ", ".intercalate (t.fixtureSteps.map fun (k, n) => s!"{n} breaking {k}")
  check s!"{label} preserved by {t.checked + fromFixtures} steps ({fromFixtures} from \
    states a test made, checked on the invariants they keep: {why}), and {t.sends} \
    segments sent are queued data" t.failed.isEmpty

def here : Std.Net.IPv4Addr := ⟨#v[192, 168, 1, 1]⟩
def peer : Std.Net.IPv4Addr := ⟨#v[192, 168, 1, 2]⟩

/-- An established connection with four bytes queued to send, none sent. -/
def established : TCP.Socket :=
  let s := Socket.new 64 64
  { s with
    state := .established
    tuple := some { localEp := { addr := here, port := 80 }, remoteEp := { addr := peer, port := 49500 } }
    localSeqNo := ⟨10001⟩, remoteLastSeq := ⟨10001⟩, sndMax := ⟨10001⟩, remoteSeqNo := ⟨5000⟩
    remoteLastAck := some ⟨5000⟩, remoteLastWin := 64, advertisedEdge := ⟨5064⟩, remoteWinLen := 2
    txBuffer := (s.txBuffer.enqueueSlice "abcd".toUTF8).1 }

/-- Each invariant names a socket built to break it, and only it. -/
def eachInvariantBites : TestM Unit := do
  checkEq "the base socket satisfies the invariants" established.broken []
  let s := established
  let opening := { s with txBuffer := (Socket.new 64 64).txBuffer }
  let cases : List (String × TCP.Socket) := [
    ("buffers well formed", { s with txBuffer := { s.txBuffer with len := 65 } }),
    ("assembler well formed", { s with assembler := { s.assembler with contigs := [⟨0, 5⟩] } }),
    -- After the peer's FIN, held data need not lie before the edge.
    ("assembler fits the window", { s with
      state := .closeWait, rxFinReceived := true
      assembler := { s.assembler with contigs := [⟨60, 10⟩] } }),
    ("advertised window fits the buffer", { s with advertisedEdge := s.advertisedEdge.add 1 }),
    ("advertised window fits the buffer", { opening with state := .synSent, remoteLastWin := 65 }),
    ("send sequence", { s with remoteLastSeq := s.localSeqNo.add 5 }),
    ("receive sequence", { s with remoteLastAck := some (s.rcvNxt.add 1) }),
    ("window scales in range", { s with remoteWinShift := 15 }),
    ("remote MSS in range", { s with remoteMss := minRemoteMss - 1 }),
    ("tuple matches state", { s with tuple := none }),
    ("FIN matches state", { s with state := .closeWait }),
    -- Four bytes are queued.
    ("sent data fits the queue", { s with sndMax := s.localSeqNo.add 5 }),
    ("largest send window in range", { s with maxSndWnd := (0xFFFF <<< 14) + 1 }),
    ("window fits its scale", { s with
      rxBuffer := (Socket.new 70000 64).rxBuffer, advertisedEdge := s.rcvNxt.add 65536 }),
    ("held data lies before the edge", { s with
      advertisedEdge := s.rcvNxt.add 12
      assembler := { s.assembler with contigs := [⟨10, 5⟩] } }),
    ("queues match state", { s with state := .finWait2 }),
    ("queues match state", { opening with
      state := .synReceived, assembler := { s.assembler with contigs := [⟨10, 5⟩] } }),
    -- Our SYN has not gone, and an ACK has.
    ("passive open acknowledged", { opening with
      state := .synReceived, listenEndpoint := { port := 80 } }),
    -- Our SYN has gone, and an ACK is still owed.
    ("passive open acknowledged", { opening with
      state := .synReceived, listenEndpoint := { port := 80 }
      sndMax := s.localSeqNo.add 1, remoteLastAck := none }),
    ("passive open acknowledged", { opening with
      state := .synSent, listenEndpoint := { port := 80 } }),
    ("close timer matches state", { s with timer := .close ⟨0⟩ }),
    -- The peer's window is 2.
    ("probe timer matches window", { s with timer := .zeroWindowProbe ⟨0⟩ ⟨1000000⟩ })]
  for (name, broken) in cases do
    checkEq s!"{name} flags a socket breaking it" broken.broken [name]
  -- The peer's window allows two of the four queued bytes.
  let send (payload : String) : Socket.Sent :=
    { packet := { src := here, dst := peer, hopLimit := 64, segment := {
        srcPort := 80, dstPort := 49500, control := .psh, seqNumber := s.localSeqNo,
        ackNumber := some s.rcvNxt, windowLen := 64, windowScale := none, maxSegSize := none,
        sackPermitted := false, sackRanges := [], timestamp := none, payload := payload.toUTF8 } },
      isZeroWindowProbe := false, isKeepAlive := false, isFastRetransmit := false }
  check "sendsQueuedData passes queued data inside the window" (s.sendsQueuedData (send "ab"))
  check "sendsQueuedData flags data that is not queued" !(s.sendsQueuedData (send "aX"))
  check "sendsQueuedData flags data outside the window" !(s.sendsQueuedData (send "abc"))
  -- Past it, a fast retransmission holds only what was sent before.
  check "sendsQueuedData flags a fast retransmission of new data outside the window"
    !(s.sendsQueuedData { send "abc" with isFastRetransmit := true })
  let sent := { s with sndMax := s.localSeqNo.add 3 }
  check "sendsQueuedData lets a fast retransmission of what was sent past the window"
    (sent.sendsQueuedData { send "abc" with isFastRetransmit := true })
  check "sendsQueuedData flags new data behind what was sent"
    !(sent.sendsQueuedData { send "abcd" with isFastRetransmit := true })
  check "sendsQueuedData lets only a fast retransmission past the window"
    !(sent.sendsQueuedData (send "abc"))
  -- `sentFitsQueue` rules out `sndMax` behind SND.UNA, but the property does not
  -- rely on it.
  for n in [1, 2 ^ 31 - 1] do
    let behind := { s with sndMax := s.localSeqNo.sub n }
    check s!"sendsQueuedData flags new data past the window with `sndMax` {n} behind SND.UNA"
      !(behind.sendsQueuedData { send "abc" with isFastRetransmit := true })

def cx0 : TCP.Context :=
  { now := ⟨0⟩, addresses := [{ address := here, prefixLen := 24 }], isn := ⟨10000⟩ }

/-- A segment from the peer, port 49500 to 80, offering window scaling on a
SYN. -/
def seg (control : Wire.Control) (seq : Nat) (ack : Option Nat) (payload : ByteArray) :
    Wire.TcpRepr :=
  { srcPort := 49500, dstPort := 80, control, seqNumber := ⟨seq.toUInt32⟩,
    ackNumber := ack.map (⟨·.toUInt32⟩), windowLen := 1000,
    windowScale := if control == .syn then some 0 else none, maxSegSize := none,
    sackPermitted := false, sackRanges := [], timestamp := none, payload }

/-- smoltcp scales the window of its SYN|ACK, which went unscaled, to find
the edge of the receive window. With a 128 KiB buffer (scale 2) it accepts
data 200,000 bytes ahead, which its assembler records unwritten and later
delivers stale; smoltcp 0.14.0 fails `len_written == payload_len` there in
debug builds (smoltcp-rs/smoltcp#1227). smollet records the edge the peer
reads, 65,535 bytes on (ADR 0010), and answers such data with an ACK.
Once the handshake completes it announces its scaled window, twice that,
with one ACK, which smoltcp never sends. -/
def synWindowUnscaled : TestM Unit := do
  let .ok s := (Socket.new 131072 64).listen { port := 80 }
    | check "SYN window: listen" false
  let (s, _) := s.process cx0 peer here (seg .syn 1000 none .empty)
  let (s, _) := s.dispatch cx0
  checkEq "SYN window: the SYN|ACK's window is read unscaled"
    (s.remoteLastWin, s.remoteWinShift, s.receiveWindow.2.diff s.receiveWindow.1, s.broken)
    (65535, 2, 65535, [])
  let (s, _) := s.process cx0 peer here (seg .none 1001 (some 10001) .empty)
  let (s, update) := s.dispatch cx0
  let (s, again) := s.dispatch cx0
  checkEq "SYN window: the scaled window is announced once the handshake completes"
    (update.map (·.segment.windowLen), again.isSome, s.receiveWindow.2.diff s.receiveWindow.1)
    (some 32768, false, 131072)
  let (s, reply) := s.process cx0 peer here
    (seg .none (1001 + 200000) (some 10001) ⟨#[88, 88, 88, 88]⟩)
  checkEq "SYN window: data past the window is answered and not recorded"
    (reply.isSome, s.assembler.ranges, s.broken) (true, [], [])

/-- smoltcp records the peer's SYN as the last ACK sent after a SYN|ACK in
SYN-SENT, so that an ACK is owed, and measures our SYN's window from there.
When that window is zero, or our SYN has not gone yet, RCV.NXT is past the
edge, and smoltcp's `last_scaled_window` panics if asked before the ACK
goes. smollet measures the window from RCV.NXT (ADR 0010). -/
def synAckWindow : TestM Unit := do
  let remote : Endpoint := { addr := peer, port := 49500 }
  -- The peer's SYN arrives before ours has gone: a simultaneous open.
  let .ok s := (Socket.new 64 64).connect cx0 remote { port := 80 }
    | check "SYN|ACK window: connect" false
  let (s, _) := s.process cx0 peer here (seg .syn 1000 none .empty)
  checkEq "SYN|ACK window: before our SYN, nothing left of a zero window"
    (s.state, s.ackToTransmit, s.lastScaledWindow, s.broken) (.synReceived, true, some 0, [])
  -- Our SYN advertised a zero window.
  let .ok s := (Socket.new 0 64).connect cx0 remote { port := 80 }
    | check "SYN|ACK window: connect" false
  let (s, _) := s.dispatch cx0
  let (s, _) := s.process cx0 peer here (seg .syn 1000 (some 10001) .empty)
  checkEq "SYN|ACK window: after a zero window, nothing left of it"
    (s.state, s.ackToTransmit, s.lastScaledWindow, s.broken) (.established, true, some 0, [])

/-- An RST in SYN-RECEIVED returns a socket to LISTEN keeping the ACK it
sent its last peer. smoltcp keeps it for the next peer too, and measures
that connection's window from the last one's (ADR 0010). -/
def relisten : TestM Unit := do
  let .ok s := (Socket.new 64 64).listen { port := 80 }
    | check "relisten: listen" false
  let (s, _) := s.process cx0 peer here (seg .syn 1000 none .empty)
  let (s, _) := s.dispatch cx0
  let (s, _) := s.process cx0 peer here (seg .rst 1001 none .empty)
  let (s, _) := s.process cx0 peer here (seg .syn 900000 none .empty)
  checkEq "relisten: a new peer has been advertised nothing"
    (s.state, s.remoteLastAck, s.broken) (.synReceived, none, [])

/-- The right edge of the receive window never moves left (#100). RFC 7323
§2.4: "The receiver MUST honor, as in window, any segment that would have been
in window for any <ACK> sent by the receiver." A scaled window rounds down, so
an ACK after data can advertise an edge a few bytes before the last one. -/
def edgeStays : TestM Unit := do
  -- A buffer of 131,072 bytes, whose window is scaled by 2.
  let syn := { seg .syn 1000 none .empty with windowScale := some 0 }
  let .ok l := (Socket.new 131072 64).listen { port := 80 } | check "edge: listen" false
  let (s, _) := l.process cx0 peer here syn
  let (r, _) := s.dispatch cx0
  let (s, _) := r.process cx0 peer here (seg .none 1001 (some 10001) .empty)
  let win (p : Option Packet) := p.map fun p =>
    (p.segment.ackNumber.map (·.val), p.segment.windowLen)
  let (s, p) := s.dispatch cx0
  checkEq "edge: the whole buffer is advertised"
    (s.remoteWinShift, win p, s.advertisedEdge.val) (2, some (some 1001, 32768), 132073)
  -- One byte, and the ACK `dispatch` sends for it.
  let (a, _) := s.process cx0 peer here (seg .psh 1001 (some 10001) "a".toUTF8)
  let (a, p) := a.dispatch { cx0 with now := ⟨20000⟩ }
  checkEq "edge: an ACK sent later advertises three bytes less, and the edge stays"
    (win p, a.advertisedEdge.val) (some (some 1002, 32767), 132073)
  let (b, _) := a.process cx0 peer here (seg .psh 132070 (some 10001) "xyz".toUTF8)
  checkEq "edge: those three bytes are taken" (b.assembler.ranges, b.broken)
    ([(131068, 131071)], [])
  let (b, _) := a.process cx0 peer here (seg .psh 132073 (some 10001) "w".toUTF8)
  checkEq "edge: a byte past the edge is not" b.assembler.ranges []
  -- Three bytes out of order, and the ACK `process` answers at once.
  let (c, _) := s.process cx0 peer here (seg .psh 1002 (some 10001) "bc".toUTF8)
  let (c, p) := c.process cx0 peer here (seg .psh 1001 (some 10001) "a".toUTF8)
  checkEq "edge: an ACK sent at once does the same"
    (win p, c.advertisedEdge.val, c.broken) (some (some 1004, 32767), 132073, [])
  -- The window the peer sees is filled and then read: an update goes.
  let fill (s : TCP.Socket) (n : Nat) := (s.process cx0 peer here
    (seg .psh s.rcvNxt.val.toNat (some 10001) ⟨Array.replicate n 65⟩)).1
  let f := fill (fill (fill a 60000) 60000) 11068
  let (f, p) := f.dispatch { cx0 with now := ⟨40000⟩ }
  checkEq "edge: the window is full but for the bytes rounded away"
    (win p, f.advertisedEdge.val, f.rxBuffer.window) (some (some 132070, 0), 132073, 3)
  let .ok (f, _) := f.recvSlice 131072 | check "edge: read" false
  let (f, p) := f.dispatch { cx0 with now := ⟨40000⟩ }
  checkEq "edge: read, the window is announced again"
    (win p, f.advertisedEdge.val) (some (some 132070, 32768), 263142)
  -- A FIN at the edge puts RCV.NXT one past it: that edge is not kept.
  let g := fill (fill a 60000) 60000
  let (g, _) := g.process cx0 peer here
    (seg .fin 121002 (some 10001) ⟨Array.replicate 11071 65⟩)
  let (g, _) := g.dispatch { cx0 with now := ⟨40000⟩ }
  checkEq "edge: after a FIN at the edge" (g.state, g.rcvNxt.val, g.advertisedEdge.val, g.broken)
    (.closeWait, 132074, 132074, [])
  -- A connection that ends in SYN-RECEIVED leaves no edge to the next, whose
  -- peer starts a little lower.
  let (n, _) := r.process cx0 peer here (seg .rst 1001 none .empty)
  let (n, _) := n.process cx0 peer here { syn with seqNumber := ⟨500⟩ }
  let (n, _) := n.dispatch cx0
  checkEq "edge: a new connection's edge is its own" (r.advertisedEdge.val, n.advertisedEdge.val)
    (66536, 66036)

/-- smoltcp queues text that follows the peer's FIN. After a FIN at the
window's edge RCV.NXT is one past it, and smoltcp's window test then accepts a
segment about 2³¹ on, which its assembler records and its buffer has no room
for; smoltcp 0.14.0 fails `len_written == payload_len` there in debug builds.
smollet ignores text after the FIN, as RFC 9293 asks (ADR 0011). -/
def textAfterFin : TestM Unit := do
  let .ok s := (Socket.new 64 64).listen { port := 80 }
    | check "text after FIN: listen" false
  let (s, _) := s.process cx0 peer here (seg .syn 1000 none .empty)
  let (s, _) := s.dispatch cx0
  let (s, _) := s.process cx0 peer here (seg .none 1001 (some 10001) .empty)
  -- The data fills the window, and the FIN takes RCV.NXT past its edge.
  let (atEdge, _) := s.process cx0 peer here
    (seg .fin 1001 (some 10001) ⟨Array.replicate 64 65⟩)
  checkEq "text after FIN: a FIN at the edge takes RCV.NXT past it"
    (atEdge.state, atEdge.rcvNxt.val, atEdge.advertisedEdge.val, atEdge.broken)
    (.closeWait, 1066, 1065, [])
  let (far, _) := atEdge.process cx0 peer here
    (seg .none (1066 + 2147483647) (some 10001) ⟨#[88]⟩)
  checkEq "text after FIN: a segment 2³¹ on is not recorded"
    (far.rxBuffer.len, far.assembler.ranges, far.broken) (64, [], [])
  -- A FIN mid-window: what follows it is not queued.
  let (mid, _) := s.process cx0 peer here (seg .fin 1001 (some 10001) "abcd".toUTF8)
  let (mid, _) := mid.process cx0 peer here (seg .none 1006 (some 10001) "efgh".toUTF8)
  checkEq "text after FIN: data after a FIN mid-window is not queued"
    (mid.state, mid.rxBuffer.len, mid.assembler.ranges, mid.broken) (.closeWait, 4, [], [])

/-- A connection to test the peer's FIN on: 64 bytes of receive buffer, all of
it offered, and the peer's text from 1001 on. -/
def finSocket : TCP.Socket :=
  let l := ((Socket.new 64 64).listen { port := 80 }).toOption.getD (Socket.new 64 64)
  let (s, _) := l.process cx0 peer here (seg .syn 1000 none .empty)
  let (s, _) := s.dispatch cx0
  (s.process cx0 peer here (seg .none 1001 (some 10001) .empty)).1

/-- The peer's text, the bytes 0, 1, 2 and so on, from its byte `first`. -/
def finText (first n : Nat) : ByteArray := ⟨(Array.range n).map fun i => (first + i).toUInt8⟩

/-- A segment of `n` bytes of that text at `seq`. -/
def finSend (s : TCP.Socket) (control : Wire.Control) (seq n : Nat) (ack := 10001) (cx := cx0) :
    TCP.Socket × Option Packet :=
  s.process cx peer here (seg control seq (some ack) (finText (seq - 1001) n))

def finHolds (s : TCP.Socket) : TCP.State × Nat × Nat × List String :=
  (s.state, s.rcvNxt.val.toNat, s.rxBuffer.len, s.broken)

/-- What an ACK acknowledges, and its window. -/
def finAcks (p : Option Packet) : Option (Wire.Control × Option Nat × UInt16) :=
  p.map fun p => (p.segment.control, p.segment.ackNumber.map (·.val.toNat), p.segment.windowLen)

/-- After the delayed ACK's 10 ms. -/
def finSoon : TCP.Context := { cx0 with now := ⟨20000⟩ }

/-- A FIN is taken only once all the text before it is received, and not when
that text was cut to the window (#115). RFC 9293 §3.10.7.4 trims "off any
portions that lie outside the window (including SYN and FIN)". smoltcp takes
the FIN, and the reader is given a short stream and its end. -/
def finAfterCutText : TestM Unit := do
  let s := finSocket
  -- Text past the window, by one byte and by many.
  for n in [65, 100, 1000] do
    let (c, _) := finSend s .fin 1001 n
    checkEq s!"FIN: after {n} bytes in a window of 64, not taken" (finHolds c)
      (.established, 1065, 64, [])
    let (c, p) := c.dispatch finSoon
    checkEq s!"FIN: after {n} bytes, the 64 are acknowledged" (finAcks p)
      (some (.none, some 1065, 0))
    -- The first bytes are read, and the window opens again.
    let .ok (c, got) := c.recvSlice 64 | check "FIN: read" false
    let (c, _) := c.dispatch finSoon
    if n ≤ 128 then
      -- The peer sends the rest and the FIN, alone or with all the text.
      for from_ in [1065, 1001] do
        let (c, _) := finSend c .fin from_ (1001 + n - from_) (cx := finSoon)
        let .ok (c, rest) := c.recvSlice 64 | check "FIN: read the rest" false
        checkEq s!"FIN: after {n} bytes, sent again from {from_}: all the text, then the FIN"
          (c.state, c.rcvNxt.val.toNat, got ++ rest == finText 0 n, c.broken)
          (.closeWait, 1002 + n, true, [])
  -- Text ending at the edge, new or with old text before it: none is cut.
  let (four, _) := finSend s .psh 1001 4
  checkEq "FIN: after text ending at the edge" (finHolds (finSend s .fin 1001 64).1)
    (.closeWait, 1066, 64, [])
  checkEq "FIN: after old text and new ending at the edge"
    (finHolds (finSend four .fin 1003 62).1) (.closeWait, 1066, 64, [])
  checkEq "FIN: after old text and new past the edge"
    (finHolds (finSend four .fin 1003 63).1) (.established, 1005, 4, [])
  let (full, _) := finSend s .psh 1001 64
  let (full, _) := full.dispatch finSoon
  checkEq "FIN: alone at a zero window, taken" (finHolds (finSend full .fin 1065 0).1)
    (.closeWait, 1066, 64, [])
  -- After a hole.
  let (h, _) := finSend s .fin 1005 2
  checkEq "FIN: after a hole, not taken" (finHolds h, h.assembler.ranges)
    ((.established, 1001, 0, []), [(4, 6)])
  checkEq "FIN: with the text that fills the hole" (finHolds (finSend h .fin 1001 6).1)
    (.closeWait, 1008, 6, [])
  checkEq "FIN: the hole filled, not taken until sent again"
    (finHolds (finSend h .psh 1001 4).1) (.established, 1007, 6, [])
  -- A peer that sent text past its FIN: held already, it puts RCV.NXT past it.
  let (o, _) := finSend s .psh 1005 2
  checkEq "FIN: before text already held, not taken" (finHolds (finSend o .fin 1001 4).1)
    (.established, 1007, 6, [])
  -- After the FIN text is ignored, whatever comes with it (ADR 0011), and so
  -- is another FIN, but not the ACK they come with (#151).
  let (a, _) := finSend four .fin 1005 0
  let .ok (a, _) := a.sendSlice "abc".toUTF8 | check "FIN: send" false
  let (a, _) := a.dispatch cx0
  let (t, r) := finSend a .fin 1006 2 10004
  checkEq "FIN: another, after text past the first"
    (finHolds t, t.localSeqNo.val, t.txBuffer.len, r.isNone)
    ((.closeWait, 1006, 4, []), 10004, 0, true)
  let (t, _) := finSend a .fin 1008 2 10004
  checkEq "FIN: another, after a hole past the first" (finHolds t, t.localSeqNo.val, t.txBuffer.len)
    ((.closeWait, 1006, 4, []), 10004, 0)

/-- A FIN is taken after text already received (#112). RFC 9293 §3.4 counts
the FIN in the segment's length, so the segment's last sequence number is in
the window. smoltcp measures the segment by its text, and drops it. -/
def finAfterOldText : TestM Unit := do
  let s := finSocket
  let (four, _) := finSend s .psh 1001 4
  let (a, r) := finSend four .fin 1003 2
  checkEq "FIN: after old text, taken" (finHolds a, r.isNone) ((.closeWait, 1006, 4, []), true)
  checkEq "FIN: after old text, acknowledged" (finAcks (a.dispatch finSoon).2)
    (some (.none, some 1006, 60))
  checkEq "FIN: the whole segment sent again with a FIN" (finHolds (finSend four .fin 1001 4).1)
    (.closeWait, 1006, 4, [])
  let (b, _) := finSend four .fin 1003 6
  checkEq "FIN: after old text and new" (finHolds b, b.rxBuffer.contents == finText 0 8)
    ((.closeWait, 1010, 8, []), true)
  checkEq "FIN: before RCV.NXT, not taken" (finHolds (finSend four .fin 1001 2).1)
    (.established, 1005, 4, [])
  -- Text alone, already received, is still answered with an ACK.
  let (t, r) := finSend four .psh 1003 2
  checkEq "FIN: old text without one" (finHolds t, finAcks r)
    ((.established, 1005, 4, []), some (.none, some 1005, 60))
  let (h, _) := finSend s .fin 1005 2
  let (h, _) := finSend h .psh 1001 4
  checkEq "FIN: sent again after a hole is filled" (finHolds (finSend h .fin 1005 2).1)
    (.closeWait, 1008, 6, [])
  -- At a zero window the segment is not acceptable: it is answered with an
  -- ACK, and the peer then sends its FIN alone.
  let (full, _) := finSend s .psh 1001 64
  let (full, _) := full.dispatch finSoon
  let (z, r) := finSend full .fin 1063 2
  checkEq "FIN: after old text at a zero window, not taken" (finHolds z, finAcks r)
    ((.established, 1065, 64, []), some (.none, some 1065, 0))
  checkEq "FIN: then alone, taken" (finHolds (finSend z .fin 1065 0).1) (.closeWait, 1066, 64, [])
  -- After our close.
  let (fw1, _) := four.close.dispatch cx0
  checkEq "FIN: after old text, in FIN-WAIT-1" (finHolds (finSend fw1 .fin 1003 2).1)
    (.closing, 1006, 4, [])
  let (tw, _) := finSend fw1 .fin 1003 2 10002
  checkEq "FIN: after old text, with the ACK of ours" (finHolds tw) (.timeWait, 1006, 4, [])
  -- TIME-WAIT: the FIN again is acknowledged, and restarts it.
  let late := { cx0 with now := ⟨5000000⟩ }
  for (what, seq, n) in [("alone", 1005, 0), ("with its text", 1003, 2),
      -- No peer sends this: another FIN, after what was the first.
      ("one past it", 1004, 2)] do
    let (t, r) := finSend tw .fin seq n 10002 late
    checkEq s!"FIN: again in TIME-WAIT, {what}"
      (finHolds t, t.timer == Timer.setForClose late.now, finAcks r)
      ((.timeWait, 1006, 4, []), true, some (.none, some 1006, 60))

/-- Another FIN after the peer's is ignored, and the rest of its segment
processed (#151): RFC 9293 §3.10.7.4 checks the ACK before the FIN. smoltcp drops
the segment, or refuses it if it starts before RCV.NXT. -/
def secondFin : TestM Unit := do
  let taken (s : TCP.Socket) := (finHolds s, s.localSeqNo.val, s.remoteWinLen)
  let four := (finSend finSocket .fin 1001 4).1
  let .ok (wait, _) := four.sendSlice "abc".toUTF8 | check "second FIN: send" false
  let (wait, _) := wait.dispatch cx0
  let (closing, _) := (finSend (finSocket.close.dispatch cx0).1 .fin 1001 4).1.dispatch finSoon
  let (last, _) := four.close.dispatch cx0
  -- Alone, after text already received, and after more text.
  for (what, seq, n) in [("alone", 1006, 0), ("after old text", 1004, 2), ("after more", 1006, 2)] do
    let fin (s : TCP.Socket) (ack : Nat) := (s.process cx0 peer here
      { seg .fin seq (some ack) (finText (seq - 1001) n) with windowLen := 77 }).1
    checkEq s!"second FIN: in CLOSE-WAIT, {what}" (taken (fin wait 10004))
      ((.closeWait, 1006, 4, []), 10004, 77)
    checkEq s!"second FIN: in CLOSING, {what}" (taken (fin closing 10001))
      ((.closing, 1006, 4, []), 10001, 77)
    checkEq s!"second FIN: in CLOSING, with the ACK of ours, {what}" (fin closing 10002).state
      .timeWait
    checkEq s!"second FIN: in LAST-ACK, {what}" (taken (fin last 10001))
      ((.lastAck, 1006, 4, []), 10001, 77)
    checkEq s!"second FIN: in LAST-ACK, with the ACK of ours, {what}" (fin last 10002).state .closed
  -- From before RCV.NXT to just past the window, 1066, no segment is acceptable:
  -- neither end of it lies in the window. One octet less, and its FIN does.
  for (n, state) in [(61, TCP.State.lastAck), (60, .closed)] do
    checkEq s!"second FIN: in LAST-ACK, after {n} octets from before RCV.NXT"
      (finSend last .fin 1005 n 10002).1.state state
  -- At a zero window the ACK is taken: "special allowance should be made to
  -- accept valid ACKs".
  let (full, _) := (finSend finSocket .psh 1001 64).1.dispatch finSoon
  let (full, _) := (finSend full .fin 1065 0).1.close.dispatch finSoon
  checkEq "second FIN: at a zero window" (full.state, full.receiveWindow.1 == full.receiveWindow.2,
    (finSend full .fin 1066 0 10002).1.state) (.lastAck, true, .closed)
  -- The first FIN just past a zero window leaves the window empty: a FIN half
  -- the sequence space on is not in it.
  let (past, _) := (finSend finSocket .psh 1001 64).1.dispatch finSoon
  let (past, _) := finSend (past.close.dispatch finSoon).1 .fin 1065 0
  checkEq "second FIN: far from the window a FIN past it leaves"
    (past.state, past.receiveWindow.1.val.toNat, past.receiveWindow.2.val.toNat,
      (finSend past .fin (1066 + 2 ^ 31 - 2) 0 10002).1.state) (.closing, 1066, 1066, .closing)
  -- The peer's own FIN again lies before RCV.NXT, and is answered with an ACK.
  let (t, r) := wait.process cx0 peer here
    { seg .fin 1005 (some 10004) .empty with windowLen := 77 }
  checkEq "second FIN: the peer's own again" (taken t, finAcks r)
    (((.closeWait, 1006, 4, []), 10001, 1000), some (.none, some 1006, 60))

/-- After a FIN just past a full window, RCV.NXT is one past the edge until the
next ACK goes, and the window is empty (#153). RFC 9293 §3.10.7.4, Table 6,
accepts an empty segment at RCV.NXT there, and nothing else. smoltcp takes the
window for one with room. It drops that segment, and accepts one 2³¹ - 1 on. -/
def windowPastEdge : TestM Unit := do
  let (full, _) := (finSend finSocket .psh 1001 64).1.dispatch finSoon
  let (past, _) := finSend full .fin 1065 0
  checkEq "window past the edge: empty"
    (past.state, past.advertisedEdge.val.toNat, past.receiveWindow.1.val.toNat,
      past.receiveWindow.2.val.toNat, past.broken) (.closeWait, 1065, 1066, 1066, [])
  for (what, seq, n, window) in [("empty, at RCV.NXT", 1066, 0, 77), ("text at RCV.NXT", 1066, 1, 1000),
      ("empty, before RCV.NXT", 1065, 0, 1000), ("empty, 2³¹ - 1 on", 1066 + 2 ^ 31 - 1, 0, 1000)] do
    let (t, r) := past.process cx0 peer here
      { seg .none seq (some 10001) (finText 0 n) with windowLen := 77 }
    checkEq s!"window past the edge: {what}" (finHolds t, t.remoteWinLen, r.isNone)
      (finHolds past, window, window == 77)

/-- An RST is taken or dropped by its sequence number alone, whatever text it
carries (#128). RFC 9293 §3.5.3: "A reset is valid if its sequence number is
in the window", and §3.4 has it processed "even when the receive window is
zero" (MUST-66). smoltcp tests it by the range its text covers. -/
def resetBySeq : TestM Unit := do
  let s := finSocket
  let (full, _) := (finSend s .psh 1001 64).1.dispatch finSoon
  -- The FIN at the window's edge takes RCV.NXT, 1066, one past the edge.
  let (past, _) := finSend s .fin 1001 64
  checkEq "RST: the sockets it is sent to" (finHolds full, finHolds past)
    ((.established, 1065, 64, []), (.closeWait, 1066, 64, []))
  let cases : List (String × TCP.Socket × Nat × Bool) := [
    ("at RCV.NXT", s, 1001, true),
    ("at the window's last octet", s, 1064, true),
    ("just before RCV.NXT", s, 1000, false),
    ("two before RCV.NXT", s, 999, false),
    ("just past the window", s, 1065, false),
    ("half the sequence space on", s, 1001 + 2 ^ 31, false),
    ("at RCV.NXT, zero window", full, 1065, true),
    ("just before RCV.NXT, zero window", full, 1064, false),
    ("just past RCV.NXT, zero window", full, 1066, false),
    ("half the sequence space on, zero window", full, 1065 + 2 ^ 31, false),
    ("at RCV.NXT, past the edge", past, 1066, true),
    ("at the edge, before RCV.NXT", past, 1065, false),
    ("half the sequence space on, past the edge", past, 1066 + 2 ^ 31, false)]
  for (what, s, seq, resets) in cases do
    for n in [0, 1, 4, 100] do
      let (t, r) := s.process cx0 peer here (seg .rst seq none (finText 0 n))
      checkEq s!"RST: {what}, {n} bytes of text"
        (t.state, t.rcvNxt.val.toNat, t.rxBuffer.len, t.broken, r.isSome)
        (if resets then .closed else s.state, s.rcvNxt.val.toNat, s.rxBuffer.len, [], false)

/-- What a segment `dispatch` sent carries: its control, sequence number
and ACK number. -/
def sentSeg (p : Option Packet) : Option (Wire.Control × Nat × Option Nat) :=
  p.map fun p => (p.segment.control, p.segment.seqNumber.val.toNat,
    p.segment.ackNumber.map (·.val.toNat))

/-- `close` in SYN-RECEIVED (#35). smoltcp moves to FIN-WAIT-1 at once, with
our SYN unacknowledged and no FIN sent: the peer's ACK of the SYN is then
taken for the ACK of the FIN, and the FIN never goes; a SYN|ACK not yet sent
is replaced by a FIN, and one lost is retransmitted as a FIN. smollet keeps
the socket in SYN-RECEIVED, sending and resending the SYN|ACK, until the
handshake completes; then it moves to FIN-WAIT-1 and sends the FIN after the
SYN, or to LAST-ACK if the peer's FIN came first. An RST closes it rather
than returning it to LISTEN. -/
def closeInSynReceived : TestM Unit := do
  let .ok s := (Socket.new 64 64).listen { port := 80 }
    | check "close in SYN-RECEIVED: listen" false
  let (s, _) := s.process cx0 peer here (seg .syn 1000 none .empty)
  -- Closed before the SYN|ACK has gone: it goes first.
  let (early, synAck) := s.close.dispatch cx0
  checkEq "close in SYN-RECEIVED: a SYN|ACK not yet sent still goes"
    (early.state, sentSeg synAck, early.broken) (.synReceived, some (.syn, 10000, some 1001), [])
  let (s, _) := s.dispatch cx0
  let s := s.close
  checkEq "close in SYN-RECEIVED: the socket waits for its SYN to be acknowledged"
    (s.state, s.broken) (.synReceived, [])
  -- The SYN|ACK is lost: it is resent, not replaced by a FIN.
  let (_, resent) := s.dispatch { cx0 with now := ⟨5000000⟩ }
  checkEq "close in SYN-RECEIVED: a lost SYN|ACK is resent"
    (sentSeg resent) (some (.syn, 10000, some 1001))
  -- The handshake completes: FIN-WAIT-1, with the FIN after our SYN.
  let (acked, _) := s.process cx0 peer here (seg .none 1001 (some 10001) .empty)
  let (acked, fin) := acked.dispatch cx0
  checkEq "close in SYN-RECEIVED: the ACK of our SYN brings the FIN"
    (acked.state, sentSeg fin, acked.broken) (.finWait1, some (.fin, 10001, some 1001), [])
  let (acked, _) := acked.process cx0 peer here (seg .none 1001 (some 10002) .empty)
  checkEq "close in SYN-RECEIVED: the ACK of our FIN gives FIN-WAIT-2"
    (acked.state, acked.broken) (.finWait2, [])
  -- The peer's FIN comes with its ACK of our SYN: LAST-ACK, and our FIN.
  let (lastAck, r) := s.process cx0 peer here (seg .fin 1001 (some 10001) .empty)
  check "close in SYN-RECEIVED: the peer's FIN draws no reply of its own" r.isNone
  let (lastAck, fin) := lastAck.dispatch cx0
  checkEq "close in SYN-RECEIVED: the peer's FIN gives LAST-ACK and our FIN"
    (lastAck.state, sentSeg fin, lastAck.broken) (.lastAck, some (.fin, 10001, some 1002), [])
  let (lastAck, _) := lastAck.process cx0 peer here (seg .none 1002 (some 10002) .empty)
  checkEq "close in SYN-RECEIVED: the ACK of our FIN closes it"
    (lastAck.state, lastAck.broken) (.closed, [])
  -- An RST closes the socket: it does not listen again.
  let (reset, _) := s.process cx0 peer here (seg .rst 1001 none .empty)
  checkEq "close in SYN-RECEIVED: an RST closes it"
    (reset.state, reset.tuple.isNone, reset.broken) (.closed, true, [])
  -- Listening again forgets the close: the next handshake gives ESTABLISHED.
  let .ok s := reset.listen { port := 80 }
    | check "close in SYN-RECEIVED: listen again" false
  let (s, _) := s.process cx0 peer here (seg .syn 5000 none .empty)
  let (s, _) := s.dispatch cx0
  let (s, _) := s.process cx0 peer here (seg .none 5001 (some 10001) .empty)
  checkEq "close in SYN-RECEIVED: listening again forgets the close"
    (s.state, s.broken) (.established, [])

/-- RFC 7323 §2.3 limits the window scale to 14. smoltcp gives a receive
buffer of exactly 2³⁰ bytes, the largest its `Socket::new` accepts, scale
15; smollet clamps it to 14, and buffers that need less keep smoltcp's
scale. The scale is computed here rather than from a socket, which would
allocate the buffer. Issue #27. -/
def windowScaleClamped : TestM Unit := do
  let scales := [65535, 65536, 131072, (1 <<< 30) - 1, 1 <<< 30, 1 <<< 40].map Socket.winShiftFor
  checkEq "window scale: the capacity's bit length past 16, at most 14" scales
    [0, 1, 2, 14, 14, 14]

/-- An ACK for data queued but never sent (#85). RFC 9293 §3.10.7.4: "If
the ACK acks something not yet sent (SEG.ACK > SND.NXT), then send an ACK,
drop the segment, and return." -/
def ackOfUnsentData : TestM Unit := do
  let .ok s := (Socket.new 64 64).listen { port := 80 }
    | check "unsent ACK: listen" false
  let (s, _) := s.process cx0 peer here (seg .syn 1000 none .empty)
  let (s, _) := s.dispatch cx0
  let (s, _) := s.process cx0 peer here (seg .none 1001 (some 10001) .empty)
  -- Nothing of it sent: six bytes queued, and an ACK for all six.
  let .ok (s1, n) := s.sendSlice "abcdef".toUTF8 | check "unsent ACK: send" false
  let (s1, reply) := s1.process cx0 peer here (seg .none 1001 (some 10007) .empty)
  checkEq "unsent ACK: nothing sent, all acknowledged"
    (n, s1.state, s1.txBuffer.len, s1.localSeqNo.val, s1.remoteLastSeq.val,
      reply.map (·.segment.ackNumber))
    (6, .established, 6, 10001, 10001, some (some ⟨1001⟩))
  -- The data is still there to send.
  let (_, next) := s1.dispatch cx0
  checkEq "unsent ACK: nothing sent, then sent"
    (next.map fun p => (p.segment.seqNumber.val, p.segment.payload.size)) (some (10001, 6))
  -- Part of it sent: three bytes sent, three more queued, an ACK for six.
  let .ok (s2, _) := s.sendSlice "abc".toUTF8 | check "unsent ACK: send" false
  let (s2, sent) := s2.dispatch cx0
  let .ok (s2, _) := s2.sendSlice "def".toUTF8 | check "unsent ACK: send" false
  let (s2, reply) := s2.process cx0 peer here (seg .none 1001 (some 10007) .empty)
  checkEq "unsent ACK: three sent, six acknowledged"
    (sent.map (·.segment.payload.size), s2.txBuffer.len, s2.localSeqNo.val,
      s2.remoteLastSeq.val, reply.map (·.segment.ackNumber))
    (some 3, 6, 10001, 10004, some (some ⟨1001⟩))
  -- An ACK of what was sent is taken.
  let (s2, _) := s2.process cx0 peer here (seg .none 1001 (some 10004) .empty)
  checkEq "unsent ACK: an ACK of what was sent is taken"
    (s2.txBuffer.len, s2.localSeqNo.val) (3, 10004)
  -- A retransmission timeout rewinds `remoteLastSeq` to SND.UNA, but what
  -- went before it may still be acknowledged.
  let .ok (s3, _) := s.sendSlice "abcdef".toUTF8 | check "unsent ACK: send" false
  let (s3, _) := s3.dispatch cx0
  let (s3, _) := s3.prepare { cx0 with now := ⟨2000000⟩ }
  checkEq "unsent ACK: rewound by a retransmission timeout"
    (s3.remoteLastSeq.val, s3.sndMax.val) (10001, 10007)
  let (s3, reply) := s3.process cx0 peer here (seg .none 1001 (some 10007) .empty)
  checkEq "unsent ACK: an ACK of what went before the rewind is taken"
    (s3.txBuffer.len, s3.localSeqNo.val, reply.isNone) (0, 10007, true)
  -- A zero-window probe's byte may be acknowledged.
  let .ok (s4, _) := s.sendSlice "abc".toUTF8 | check "unsent ACK: send" false
  let (s4, _) := s4.process cx0 peer here
    { seg .none 1001 (some 10001) .empty with windowLen := 0 }
  let (s4, probe) := s4.dispatch { cx0 with now := ⟨2000000⟩ }
  checkEq "unsent ACK: a zero-window probe goes"
    (probe.map fun p => (p.segment.seqNumber.val, p.segment.payload.size)) (some (10001, 1))
  let (s4, _) := s4.process cx0 peer here (seg .none 1001 (some 10002) .empty)
  checkEq "unsent ACK: an ACK of the probe's byte is taken"
    (s4.txBuffer.len, s4.localSeqNo.val) (2, 10002)

/-- #86: an old segment does not set the peer's window. RFC 9293 §3.10.7.4
takes SEG.WND only "If (SND.WL1 < SEG.SEQ or (SND.WL1 = SEG.SEQ and SND.WL2
=< SEG.ACK))". -/
def oldSegmentWindow : TestM Unit := do
  let .ok s := (Socket.new 64 64).listen { port := 80 }
    | check "old window: listen" false
  let (s, _) := s.process cx0 peer here (seg .syn 1000 none .empty)
  let (s, _) := s.dispatch cx0
  let (s, _) := s.process cx0 peer here (seg .none 1001 (some 10001) .empty)
  -- RFC 9293's ACK in SYN-RECEIVED sets SND.WL1 and SND.WL2 (RFC 1122
  -- §4.2.2.20 (f)).
  checkEq "old window: SYN-RECEIVED's ACK sets SND.WL1 and SND.WL2"
    (s.state, s.sndWl1.val, s.sndWl2.val, s.remoteWinLen) (.established, 1001, 10001, 1000)
  -- So does the SYN|ACK in SYN-SENT (RFC 1122 §4.2.2.20 (c)).
  let .ok a := (Socket.new 64 64).connect cx0 { addr := peer, port := 49500 } { port := 80 }
    | check "old window: connect" false
  let (a, _) := a.dispatch cx0
  let (a, _) := a.process cx0 peer here
    { seg .syn 5000 (some 10001) .empty with windowLen := 300 }
  checkEq "old window: SYN-SENT's SYN|ACK sets SND.WL1 and SND.WL2"
    (a.state, a.sndWl1.val, a.sndWl2.val, a.remoteWinLen) (.established, 5000, 10001, 300)
  -- The peer sends "ab" with window 10, then "cd" with window 50, and the
  -- second arrives first.
  let older := { seg .none 1001 (some 10001) "ab".toUTF8 with windowLen := 10 }
  let newer := { seg .none 1003 (some 10001) "cd".toUTF8 with windowLen := 50 }
  let (s1, _) := s.process cx0 peer here newer
  checkEq "old window: the newer segment's window is taken" s1.remoteWinLen 50
  let (s1, _) := s1.process cx0 peer here older
  checkEq "old window: the older segment's window is not"
    (s1.remoteWinLen, s1.rxBuffer.len) (50, 4)
  -- In order, each window is taken.
  let (s2, _) := s.process cx0 peer here older
  let (s2, _) := s2.process cx0 peer here newer
  checkEq "old window: in order, the last window is taken" s2.remoteWinLen 50
  -- A pure ACK with the same SEG.SEQ and a later SEG.ACK updates it.
  let .ok (s3, _) := s.sendSlice "xyz".toUTF8 | check "old window: send" false
  let (s3, _) := s3.dispatch cx0
  let (s3, _) := s3.process cx0 peer here
    { seg .none 1001 (some 10004) .empty with windowLen := 0 }
  checkEq "old window: a later ACK at the same SEG.SEQ is taken"
    (s3.remoteWinLen, s3.localSeqNo.val) (0, 10004)
  -- A window update: same SEG.SEQ, same SEG.ACK, window opened.
  let (s3, _) := s3.process cx0 peer here
    { seg .none 1001 (some 10004) .empty with windowLen := 30 }
  checkEq "old window: a window update is taken" s3.remoteWinLen 30
  -- An old segment whose ACK advances SND.UNA: the ACK is taken, the
  -- window is not, and SND.WL1 and SND.WL2 stay.
  let .ok (s4, _) := s.sendSlice "xyz".toUTF8 | check "old window: send" false
  let (s4, _) := s4.dispatch cx0
  let (s4, _) := s4.process cx0 peer here newer
  let (s4, _) := s4.process cx0 peer here
    { seg .none 1001 (some 10004) "ab".toUTF8 with windowLen := 10 }
  checkEq "old window: an old segment's ACK is taken, its window is not"
    (s4.remoteWinLen, s4.localSeqNo.val, s4.sndWl1.val, s4.sndWl2.val, s4.rxBuffer.len)
    (50, 10004, 1003, 10001, 4)
  -- An old pure ACK with another window is not a duplicate ACK: RFC 5681
  -- §2 (e) asks that "the advertised window in the incoming
  -- acknowledgment equals the advertised window in the last incoming
  -- acknowledgment".
  let .ok (s5, _) := s.sendSlice "xyz".toUTF8 | check "old window: send" false
  let (s5, _) := s5.dispatch cx0
  let (s5, _) := s5.process cx0 peer here newer
  let (s5, _) := s5.process cx0 peer here
    { seg .none 1001 (some 10001) .empty with windowLen := 20 }
  checkEq "old window: an old ACK with another window is no duplicate"
    (s5.remoteWinLen, s5.localRxDupAcks) (50, 0)
  -- An ACK below SND.UNA, at the same SEG.SEQ, changes nothing:
  -- `windowFresh` takes a window only if SND.UNA =< SEG.ACK (#99).
  let (s3, _) := s3.process cx0 peer here
    { seg .none 1001 (some 10001) .empty with windowLen := 5 }
  checkEq "old window: an older ACK at the same SEG.SEQ is not"
    (s3.remoteWinLen, s3.localSeqNo.val) (30, 10004)

/-- #148: the segment that completes SYN-RECEIVED gives its window, even one
that starts before the peer's SYN. RFC 9293 §3.10.7.4: "enter ESTABLISHED state
and continue processing with the variables below set to: SND.WND <- SEG.WND,
SND.WL1 <- SEG.SEQ, SND.WL2 <- SEG.ACK", with no test of SND.WL1. -/
def completingWindow : TestM Unit := do
  let window (s : TCP.Socket) :=
    (s.state, s.remoteWinLen, s.maxSndWnd, s.sndWl1.val, s.sndWl2.val)
  let syn := { seg .syn 1000 none .empty with windowLen := 5 }
  -- "bcd" of the text lies after the SYN, and reaches into the window.
  let early (control : Wire.Control) :=
    { seg control 999 (some 10001) "abcd".toUTF8 with windowLen := 77 }
  let .ok l := (Socket.new 64 64).listen { port := 80 } | check "completing window: listen" false
  let (l, _) := l.process cx0 peer here syn
  let (l, _) := l.dispatch cx0
  checkEq "completing window: the SYN's" (window l) (.synReceived, 5, 5, 1000, 10000)
  let (s, _) := l.process cx0 peer here (early .none)
  checkEq "completing window: a segment before the SYN gives its window"
    (window s, s.rxBuffer.len) ((.established, 77, 77, 999, 10001), 2)
  let (s, _) := l.process cx0 peer here (early .fin)
  checkEq "completing window: so does one with a FIN"
    (window s, s.rxBuffer.len) ((.closeWait, 77, 77, 999, 10001), 2)
  -- With a close queued.
  let (s, _) := l.close.process cx0 peer here (early .none)
  checkEq "completing window: and one that carries out a close" (window s)
    (.finWait1, 77, 77, 999, 10001)
  -- A smaller window is taken too, and MAX.SND.WND stays the SYN's.
  let (s, _) := l.process cx0 peer here { early .none with windowLen := 0 }
  checkEq "completing window: a zero window" (window s) (.established, 0, 5, 999, 10001)
  -- A simultaneous open.
  let .ok a := (Socket.new 64 64).connect cx0 { addr := peer, port := 49500 } { port := 80 }
    | check "completing window: connect" false
  let (a, _) := a.dispatch cx0
  let (a, _) := a.process cx0 peer here syn
  checkEq "completing window: a simultaneous open" a.state .synReceived
  let (a, _) := a.dispatch cx0
  let (a, _) := a.process cx0 peer here (early .none)
  checkEq "completing window: a simultaneous open's is taken" (window a)
    (.established, 77, 77, 999, 10001)
  -- From then on an old segment's window is not taken (#86).
  let (s, _) := l.process cx0 peer here (seg .none 1001 (some 10001) .empty)
  let (s, _) := s.process cx0 peer here (early .none)
  checkEq "completing window: once synchronized, an old segment's is not" (window s)
    (.established, 1000, 1000, 1001, 10001)

/-- #99: an ACK below SND.UNA is ignored, and the segment's text taken. RFC
9293 §3.10.7.4: "If the ACK is a duplicate (SEG.ACK =< SND.UNA), it can be
ignored." RFC 5961's check, there, discards the segment and answers it with
an ACK only for an ACK below SND.UNA - MAX.SND.WND. -/
def oldAck : TestM Unit := do
  let .ok s := (Socket.new 64 64).listen { port := 80 } | check "old ACK: listen" false
  let (s, _) := s.process cx0 peer here (seg .syn 1000 none .empty)
  let (s, _) := s.dispatch cx0
  let (s, _) := s.process cx0 peer here (seg .none 1001 (some 10001) .empty)
  let .ok (s, _) := s.sendSlice "abcdef".toUTF8 | check "old ACK: send" false
  let (s, _) := s.dispatch cx0
  -- Three bytes are acknowledged, with a smaller window than the largest,
  -- and then a duplicate ACK arrives.
  let ack := { seg .none 1001 (some 10004) .empty with windowLen := 100 }
  let (s, _) := s.process cx0 peer here ack
  let (s, _) := s.process cx0 peer here ack
  checkEq "old ACK: MAX.SND.WND is the largest window, not the last"
    (s.remoteWinLen, s.maxSndWnd) (100, 1000)
  let sending (s : TCP.Socket) :=
    ((s.localSeqNo.val, s.remoteLastSeq.val, s.sndMax.val, s.txBuffer.len),
     (s.remoteWinLen, s.maxSndWnd, s.sndWl1.val, s.sndWl2.val),
     (s.localRxDupAcks, s.localRxLastAck.map (·.val)))
  checkEq "old ACK: one duplicate ACK is counted" (sending s)
    ((10004, 10007, 10007, 3), (100, 1000, 1001, 10004), (1, some 10004))
  -- Text in order with an older ACK, and another window.
  let (t, r) := s.process cx0 peer here
    { seg .psh 1001 (some 10001) "xy".toUTF8 with windowLen := 7 }
  checkEq "old ACK: the text is taken" (t.rxBuffer.len, r.isNone) (2, true)
  checkEq "old ACK: nothing of the sending side changes" (sending t) (sending s)
  check "old ACK: nor the timers and estimators it would feed"
    (t.timer == s.timer && t.rtte == s.rtte && t.congestion == s.congestion)
  -- A later segment's window is not taken either, as SND.WL1 alone would.
  let (t, _) := t.process cx0 peer here
    { seg .psh 1003 (some 10001) "z".toUTF8 with windowLen := 7 }
  checkEq "old ACK: a later segment's window is not taken" (t.rxBuffer.len, sending t) (3, sending s)
  -- A pure old ACK is no duplicate ACK, and does not clear their count.
  let (t, _) := s.process cx0 peer here { seg .none 1001 (some 10001) .empty with windowLen := 100 }
  checkEq "old ACK: a pure one is not counted" (sending t) (sending s)
  -- The peer's "xy" carries ACK 10001 and its "zw" ACK 10004, and "zw"
  -- arrives first: "xy" fills the hole.
  let .ok (h, _) := (s.sendSlice "g".toUTF8) | check "old ACK: send again" false
  let (h, _) := h.process cx0 peer here (seg .psh 1003 (some 10007) "zw".toUTF8)
  checkEq "old ACK: out of order, the text waits" (h.rxBuffer.len, h.localSeqNo.val) (0, 10007)
  let (h, r) := h.process cx0 peer here (seg .psh 1001 (some 10004) "xy".toUTF8)
  checkEq "old ACK: the hole is filled, and acknowledged at once"
    (h.rxBuffer.len, h.localSeqNo.val, r.bind (·.segment.ackNumber.map (·.val)))
    (4, 10007, some 1005)
  -- MAX.SND.WND, 1000, below SND.UNA is still taken, and one further not.
  let (t, r) := s.process cx0 peer here (seg .psh 1001 (some 9004) "xy".toUTF8)
  checkEq "old ACK: MAX.SND.WND below SND.UNA" (t.rxBuffer.len, r.isNone) (2, true)
  let (t, r) := s.process cx0 peer here (seg .psh 1001 (some 9003) "xy".toUTF8)
  checkEq "old ACK: further below, the segment is dropped and answered with an ACK"
    (t.rxBuffer.len, sending t, r.map fun p => (p.segment.control, p.segment.ackNumber.map (·.val)))
    (0, sending s, some (.none, some 1001))
  let (_, r) := t.process cx0 peer here (seg .psh 1001 (some 9003) "xy".toUTF8)
  check "old ACK: one such ACK a second" r.isNone
  -- Out of the window, a segment is answered with an ACK whatever its ACK.
  let (t, r) := s.process cx0 peer here (seg .psh 900 (some 10001) "xy".toUTF8)
  checkEq "old ACK: out of the window, answered with an ACK"
    (t.rxBuffer.len, r.bind (·.segment.ackNumber.map (·.val))) (0, some 1001)
  -- In LAST-ACK an old ACK does not acknowledge our FIN.
  let (l, _) := s.process cx0 peer here (seg .fin 1001 (some 10007) .empty)
  let (l, _) := l.close.dispatch cx0
  let (t, r) := l.process cx0 peer here (seg .none 1002 (some 10004) .empty)
  checkEq "old ACK: in LAST-ACK, answered with an ACK"
    (t.state, t.localSeqNo.val, r.isSome) (.lastAck, 10007, true)
  let (t, _) := t.process cx0 peer here (seg .none 1002 (some 10008) .empty)
  checkEq "old ACK: LAST-ACK then ends" t.state .closed
  -- A connection that ends in SYN-RECEIVED leaves no window to the next.
  let .ok n := (Socket.new 64 64).listen { port := 80 } | check "old ACK: relisten" false
  let (n, _) := n.process cx0 peer here (seg .syn 1000 none .empty)
  let (n, _) := n.process cx0 peer here (seg .rst 1001 none .empty)
  let (n, _) := n.process cx0 peer here { seg .syn 2000 none .empty with windowLen := 10 }
  checkEq "old ACK: MAX.SND.WND is the new connection's" (n.state, n.maxSndWnd) (.synReceived, 10)

/-- The context at `ms` milliseconds. -/
private def at_ (ms : Nat) : TCP.Context := { cx0 with now := ⟨(ms * 1000).toUInt64⟩ }

/-- The socket after an empty ACK from the peer. -/
private def peerAck (s : TCP.Socket) (ms ack : Nat) (wnd : UInt16) : TCP.Socket :=
  (s.process (at_ ms) peer here { seg .none 1001 (some ack) .empty with windowLen := wnd }).1

/-- What `dispatch` sends: its control, sequence number and text. -/
private def sends (s : TCP.Socket) (ms : Nat) :
    TCP.Socket × Option (Wire.Control × Nat × String) :=
  let (s, p) := s.dispatch (at_ ms)
  (s, p.map fun p => (p.segment.control, p.segment.seqNumber.val.toNat,
    String.fromUTF8! p.segment.payload))

/-- When the retransmission timer expires at a zero window, the window is
probed (#129). RFC 9293 §3.8.6: "If the window shrinks to zero, the TCP
implementation MUST probe it in the standard way" (MUST-35), and §3.8.4 sends
keep-alives only "when no sent data is outstanding" (MUST-26). smoltcp leaves
its timer idle, and so sends nothing, or keep-alives if they are on. -/
def probesAfterTimeout : TestM Unit := do
  for (what, interval) in [("", none), (", keep-alive on", some (Duration.ofMillis 1000))] do
    let .ok (s, _) := (finSocket.setKeepAlive interval).sendSlice "abc".toUTF8
      | check "probe: send" false
    let (s, _) := s.dispatch cx0
    let s := peerAck s 0 10001 0
    -- The timer expires at 1 s: nothing may go, and the first probe is due
    -- one timeout later, backed off to 2 s.
    let (s, p) := sends s 1000
    checkEq s!"probe: the timer expires at a zero window{what}" p none
    checkEq s!"probe: then a probe is due{what}"
      (s.timer, s.pollAt (at_ 1000))
      (.zeroWindowProbe ⟨3000000⟩ (.ofMillis 2000), .time ⟨3000000⟩)
    let (s, p) := sends s 2999
    checkEq s!"probe: not before it is due{what}" p none
    let (s, p) := sends s 3000
    checkEq s!"probe: the first unacknowledged byte{what}" p (some (.none, 10001, "a"))
    checkEq s!"probe: the next is due after twice as long{what}" (s.pollAt (at_ 3000))
      (.time ⟨7000000⟩)
    let (s, p) := sends s 7000
    checkEq s!"probe: again, unanswered{what}" p (some (.none, 10001, "a"))
    -- The probe's ACK opens the window, and the rest goes.
    let (_, p) := sends (peerAck s 7100 10002 1000) 7100
    checkEq s!"probe: the window opens{what}" p (some (.psh, 10002, "bc"))
  -- With the window open, or our SYN to send again, nothing changes.
  let .ok (s, _) := finSocket.sendSlice "abc".toUTF8 | check "probe: send" false
  let (s, _) := s.dispatch cx0
  checkEq "probe: the timer expires with the window open" (sends s 1000).2
    (some (.psh, 10001, "abc"))
  let .ok c := (Socket.new 64 64).connect cx0 { addr := peer, port := 49500 } { port := 80 }
    | check "probe: connect" false
  let (c, _) := c.dispatch cx0
  let (c, p) := sends c 1000
  checkEq "probe: a SYN is sent again, and its timer set" (p.map (·.1), c.timer.isRetransmit)
    (some .syn, true)

/-- Data in flight when an ACK of the rest closes the window is still sent
again (#134). RFC 6298 §5 (5.2) turns the retransmission timer off "When all
outstanding data has been acknowledged". smoltcp gives it up for the
zero-window probe timer, which knows nothing of what is in flight. -/
def resendsAfterPartialAck : TestM Unit := do
  -- When the socket next acts by itself, in ms, rounded up.
  let due (s : TCP.Socket) (ms : Nat) : Option Nat := match s.pollAt (at_ ms) with
    | .time t => some ((t.micros.toNat + 999) / 1000)
    | _ => none
  for (what, interval) in [("", none), (", keep-alive on", some (Duration.ofMillis 1000))] do
    let .ok (s, _) := (finSocket.setKeepAlive interval).sendSlice "abcdef".toUTF8
      | check "partial ACK: send" false
    let (s, _) := s.dispatch cx0
    let s := peerAck s 10 10004 0
    checkEq s!"partial ACK: the timer still runs{what}"
      (s.localSeqNo.val.toNat, s.remoteLastSeq.val.toNat, s.timer.isRetransmit)
      (10004, 10007, true)
    -- The window opens: "def", lost, goes when the timer expires.
    let o := peerAck s 20 10004 1000
    let some t := due o 20 | check s!"partial ACK: nothing due, window open{what}" false
    checkEq s!"partial ACK: nothing before the timer expires{what}" (sends o (t - 1)).2 none
    checkEq s!"partial ACK: the lost data goes again{what}" (sends o t).2
      (some (.psh, 10004, "def"))
    -- The window stays closed: the first lost byte probes it.
    let some t := due s 10 | check s!"partial ACK: nothing due, window closed{what}" false
    let (s, p) := sends s t
    checkEq s!"partial ACK: the timer expires at a zero window{what}" (p, s.timer.isZeroWindowProbe)
      (none, true)
    let some t := due s t | check s!"partial ACK: no probe due{what}" false
    checkEq s!"partial ACK: the probe is the first lost byte{what}" (sends s t).2
      (some (.none, 10004, "d"))
  -- All that was in flight is acknowledged, and more is queued: probe.
  let .ok (s, _) := finSocket.sendSlice "abc".toUTF8 | check "partial ACK: send" false
  let (s, _) := s.dispatch cx0
  let .ok (s, _) := s.sendSlice "def".toUTF8 | check "partial ACK: send" false
  checkEq "partial ACK: nothing left in flight" (peerAck s 10 10004 0).timer.isZeroWindowProbe true

/-- Our FIN, alone in flight, is sent again after three duplicate ACKs (#135),
as data is, and the retransmission timer is set behind it. RFC 9293 §3.4
counts the FIN in sequence space so that it "can be retransmitted and
acknowledged without confusion". smoltcp sends nothing, and turns the timer
off. -/
def resendsFinAfterDuplicateAcks : TestM Unit := do
  let peerSends (s : TCP.Socket) (ms : Nat) (control : Wire.Control) (seq ack : Nat)
      (wnd : UInt16) :=
    (s.process (at_ ms) peer here { seg control seq (some ack) .empty with windowLen := wnd }).1
  let .ok (queued, _) := finSocket.sendSlice "abc".toUTF8 | check "FIN: send" false
  let (bare, p) := sends finSocket.close 0
  checkEq "FIN: sent" p (some (.fin, 10001, ""))
  let (data, p) := sends queued.close 0
  checkEq "FIN: sent with data" p (some (.fin, 10001, "abc"))
  -- The peer's FIN crosses ours, and is acknowledged.
  let (closing, _) := sends (peerSends bare 5 .fin 1001 10001 1000) 5
  -- The peer's FIN came first (#113).
  let (last, _) := sends (finSend finSocket .fin 1001 0).1.close 0
  -- The peer's sequence number, and the ACK that leaves our FIN alone in flight.
  for (s, state, seq, ack) in [(bare, .finWait1, 1001, 10001), (data, .finWait1, 1001, 10004),
      (closing, TCP.State.closing, 1002, 10001), (last, .lastAck, 1002, 10001)] do
    -- The first changes the window, so it is no duplicate, and the count
    -- starts from it.
    let dup (s : TCP.Socket) := peerSends s 10 .none seq ack 2000
    let s := dup (dup (dup s))
    checkEq s!"FIN: not again after two duplicates, {repr state}" (s.state, (sends s 20).2)
      (state, none)
    let (s, p) := sends (dup s) 20
    checkEq s!"FIN: again after three duplicates, {repr state}" p (some (.fin, ack, ""))
    checkEq s!"FIN: the timer is set behind it, {repr state}"
      (s.timer.isRetransmit, s.pendingFastRetransmit, s.remoteLastSeq.val.toNat)
      (true, false, ack + 1)
    let (s, p) := sends s 21
    checkEq s!"FIN: only once, {repr state}" p none
    checkEq s!"FIN: again when the timer expires, {repr state}" (sends s 60000).2
      (some (.fin, ack, ""))

/-- A fast retransmission that `prepare` builds goes later if it was not sent
(#177), as when `Interface.egress` has run out of budget. smoltcp forgets it,
and leaves the retransmission timer off, so nothing sends the data again.

RFC 9293 §3.8.4 has a keep-alive go only "when no sent data is outstanding"
(MUST-26). smoltcp sends one here. -/
def keepsUnsentFastRetransmission : TestM Unit := do
  let ack (s : TCP.Socket) (n : Nat) := (s.process (at_ 10) peer here (seg .none 1001 (some n) .empty)).1
  let unsent (s : TCP.Socket) := (s.prepare (at_ 20)).1
  let waits (s : TCP.Socket) := (s.pendingFastRetransmit, s.timer.isRetransmit)
  for interval in [none, some (Duration.ofMillis 1000)] do
    let name := if interval.isSome then "keep-alives on" else "keep-alives off"
    let start := finSocket.setKeepAlive interval
    let .ok (queued, _) := start.sendSlice "abcdef".toUTF8 | check "unsent: send" false
    for (what, s, control, text, last) in [("data", queued, Wire.Control.psh, "abcdef", 10007),
        ("FIN", start.close, .fin, "", 10002), ("data and FIN", queued.close, .fin, "abcdef", 10008)] do
      let (s, p) := sends s 0
      checkEq s!"unsent {what}, {name}: sent once" p (some (control, 10001, text))
      let s := unsent (ack (ack (ack (ack s 10001) 10001) 10001) 10001)
      checkEq s!"unsent {what}, {name}: is still to go" (waits s) (true, false)
      checkEq s!"unsent {what}, {name}: is due at once" (s.pollAt (at_ 20)) .now
      checkEq s!"unsent {what}, {name}: is kept however often it is not sent"
        (waits (unsent (unsent s))) (true, false)
      for t in [20, 1500] do
        let (s, p) := sends s t
        checkEq s!"unsent {what}, {name}: goes at {t} ms" p (some (control, 10001, text))
        checkEq s!"unsent {what}, {name}: the timer is set behind it at {t} ms" (waits s) (false, true)
        checkEq s!"unsent {what}, {name}: goes once at {t} ms" (sends s (t + 1)).2 none
      -- Everything is acknowledged first, so there is nothing to send again.
      let (s, p) := sends (ack s last) 20
      checkEq s!"unsent {what}, {name}: does not go once acknowledged" p none
      checkEq s!"unsent {what}, {name}: is forgotten once acknowledged" (waits s) (false, false)
    -- Some is acknowledged first. The rest still goes, as nothing else would
    -- send it.
    let s := unsent (ack (ack (ack (ack (sends queued 0).1 10001) 10001) 10001) 10001)
    checkEq s!"unsent, {name}: the rest goes after a partial ACK" (sends (ack s 10003) 20).2
      (some (.psh, 10003, "cdef"))
  -- No step leaves data outstanding with the timer idle, so this socket is made
  -- up. Its keep-alive is due, and an ACK goes at SND.NXT in its place.
  let .ok (s, _) := finSocket.sendSlice "abc".toUTF8 | check "keep-alive: send" false
  let s := { (sends s 0).1 with keepAlive := some (Duration.ofMillis 1000), timer := .idle (some ⟨0⟩) }
  checkEq "keep-alive: not with data outstanding" (sends s 2000).2 (some (.none, 10004, ""))

/-- The peer's FIN is no duplicate ACK (#139): RFC 5681 §2 (c) asks that "the
SYN and FIN bits are both off". Nor does it break a run of them: §3.2 takes
three for a loss "without any intervening ACKs which move SND.UNA". smoltcp
counts a bare FIN, so that two duplicate ACKs and the FIN are taken for a loss. -/
def finNoDuplicate : TestM Unit := do
  let .ok (s, _) := finSocket.sendSlice "abc".toUTF8 | check "peer's FIN: send" false
  let (s, p) := sends s 0
  checkEq "peer's FIN: data in flight" p (some (.psh, 10001, "abc"))
  let count (s : TCP.Socket) := (s.state, s.localRxDupAcks, s.timer == .fastRetransmit)
  let from_ (s : TCP.Socket) (control : Wire.Control) (seq : Nat) :=
    (s.process (at_ 10) peer here (seg control seq (some 10001) .empty)).1
  let two := from_ (from_ s .none 1001) .none 1001
  checkEq "peer's FIN: two duplicates" (count two) (.established, 2, false)
  let fin := from_ two .fin 1001
  checkEq "peer's FIN: taken, and not counted" (count fin) (.closeWait, 2, false)
  check "peer's FIN: the data does not go again" ((sends fin 20).2.all (·.2.2 != "abc"))
  -- Nor is one that waits for text before it.
  let early := from_ two .fin 1005
  checkEq "peer's FIN: not taken yet, and not counted" (count early) (.established, 2, false)
  -- The third duplicate comes after it.
  let lost := from_ fin .none 1002
  checkEq "peer's FIN: the third duplicate after it" (count lost) (.closeWait, 3, true)
  checkEq "peer's FIN: then the data goes again" (sends lost 20).2 (some (.psh, 10001, "abc"))
  -- One that acknowledges new data starts the count again.
  let (moved, _) := two.process (at_ 10) peer here (seg .fin 1001 (some 10002) .empty)
  checkEq "peer's FIN: with an ACK of new data" (count moved) (.closeWait, 0, false)

/-- Only an ACK of new data starts the count of duplicate ACKs again (#161). RFC
5681 §3.2 takes three for a loss "without any intervening ACKs which move
SND.UNA". smoltcp starts it again on text and on a window update too. -/
def duplicatesInterrupted : TestM Unit := do
  let .ok (s, _) := finSocket.sendSlice "abc".toUTF8 | check "duplicates: send" false
  let (s, _) := sends s 0
  let from_ (s : TCP.Socket) (seq ack : Nat) (text : String := "") (wnd : UInt16 := 1000) :=
    (s.process (at_ 10) peer here
      { seg .none seq (some ack) text.toUTF8 with windowLen := wnd }).1
  let count (s : TCP.Socket) := (s.localRxDupAcks, s.timer == .fastRetransmit)
  let two := from_ (from_ s 1001 10001) 1001 10001
  for (what, between, seq, wnd) in [
      ("text", from_ two 1001 10001 "xy", 1003, 1000),
      ("text out of order", from_ two 1005 10001 "xy", 1001, 1000),
      ("a window update", from_ two 1001 10001 "" 2000, 1001, 2000)] do
    checkEq s!"duplicates: {what} is not counted" (count between) (2, false)
    let lost := from_ between seq 10001 "" wnd
    checkEq s!"duplicates: the third after {what}" (count lost) (3, true)
    checkEq s!"duplicates: the data goes again after {what}" (sends lost 20).2
      (some (.psh, 10001, "abc"))
  -- With text or without, an ACK of new data starts the count again.
  checkEq "duplicates: an ACK of new data" (count (from_ two 1001 10002)) (0, false)
  checkEq "duplicates: text with an ACK of new data" (count (from_ two 1001 10002 "xy")) (0, false)

/-- Text the assembler has no room for is dropped, and answered at once with a
duplicate ACK (#167). RFC 5681 §4.2: "the receiver SHOULD send an immediate
duplicate ACK when it receives a data segment above a gap in the sequence
space". smoltcp drops such text without an answer. -/
def refusedTextAcked : TestM Unit := do
  let take (s : TCP.Socket) (seq : Nat) (text : String) :=
    s.process (at_ 10) peer here (seg .psh seq (some 10001) text.toUTF8)
  let reply (r : Option TCP.Packet) := r.map fun p =>
    (p.segment.control, p.segment.seqNumber.val.toNat, p.segment.ackNumber.map (·.val.toNat),
      p.segment.windowLen)
  let ack := some (Wire.Control.none, 10001, some 1001, 64)
  -- Four octets, each after a gap, are all the ranges the assembler holds.
  let mut full := finSocket
  for seq in [1003, 1005, 1007, 1009] do
    let (s, r) := take full seq "x"
    checkEq s!"refused text: SEQ {seq} is held, and answered" (reply r) ack
    full := s
  let held := [(2, 3), (4, 5), (6, 7), (8, 9)]
  checkEq "refused text: the ranges held" full.assembler.ranges held
  for (what, s) in [("", full), (", delaying ACKs", full.setAckDelay (some (Duration.ofMillis 10)))] do
    let (s, r) := take s 1011 "x"
    checkEq s!"refused text: is answered{what}" (reply r) ack
    checkEq s!"refused text: is dropped{what}" (s.assembler.ranges, s.rxBuffer.len, s.broken)
      (held, 0, [])
    checkEq s!"refused text: is answered once{what}" (sends s 30).2 none
    -- The text before the first gap is still taken.
    let (s, r) := take s 1001 "ab"
    checkEq s!"refused text: the next text is taken{what}" (s.rxBuffer.len, (reply r).map (·.2.2.1))
      (3, some (some 1004))
  -- A SACK block reports text that is held, and never the text refused.
  let (_, r) := take { full with remoteHasSack := true } 1011 "x"
  checkEq "refused text: the SACK block" (r.map (·.segment.sackRanges)) (some [(1003, 1004)])
  -- A FIN after refused text waits, as it does after any gap.
  let (s, r) := full.process (at_ 10) peer here (seg .fin 1011 (some 10001) "x".toUTF8)
  checkEq "refused text: a FIN after it is not taken" (s.state, reply r) (.established, ack)

/-- A FIN with no text, past a gap in the text before it, is ignored, and
answered at once with a duplicate ACK (#169). RFC 5681 §3.2: "A TCP receiver
SHOULD send an immediate duplicate ACK when an out-of-order segment arrives."
smoltcp ignores such a FIN without an answer. -/
def finAfterGapAcked : TestM Unit := do
  let take (s : TCP.Socket) (control : Wire.Control) (seq : Nat) (text : String) (ms := 10) :=
    s.process (at_ ms) peer here (seg control seq (some 10001) text.toUTF8)
  let reply (r : Option TCP.Packet) := r.map fun p =>
    (p.segment.control, p.segment.seqNumber.val.toNat, p.segment.ackNumber.map (·.val.toNat),
      p.segment.windowLen)
  let ack (n : Nat) (wnd : UInt16) := some (Wire.Control.none, 10001, some n, wnd)
  for (what, s) in [(", delaying ACKs", finSocket),
      (", not delaying ACKs", finSocket.setAckDelay none)] do
    -- The four octets before the FIN are lost.
    let (one, r) := take s .fin 1005 ""
    checkEq s!"FIN past a gap: is answered{what}" (reply r) (ack 1001 64)
    checkEq s!"FIN past a gap: is not taken{what}" (finHolds one) (finHolds s)
    checkEq s!"FIN past a gap: is answered once{what}" (sends one 30).2 none
    -- The peer counts each ACK, so none is held back to one a second.
    checkEq s!"FIN past a gap: is answered again at once{what}" (reply (take one .fin 1005 "").2)
      (ack 1001 64)
    -- The text comes, and the FIN again.
    let (all, _) := take one .psh 1001 "abcd"
    let (all, _) := take all .fin 1005 ""
    checkEq s!"FIN past a gap: is taken once the text is there{what}"
      (all.state, all.rcvNxt.val.toNat) (.closeWait, 1006)
  -- With text of its own, the answer is the one the text draws, as before.
  let (s, r) := take finSocket .fin 1005 "ef"
  checkEq "FIN past a gap: with text, is answered" (reply r) (ack 1001 64)
  checkEq "FIN past a gap: with text, is answered once" (sends s 30).2 none
  -- In SYN-RECEIVED it completes the handshake too.
  let (s, _) := ((Socket.new 64 64).listen { port := 80 }).toOption.getD finSocket
    |>.process cx0 peer here (seg .syn 1000 none .empty)
  let (s, _) := s.dispatch cx0
  let (s, r) := take s .fin 1005 ""
  checkEq "FIN past a gap: in SYN-RECEIVED" (s.state, s.rcvNxt.val.toNat, reply r)
    (.established, 1001, ack 1001 64)
  -- In FIN-WAIT-1 and FIN-WAIT-2.
  let (wait1, _) := sends finSocket.close 0
  for (what, s, a) in [("FIN-WAIT-1", wait1, 10001), ("FIN-WAIT-2", wait1, 10002)] do
    let (s, r) := s.process (at_ 10) peer here (seg .fin 1005 (some a) .empty)
    checkEq s!"FIN past a gap: in {what}" (toString (repr s.state), (reply r).map (·.2.2))
      (toString (repr (if a == 10001 then TCP.State.finWait1 else .finWait2)), some (some 1001, 64))
  -- After the peer's FIN there is no gap for another to follow (#151).
  let (closeWait, _) := take finSocket .fin 1001 ""
  let (s, r) := take closeWait .fin 1006 ""
  checkEq "FIN past a gap: a second one is not answered" (finHolds s, reply r)
    (finHolds closeWait, none)
  -- In LAST-ACK the challenge ACK is the only answer, one a second.
  let (lastAck, _) := sends closeWait.close 0
  let (s, r) := take lastAck .fin 1006 ""
  checkEq "FIN past a gap: one challenge ACK in LAST-ACK" (r.map (·.segment.ackNumber))
    (some (some ⟨1002⟩))
  checkEq "FIN past a gap: and no other within the second" (reply (take s .fin 1006 "").2) none

/-- The peer's FIN sent again is answered every time, with text or without, and
not at most once a second (#171). RFC 9293 §3.10.7.4 answers a segment outside the
window with an ACK, and gives no limit. smoltcp limits a FIN with no text, as it
does a challenge ACK. An empty segment with no FIN is still limited: a keep-alive
looks the same as any other. -/
def resentFinAcked : TestM Unit := do
  let take (s : TCP.Socket) (control : Wire.Control) (seq ack : Nat) (ms : Nat) :=
    s.process (at_ ms) peer here (seg control seq (some ack) .empty)
  let acks (r : Option TCP.Packet) := (r.map (·.segment.ackNumber.map (·.val.toNat))).join
  let (closeWait, _) := take finSocket .fin 1001 10001 10
  let (lastAck, _) := sends closeWait.close 10
  let (wait1, _) := sends finSocket.close 0
  let (closing, _) := take wait1 .fin 1001 10001 10
  let (timeWait, _) := take wait1 .fin 1001 10002 10
  for (s, state, ack) in [(closeWait, TCP.State.closeWait, 10001), (lastAck, .lastAck, 10001),
      (closing, .closing, 10001), (timeWait, .timeWait, 10002)] do
    let what := s!"FIN sent again in {(reprStr state).splitOn "." |>.getLast!}"
    checkEq s!"{what}: the state" s.state state
    let (one, r) := take s .fin 1001 ack 20
    checkEq s!"{what}: is answered" (acks r) (some 1002)
    let (two, r) := take one .fin 1001 ack 20
    checkEq s!"{what}: is answered again at the same instant" (acks r) (some 1002)
    checkEq s!"{what}: changes nothing else" (two.state, two.rcvNxt.val.toNat, two.broken)
      (state, 1002, [])
    -- It neither waits for the limit nor uses it up.
    let (three, r) := take two .none 1001 ack 20
    checkEq s!"{what}: leaves the next challenge ACK" (acks r) (some 1002)
    checkEq s!"{what}: is answered after a challenge ACK" (acks (take three .fin 1001 ack 20).2)
      (some 1002)
  -- In TIME-WAIT each one restarts the timer.
  let (s, _) := take timeWait .fin 1001 10002 20
  let (s, _) := take s .fin 1001 10002 500
  checkEq "FIN sent again in TIME-WAIT: restarts the timer" s.timer (.close ⟨240500000⟩)
  -- A keep-alive: no text, just before RCV.NXT.
  let (s, r) := take finSocket .none 1000 10001 20
  checkEq "keep-alive: is answered" (acks r) (some 1001)
  checkEq "keep-alive: not again within the second" (acks (take s .none 1000 10001 1019).2) none
  checkEq "keep-alive: again after a second" (acks (take s .none 1000 10001 1020).2) (some 1001)

/-- Our FIN goes for the first time only inside the peer's window, or alone as
the zero-window probe (#130). RFC 9293 §3.4 counts it in the segment's length,
and RFC 7323 §2.4 has it that "The initial transmission MUST be within the
window announced by the most recent <ACK>". smoltcp sends it once all before
it has gone, whatever the window. -/
def finInWindow : TestM Unit := do
  -- When the socket next acts by itself: 0 for now, or in ms, rounded up.
  let due (s : TCP.Socket) (ms : Nat) : Option Nat := match s.pollAt (at_ ms) with
    | .now => some 0
    | .time t => some ((t.micros.toNat + 999) / 1000)
    | .ingress => none
  let queue (s : TCP.Socket) (wnd : UInt16) (text : String) : TCP.Socket :=
    let s := peerAck s 0 10001 wnd
    if text.isEmpty then s else ((s.sendSlice text.toUTF8).toOption.map (·.1)).getD s
  let fin (seq : Nat) (text := "") : Option (Wire.Control × Nat × String) := some (.fin, seq, text)
  -- The text fills the window: it goes with PSH (MUST-61), and the FIN waits.
  let (s, p) := sends (queue finSocket 6 "abcdef").close 0
  checkEq "FIN: held back by a full window" p (some (.psh, 10001, "abcdef"))
  checkEq "FIN: held back, and not due" ((due s 0).any (· > 0), (sends s 5).2) (true, none)
  checkEq "FIN: goes when the window opens" (sends (peerAck s 10 10007 6) 10).2 (fin 10007)
  checkEq "FIN: goes when the window grows" (sends (peerAck s 10 10001 7) 10).2 (fin 10007)
  checkEq "FIN: goes with text it fits behind" (sends (queue finSocket 7 "abcdef").close 0).2
    (fin 10001 "abcdef")
  -- An ACK of the peer's data goes without it.
  let (a, _) := (peerAck s 5 10001 6).process (at_ 5) peer here
    { seg .psh 1001 (some 10001) "x".toUTF8 with windowLen := 6 }
  checkEq "FIN: held back from an ACK" (sends a 20).2 (some (.none, 10007, ""))
  -- The timer sends the text again without it, as does a fast retransmission.
  checkEq "FIN: held back from a retransmission" (sends s 3000).2 (some (.psh, 10001, "abcdef"))
  let dups := (List.range 4).foldl (fun s _ => peerAck s 10 10001 6) s
  checkEq "FIN: held back from a fast retransmission" (sends dups 20).2
    (some (.psh, 10001, "abcdef"))
  -- All the text is acknowledged and the window closes: the FIN probes it.
  let z := peerAck s 10 10007 0
  let some t := due z 10 | check "FIN: no probe due" false
  checkEq "FIN: not before the probe is due" (decide (t > 10), (sends z (t - 1)).2) (true, none)
  checkEq "FIN: is the probe" (sends z t).2 (fin 10007)
  -- A byte in flight fills the window.
  let (s, _) := sends (queue finSocket 1 "a") 0
  let (s, p) := sends s.close 5
  checkEq "FIN: held back behind a byte in flight" (p, (due s 5).any (· > 5)) (none, true)
  checkEq "FIN: goes after the byte" (sends (peerAck s 10 10002 1) 10).2 (fin 10002)
  -- At a zero window, in FIN-WAIT-1 and in LAST-ACK. The times start at 10 s:
  -- what probes at once is due one timeout after instant 0.
  for (what, s) in [("", finSocket), (", LAST-ACK", (finSend finSocket .fin 1001 0).1)] do
    let ack (s : TCP.Socket) (ms ack : Nat) (wnd : UInt16) : TCP.Socket :=
      (s.process (at_ ms) peer here
        { seg .none s.rcvNxt.val.toNat (some ack) .empty with windowLen := wnd }).1
    -- Any ACK owed for the peer's FIN goes first.
    let zero := (sends (ack s 10000 10001 0) 10000).1.setKeepAlive (some (Duration.ofMillis 1000))
    let .ok (one, _) := zero.sendSlice "a".toUTF8 | check "FIN: send" false
    let (one, p) := sends one.close 10000
    checkEq s!"FIN: a probe's byte carries none{what}" p (some (.psh, 10001, "a"))
    let one := ack one 10010 10002 0
    let some t := due one 10010 | check s!"FIN: no probe due after the byte{what}" false
    checkEq s!"FIN: the next probe{what}" (decide (t > 10010), (sends one t).2) (true, fin 10002)
    -- With nothing queued, at once, as a byte would go. Unanswered, it goes
    -- again after twice as long each time, and no keep-alive between.
    let (s, p) := sends zero.close 10000
    checkEq s!"FIN: probes at once with nothing before it{what}" p (fin 10001)
    let some t := due s 10000 | check s!"FIN: nothing due after it{what}" false
    checkEq s!"FIN: not again at once{what}" (decide (t > 10000), (sends s (t - 1)).2) (true, none)
    let (s, p) := sends s t
    checkEq s!"FIN: again when the timer expires{what}" p (fin 10001)
    let some t' := due s t | check s!"FIN: nothing due after the second{what}" false
    checkEq s!"FIN: backs off{what}" (t' - t, (sends s t').2) (2 * (t - 10000), fin 10001)
    checkEq s!"FIN: acknowledged at a zero window{what}" (ack s (t + 1) 10002 0).state
      (if what.isEmpty then .finWait2 else .closed)
  -- A connection left probing with nothing to send: `close` does not wait.
  let (s, _) := sends (queue finSocket 0 "a") 10000
  let s := peerAck s 10010 10002 0
  checkEq "FIN: a close probes at once" (s.txBuffer.len, (sends s.close 10020).2) (0, fin 10002)
  -- Sent once, it goes again whatever the window (MAY-7).
  let (s, _) := sends (queue finSocket 7 "abcdef").close 0
  let s := peerAck s 10 10007 0
  let some t := due s 10 | check "FIN: nothing due after the window closed" false
  checkEq "FIN: again at a zero window" (sends s t).2 (fin 10007)

/-- A fast retransmission sends no new data past the peer's window (#140). RFC
7323 §2.4: "The initial transmission MUST be within the window announced by the
most recent <ACK>". What was sent before may go again past it (RFC 9293 §3.8.6,
MAY-7), and new data inside it may go along, as in smoltcp, which sends up to
an MSS whatever the window. -/
def fastRetransmitInWindow : TestM Unit := do
  let queue (s : TCP.Socket) (text : String) : TCP.Socket :=
    ((s.sendSlice text.toUTF8).toOption.map (·.1)).getD s
  -- The first of these changes the window, unless it was `wnd` already.
  let dups (s : TCP.Socket) (wnd : UInt16) : TCP.Socket :=
    (List.range 4).foldl (fun s _ => peerAck s 10 10001 wnd) s
  -- Ten bytes queued at a window of 4: four go, and only they go again.
  let (s, p) := sends (queue (peerAck finSocket 0 10001 4) "abcdefghij") 0
  checkEq "fast retransmission: the window's worth goes" p (some (.none, 10001, "abcd"))
  let (r, p) := sends (dups s 4) 20
  checkEq "fast retransmission: nothing past the window" p (some (.none, 10001, "abcd"))
  checkEq "fast retransmission: SND.NXT stays, and the timer is set"
    (r.remoteLastSeq.val, r.sndMax.val, r.timer.isRetransmit) (10005, 10005, true)
  checkEq "fast retransmission: the rest goes as the window opens"
    (sends (peerAck r 30 10005 1000) 30).2 (some (.psh, 10005, "efghij"))
  -- The window has shrunk below what was sent: all of that goes again, and
  -- nothing queued since.
  let (s, p) := sends (queue finSocket "abcdef") 0
  checkEq "fast retransmission: six go" p (some (.psh, 10001, "abcdef"))
  for wnd in [(3 : UInt16), 0] do
    checkEq s!"fast retransmission: what was sent goes past a window of {wnd}"
      (sends (dups (queue s "ghij") wnd) 20).2 (some (.none, 10001, "abcdef"))
  -- The window has grown, though not to all that is queued: new data goes
  -- along, up to its edge.
  checkEq "fast retransmission: new data inside the window goes along"
    (sends (dups (queue s "ghij") 8) 20).2 (some (.none, 10001, "abcdefgh"))
  let behind := { established with sndMax := ⟨10000⟩, timer := Timer.setForFastRetransmit }
  checkEq "fast retransmission: keeps to the window with `sndMax` behind SND.UNA"
    (sends behind 0).2 (some (.none, 10001, "ab"))

/-- A zero-window probe and a keep-alive carry an ACK and a window, which are
honoured as any other's (#116). RFC 7323 §2.4: "The receiver MUST honor, as in
window, any segment that would have been in window for any <ACK> sent by the
receiver." smoltcp forgets what they offered, and takes less. The peer may drop
either segment, so an ACK or a window update that is owed goes first. -/
def probeWindowHonoured : TestM Unit := do
  let sent (s : TCP.Socket) (ms : Nat) := (s.dispatch (at_ ms)).map id fun p =>
    p.map fun p => (p.segment.seqNumber.val.toNat, p.segment.ackNumber.map (·.val.toNat),
      p.segment.windowLen, p.segment.payload.size)
  let recv (s : TCP.Socket) (ms seq n : Nat) (wnd : UInt16) := (s.process (at_ ms) peer here
    { seg .none seq (some 10001) (finText (seq - 1001) n) with windowLen := wnd }).1
  let read (s : TCP.Socket) (n : Nat) := ((s.recvSlice n).toOption.map (·.1)).getD s
  let queue (s : TCP.Socket) := ((s.sendSlice "abcd".toUTF8).toOption.map (·.1)).getD s
  let keepAlive := finSocket.setKeepAlive (some (Duration.ofMillis 1000))
  -- The first keep-alive goes at once.
  let keepAlive := (sent keepAlive 0).1
  -- The peer's window, then the sequence number and size of what goes.
  for (what, s, wnd, seq) in
      [("keep-alive", keepAlive, 1000, 10000), ("probe", queue (recv finSocket 0 1001 0 0), 0, 10001)] do
    -- Eight bytes come, are acknowledged, and are read: 56 bytes of the window
    -- are left, too close to 64 to announce.
    let (s, p) := sent (recv s 10 1001 8 wnd) 100
    checkEq s!"{what}: the text is acknowledged" p (some (10001, some 1009, 56, 0))
    let s := read s 8
    checkEq s!"{what}: no window update is owed" (sent s 200).2 none
    let (s, p) := sent s 5000
    checkEq s!"{what}: goes with the whole window" p (some (seq, some 1009, 64, 1))
    let s := recv s 5010 1009 64 wnd
    checkEq s!"{what}: the window it offered is honoured" (s.rxBuffer.len, s.broken) (64, [])
  -- A window update is owed when the keep-alive is due.
  let s := read (sent (recv keepAlive 10 1001 64 1000) 100).1 64
  let (s, p) := sent s 5000
  checkEq "keep-alive: the window update goes first" p (some (10001, some 1065, 64, 0))
  checkEq "keep-alive: not until the interval is over again" (sent s 5999).2 none
  checkEq "keep-alive: then it goes" (sent s 6000).2 (some (10000, some 1065, 64, 1))
  -- An ACK is delayed when the probe is due.
  let (s, p) := sent (recv (queue (recv finSocket 0 1001 0 0)) 995 1001 8 0) 1000
  checkEq "probe: the delayed ACK goes first" p (some (10001, some 1009, 56, 0))
  let (s, p) := sent s 1000
  checkEq "probe: then the probe, at once" p (some (10001, some 1009, 56, 1))
  checkEq "probe: and no more" (sent s 1000).2 none
  -- So it is for our FIN alone.
  let (s, p) := sends (recv (recv finSocket 0 1001 0 0).close 995 1001 8 0) 1000
  checkEq "probe: the delayed ACK goes before a FIN" p (some (.none, 10001, ""))
  checkEq "probe: then the FIN" (sends s 1000).2 (some (.fin, 10001, ""))

/-- An ACK alone goes at SND.NXT, whatever a retransmission timeout has rewound
(#98). RFC 9293 §3.10.7.4: "<SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>". smoltcp sends
it where sending resumes, which a peer that holds the data drops. It does not
stop the data from going again. After a zero-window probe it goes before the
probe's octet (ADR 0026). -/
def ackAtSndNxt : TestM Unit := do
  let queue (s : TCP.Socket) (text : String) : TCP.Socket :=
    ((s.sendSlice text.toUTF8).toOption.map (·.1)).getD s
  let recv (s : TCP.Socket) (ms seq : Nat) (text : String) (wnd : UInt16) := s.process (at_ ms) peer here
    { seg .none seq (some 10001) text.toUTF8 with windowLen := wnd }
  let seqOf (r : Option Packet) := r.map (·.segment.seqNumber.val.toNat)
  -- Six bytes go, and the window shrinks to two. The timeout sends two again.
  let (s, _) := sends (queue { finSocket with nagle := false } "abcdef") 0
  let (s, p) := sends (recv s 10 1001 "" 2).1 2000
  checkEq "ACK: the timeout sends what fits" p (some (.none, 10001, "ab"))
  let (r, reply) := recv s 2000 900 "x" 2
  checkEq "ACK: the reply to a segment outside the window goes at SND.NXT" (seqOf reply) (some 10007)
  checkEq "ACK: and leaves where sending resumes" (r.remoteLastSeq.val, r.sndMax.val) (10003, 10007)
  let (d, p) := sends (recv s 2000 1001 "x" 2).1 2100
  checkEq "ACK: so does a delayed ACK" p (some (.none, 10007, ""))
  checkEq "ACK: which leaves it too" (d.remoteLastSeq.val, d.sndMax.val, d.timer.isRetransmit)
    (10003, 10007, true)
  -- The window opens: the rest goes again from there.
  checkEq "ACK: the rest is still sent again" (sends (recv d 2200 1002 "" 1000).1 2200).2
    (some (.psh, 10003, "cdef"))
  let (_, p) := sends d 60000
  checkEq "ACK: the timer still sends the first again" p (some (.none, 10001, "ab"))
  checkEq "ACK: so does a challenge ACK, for an ACK of data not sent"
    (seqOf (s.process (at_ 2000) peer here (seg .none 1001 (some 10008) .empty)).2) (some 10007)
  -- With nothing outstanding the two numbers are one, and a keep-alive goes
  -- before it.
  checkEq "ACK: a keep-alive goes at SND.NXT - 1"
    ((sends (finSocket.setKeepAlive (some (Duration.ofMillis 1000))) 0).2.map (·.2.1)) (some 10000)
  -- A probe's octet, and our FIN alone as the probe.
  let zero := (recv finSocket 0 1001 "" 0).1
  let probed := (sends (queue zero "abcd") 10000).1
  checkEq "ACK: the probe's octet has gone" (probed.remoteLastSeq.val, probed.sndMax.val) (10001, 10002)
  checkEq "ACK: before the probe's octet at a zero window"
    (sends (recv probed 10010 1001 "x" 0).1 10100).2 (some (.none, 10001, ""))
  checkEq "ACK: at SND.NXT once the window opens"
    (seqOf (recv probed 10010 900 "x" 0).2, seqOf (recv { probed with remoteWinLen := 5 } 10010 900 "x" 5).2)
    (some 10001, some 10002)
  -- Our SYN is no probe: the peer's SYN offered a window of zero.
  let l := ((Socket.new 64 64).listen { port := 80 }).toOption.getD (Socket.new 64 64)
  let (l, _) := l.process cx0 peer here { seg .syn 1000 none .empty with windowLen := 0 }
  let (l, _) := l.dispatch cx0
  let rewound := { l with remoteLastSeq := l.localSeqNo }
  checkEq "ACK: after our SYN at a zero window"
    (l.state, l.remoteWinLen, rewound.ackSeq == l.sndMax, l.sndMax.val.toNat) (.synReceived, 0, true, 10001)

/-- In LAST-ACK an ACK of nothing new is taken as in the other states (#113).
RFC 9293 §3.10.7.4: "If SND.UNA =< SEG.ACK =< SND.NXT, the send window should be
updated". smoltcp answers it with a challenge ACK and reads no more of it. The
challenge ACK is kept. -/
def windowUpdateInLastAck : TestM Unit := do
  let ack (s : TCP.Socket) (ms ack : Nat) (wnd : UInt16) : TCP.Socket × Option Packet :=
    s.process (at_ ms) peer here { seg .none 1002 (some ack) .empty with windowLen := wnd }
  let replied (r : Option Packet) := r.map fun p =>
    (p.segment.control, p.segment.ackNumber.map (·.val.toNat))
  let queue (s : TCP.Socket) (text : String) : TCP.Socket :=
    ((s.sendSlice text.toUTF8).toOption.map (·.1)).getD s
  let closeWait := (finSend finSocket .fin 1001 0).1
  -- The window is zero: the peer's FIN is acknowledged, and the data waits.
  let (s, p) := sends (queue (ack closeWait 0 10001 0).1 "abcd").close 10
  checkEq "LAST-ACK: the data waits for the window" (s.state, p) (.lastAck, some (.none, 10001, ""))
  let (o, r) := ack s 20 10001 1000
  checkEq "LAST-ACK: a window update is taken, and answered with an ACK"
    (o.state, o.remoteWinLen, replied r) (.lastAck, 1000, some (.none, some 1002))
  checkEq "LAST-ACK: the data and our FIN go at once" (sends o 20).2 (some (.fin, 10001, "abcd"))
  -- One such ACK a second, but every window is taken.
  let (o, r) := ack o 30 10001 500
  checkEq "LAST-ACK: the next update is taken, with no reply" (o.remoteWinLen, r.isNone) (500, true)
  -- A window that shrinks before the data goes.
  let s := (ack (queue closeWait "abcd").close 10 10001 2).1
  checkEq "LAST-ACK: a smaller window is kept to" (sends s 20).2 (some (.none, 10001, "ab"))
  -- An ACK below SND.UNA is answered, and nothing of it taken (#99).
  let (s, _) := sends (queue closeWait "abc") 0
  let s := (ack s 5 10004 1000).1.close
  let (t, r) := ack s 10 10001 5
  checkEq "LAST-ACK: an old ACK's window is ignored"
    (t.remoteWinLen, t.localSeqNo.val, t.localRxDupAcks, replied r)
    (1000, 10004, s.localRxDupAcks, some (.none, some 1002))

/-- ABORT in CLOSED answers an error and changes nothing (#105). RFC
9293 §3.10.5, CLOSED STATE: "Otherwise, return "error: connection does not
exist"". Every other state answers ok. -/
def abortInClosed : TestM Unit := do
  let answer (s : TCP.Socket) := match s.abortErrorCheck with
    | .ok () => "ok"
    | .error .invalidState => "invalid_state"
  let s := Socket.new 64 64
  checkEq "abort: a new socket answers invalid_state" (answer s) "invalid_state"
  let .ok a := s.connect cx0 { addr := peer, port := 49500 } { port := 80 }
    | check "abort: connect" false
  checkEq "abort: every other state answers ok"
    ([State.listen, .synSent, .synReceived, .established, .finWait1, .finWait2, .closeWait,
      .closing, .lastAck, .timeWait].map fun st => answer { a with state := st })
    (List.replicate 10 "ok")
  -- Aborted, with its RST still to go: a second ABORT answers an error, and
  -- the RST still goes, once.
  let (a, _) := a.dispatch cx0
  let a := a.abort
  checkEq "abort: again, before the RST has gone" (answer a, a.abort.state, a.abort.tuple == a.tuple)
    ("invalid_state", .closed, true)
  let (a, rst) := a.dispatch cx0
  let (_, again) := a.dispatch cx0
  checkEq "abort: one RST" (rst.map (·.segment.control), again.isNone) (some .rst, true)

/-- OPEN in TIME-WAIT is refused, and the connection kept (#106). RFC
9293 §3.10.1 answers OPEN in TIME-WAIT, as in every state from SYN-SENT on,
with "error: connection already exists". -/
def openInTimeWait : TestM Unit := do
  let .ok s := (Socket.new 64 64).listen { port := 80 } | check "TIME-WAIT open: listen" false
  let (s, _) := s.process cx0 peer here (seg .syn 1000 none .empty)
  let (s, _) := s.dispatch cx0
  let (s, _) := s.process cx0 peer here (seg .none 1001 (some 10001) .empty)
  let (s, _) := s.close.dispatch cx0
  let (s, _) := s.process cx0 peer here (seg .fin 1001 (some 10002) .empty)
  checkEq "TIME-WAIT open: in TIME-WAIT" s.state .timeWait
  check "TIME-WAIT open: listen is refused"
    (match s.listen { port := 80 } with | .error .invalidState => true | _ => false)
  let connect (s : TCP.Socket) := s.connect cx0 { addr := peer, port := 49500 } { port := 81 }
  check "TIME-WAIT open: connect is refused"
    (match connect s with | .error .invalidState => true | _ => false)
  -- Once TIME-WAIT is over, both are allowed.
  let (s, _) := s.dispatch cx0
  let (s, _) := s.dispatch { cx0 with now := ⟨240000000⟩ }
  checkEq "TIME-WAIT open: over" s.state .closed
  check "TIME-WAIT open: then listen and connect are allowed"
    ((s.listen { port := 80 }).toOption.isSome && (connect s).toOption.isSome)

/-- The RST of an abandoned connection goes at SND.NXT (#107). RFC 9293
§3.10.5: "Send a reset segment: <SEQ=SND.NXT><CTL=RST>". The peer drops one
below its RCV.NXT (§3.10.7.4), so an RST at SND.UNA leaves the peer's end
open. -/
def resetAtSndNxt : TestM Unit := do
  let rst (s : TCP.Socket) (cx : TCP.Context) := (s.dispatch cx).2.map fun p =>
    (p.segment.control, p.segment.seqNumber.val)
  let .ok l := (Socket.new 64 64).listen { port := 80 } | check "RST SEQ: listen" false
  let (l, _) := l.process cx0 peer here (seg .syn 1000 none .empty)
  -- SND.NXT is the ISS until our SYN|ACK goes (#120).
  checkEq "RST SEQ: SYN-RECEIVED, the SYN|ACK not yet sent" (rst l.abort cx0) (some (.rst, 10000))
  let (l, _) := l.dispatch cx0
  checkEq "RST SEQ: SYN-RECEIVED" (rst l.abort cx0) (some (.rst, 10001))
  let (s, _) := l.process cx0 peer here (seg .none 1001 (some 10001) .empty)
  checkEq "RST SEQ: ESTABLISHED, nothing sent" (rst s.abort cx0) (some (.rst, 10001))
  let .ok (s, _) := s.sendSlice "abcdef".toUTF8 | check "RST SEQ: send" false
  let (s, _) := s.dispatch cx0
  checkEq "RST SEQ: six bytes in flight" (rst s.abort cx0) (some (.rst, 10007))
  -- A retransmission timeout, with no room to send again, rewinds
  -- `remoteLastSeq` to SND.UNA, but not SND.NXT.
  let late := { cx0 with now := ⟨2000000⟩ }
  let (r, _) := s.prepare late
  checkEq "RST SEQ: after a retransmission timeout"
    (r.remoteLastSeq.val, rst r.abort late) (10001, some (.rst, 10007))
  -- The timeout that falls due after the abort does not move it either.
  checkEq "RST SEQ: a retransmission timeout after the abort" (rst s.abort late)
    (some (.rst, 10007))
  -- The user timeout's RST, with data in flight after a rewind.
  let t := r.setTimeout (some (.ofMillis 1000))
  checkEq "RST SEQ: a user timeout" (rst t late) (some (.rst, 10007))
  -- SYN-SENT, by ABORT and by CLOSE, before and after our SYN.
  let .ok a := (Socket.new 64 64).connect cx0 { addr := peer, port := 49500 } { port := 80 }
    | check "RST SEQ: connect" false
  let (b, _) := a.dispatch cx0
  checkEq "RST SEQ: SYN-SENT" ([a.abort, a.close, b.abort, b.close].map (rst · cx0))
    [some (.rst, 10000), some (.rst, 10000), some (.rst, 10001), some (.rst, 10001)]

/-- An ACK of our SYN that arrives before the SYN has gone acknowledges
"something not yet sent", and RFC 9293 §3.5.2 answers it with a reset, in
SYN-SENT and SYN-RECEIVED alike; an RST that carries one is dropped
(§3.10.7.3, #120). -/
def ackOfUnsentSyn : TestM Unit := do
  let reply (r : Option TCP.Packet) := r.map fun p =>
    (p.segment.control, p.segment.seqNumber.val, p.segment.ackNumber.isSome)
  let reset := some (Wire.Control.rst, (10001 : UInt32), false)
  let .ok a := (Socket.new 64 64).connect cx0 { addr := peer, port := 49500 } { port := 80 }
    | check "unsent SYN: connect" false
  let (b, _) := a.dispatch cx0
  let synAck := seg .syn 1000 (some 10001) .empty
  let ack := seg .none 1001 (some 10001) .empty
  for (what, repr, answer) in [("a SYN|ACK", synAck, reset), ("an ACK", ack, reset),
      ("an RST|ACK", seg .rst 1000 (some 10001) .empty, none)] do
    let (s, r) := a.process cx0 peer here repr
    checkEq s!"unsent SYN: SYN-SENT, {what}" (s.state, s.localSeqNo.val, s.sndMax.val, reply r)
      (.synSent, 10000, 10000, answer)
  -- The refused SYN|ACK leaves the open as it was.
  let (s, _) := a.process cx0 peer here synAck
  let (s, syn) := s.dispatch cx0
  checkEq "unsent SYN: then our SYN goes" (syn.map (·.segment.control)) (some .syn)
  checkEq "unsent SYN: once it has gone, a SYN|ACK is taken"
    (s.process cx0 peer here synAck).1.state .established
  checkEq "unsent SYN: once it has gone, an RST|ACK closes"
    (b.process cx0 peer here (seg .rst 1000 (some 10001) .empty)).1.state .closed
  -- SYN-RECEIVED, from LISTEN and by a simultaneous open.
  let .ok l := (Socket.new 64 64).listen { port := 80 } | check "unsent SYN: listen" false
  for (what, s) in [("LISTEN", l), ("SYN-SENT", a)] do
    let (s, _) := s.process cx0 peer here (seg .syn 1000 none .empty)
    checkEq s!"unsent SYN: SYN-RECEIVED from {what}" (s.state, s.sndMax.val) (.synReceived, 10000)
    let (s, r) := s.process cx0 peer here ack
    checkEq s!"unsent SYN: SYN-RECEIVED from {what}, an ACK"
      (s.state, s.localSeqNo.val, s.sndMax.val, reply r) (.synReceived, 10000, 10000, reset)
    let (s, r) := s.dispatch cx0
    checkEq s!"unsent SYN: SYN-RECEIVED from {what}, then our SYN|ACK goes"
      (r.map fun p => (p.segment.control, p.segment.seqNumber.val, p.segment.ackNumber.map (·.val)))
      (some (.syn, 10000, some 1001))
    let (s, _) := s.process cx0 peer here ack
    checkEq s!"unsent SYN: SYN-RECEIVED from {what}, and its ACK is taken" s.state .established
    -- Once established, the peer's text is taken.
    let (s, _) := s.process cx0 peer here (seg .none 1001 (some 10001) "abc".toUTF8)
    checkEq s!"unsent SYN: SYN-RECEIVED from {what}, then text" s.rxBuffer.len 3

/-- In SYN-SENT an unacceptable ACK draws an RST whatever else the segment
carries, but for an RST (RFC 9293 §3.10.7.3, #123). smoltcp sends none for
one with PSH or FIN. An acceptable ACK without a SYN is dropped. -/
def badAckInSynSent : TestM Unit := do
  let .ok a := (Socket.new 64 64).connect cx0 { addr := peer, port := 49500 } { port := 80 }
    | check "bad ACK in SYN-SENT: connect" false
  let (s, _) := a.dispatch cx0
  for control in [Wire.Control.none, .psh, .fin, .syn, .rst] do
    for text in ["", "abc"] do
      let what := s!"bad ACK in SYN-SENT: {reprStr control}, {text.length} octets"
      -- The ISS, and one past SND.NXT.
      for ack in [10000, 10002] do
        let (s', r) := s.process cx0 peer here (seg control 1001 (some ack) text.toUTF8)
        checkEq s!"{what}, ACK {ack}"
          (s'.state, s'.rxBuffer.len, r.map fun p =>
            (p.segment.control, p.segment.seqNumber.val, p.segment.ackNumber.isSome))
          (.synSent, 0,
            if control == .rst then none else some (.rst, ack.toUInt32, false))
      if control != .syn && control != .rst then
        let (s', r) := s.process cx0 peer here (seg control 1001 (some 10001) text.toUTF8)
        checkEq s!"{what}, a good ACK is dropped" (s'.state, s'.rxBuffer.len, r.isSome)
          (.synSent, 0, false)
        let (s', r) := s.process cx0 peer here (seg control 1001 none text.toUTF8)
        checkEq s!"{what}, no ACK is dropped" (s'.state, s'.rxBuffer.len, r.isSome)
          (.synSent, 0, false)

/-- Once synchronized, a SYN is answered with a challenge ACK wherever it lies,
and changes nothing (#147). RFC 9293 §3.10.7.4: "if the SYN bit is set,
irrespective of the sequence number, TCP endpoints MUST send a "challenge ACK"
to the remote peer". smoltcp drops one in the window, or with no ACK, without
an answer. -/
def synChallenged : TestM Unit := do
  let states : List TCP.State :=
    [.established, .finWait1, .finWait2, .closeWait, .closing, .lastAck, .timeWait]
  for st in states do
    let timer := if st == .timeWait then Timer.setForClose ⟨0⟩ else finSocket.timer
    let s := { finSocket with state := st, timer }
    for (place, seq) in [("at RCV.NXT", 1001), ("in the window", 1010), ("outside it", 900000)] do
      for ack in [none, some 10001] do
        let what := s!"SYN in {reprStr st}, {place}, {if ack.isSome then "an" else "no"} ACK"
        let syn := seg .syn seq ack "ab".toUTF8
        let (s', r) := s.process (at_ 2000) peer here syn
        checkEq s!"{what}: a challenge ACK"
          (r.map fun p => (p.segment.control, p.segment.seqNumber.val.toNat,
            p.segment.ackNumber.map (·.val.toNat), p.segment.payload.size))
          (some (.none, 10001, some 1001, 0))
        check s!"{what}: nothing changes" (s'.state == st && s'.rxBuffer.len == 0 &&
          s'.rcvNxt == s.rcvNxt && s'.remoteWinLen == s.remoteWinLen && s'.timer == s.timer)
        -- One a second.
        checkEq s!"{what}: not again within a second, but after it"
          ((s'.process (at_ 2999) peer here syn).2.isSome,
           (s'.process (at_ 3000) peer here syn).2.isSome) (false, true)

/-- A SYN in SYN-RECEIVED (#152). RFC 9293 §3.10.7.4: "If the connection was
initiated with a passive OPEN, then return this connection to the LISTEN state
and return. Otherwise, handle per the directions for synchronized states below",
with a challenge ACK. The peer's own SYN, sent again because our SYN|ACK was
lost, lies before the window, and leaves the connection as it was. smoltcp
drops a SYN in the window. -/
def synInSynReceived : TestM Unit := do
  let .ok l := (Socket.new 64 64).listen { port := 80 } | check "SYN in SYN-RECEIVED: listen" false
  let .ok c := (Socket.new 64 64).connect cx0 { addr := peer, port := 49500 } { port := 80 }
    | check "SYN in SYN-RECEIVED: connect" false
  let opened (s : TCP.Socket) := (s.process cx0 peer here (seg .syn 1000 none .empty)).1
  let passive := ((opened l).dispatch cx0).1
  let active := ((opened (c.dispatch cx0).1).dispatch cx0).1
  let challenge := some (Wire.Control.none, 10001, some 1001)
  let reset := some (Wire.Control.rst, 5, none)
  for (kind, s, inWindow) in [("passive", passive, (State.listen, none)),
      ("passive, closed", passive.close, (.closed, none)),
      ("active", active, (.synReceived, challenge))] do
    for (place, seq) in
        [("at RCV.NXT", 1001), ("in the window", 1005), ("the peer's own", 1000)] do
      for (ackName, ack) in
          [("no ACK", none), ("our SYN's ACK", some 10001), ("a bad ACK", some 5)] do
        for text in ["", "abc"] do
          let (s', r) := s.process (at_ 2000) peer here (seg .syn seq ack text.toUTF8)
          checkEq s!"SYN in SYN-RECEIVED, {kind}, {place}, {ackName}, {text.length} octets"
            (s'.state, r.map fun p => (p.segment.control, p.segment.seqNumber.val.toNat,
              p.segment.ackNumber.map (·.val.toNat)))
            (if ack == some 5 then (.synReceived, reset)
              else if seq != 1000 then inWindow else (.synReceived, challenge))
  -- A challenge does not take the place of a SYN|ACK still to go.
  for (kind, s) in [("passive", opened l), ("active", opened c),
      ("active, our SYN gone", opened (c.dispatch cx0).1)] do
    for seq in [1000, 1005] do
      let (s', r) := s.process cx0 peer here (seg .syn seq none .empty)
      checkEq s!"SYN in SYN-RECEIVED, {kind}, SEQ {seq}, before our SYN|ACK"
        (s'.state, r.isSome, (s'.dispatch cx0).2.map (·.segment.control))
        (.synReceived, false, some .syn)

/-- RFC 9293 §3.5.1, Figure 9: a peer that restarts and connects again from the
same port finds the old connection, resets it, and connects (#147). -/
def halfOpenDiscovery : TestM Unit := do
  let cxA : TCP.Context :=
    { now := ⟨0⟩, addresses := [{ address := peer, prefixLen := 24 }], isn := ⟨400⟩ }
  let .ok a := (Socket.new 64 64).connect cxA { addr := here, port := 80 } { port := 49500 }
    | check "half-open: connect" false
  let (a, some syn) := a.dispatch cxA | check "half-open: our SYN" false
  let (b, some ack) := finSocket.process (at_ 0) peer here syn.segment
    | check "half-open: the old connection answers the SYN" false
  let (a, some rst) := a.process cxA here peer ack.segment
    | check "half-open: the ACK is answered" false
  checkEq "half-open: the ACK draws a reset" (a.state, rst.segment.control) (.synSent, .rst)
  let (b, r) := b.process (at_ 10) peer here rst.segment
  checkEq "half-open: which ends the old connection" (b.state, r.isNone) (.closed, true)
  -- The SYN goes again, to a listener now.
  let (_, some syn) := a.dispatch { cxA with now := ⟨2000000⟩ } | check "half-open: the SYN again" false
  let .ok l := (Socket.new 64 64).listen { port := 80 } | check "half-open: listen" false
  let (l, _) := l.process (at_ 2000) peer here syn.segment
  let (_, some synAck) := l.dispatch (at_ 2000) | check "half-open: SYN,ACK" false
  checkEq "half-open: and the peer connects" (a.process cxA here peer synAck.segment).1.state .established

/-- A SYN with no MSS option, or one of 0, gives the default MSS, whatever an
earlier peer of the listener sent (#119). RFC 9293 §3.7.1: "If an MSS Option
is not received at connection setup, TCP implementations MUST assume a default
send MSS of 536" (MUST-15). -/
def mssForgottenByListener : TestM Unit := do
  let .ok l := (Socket.new 64 2048).listen { port := 80 } | check "relisten MSS: listen" false
  let syn (mss : Option UInt16) := { seg .syn 1000 none .empty with maxSegSize := mss }
  let (l, _) := l.process cx0 peer here (syn (some 1400))
  let (l, _) := l.dispatch cx0
  checkEq "relisten MSS: the first peer's" (l.state, l.remoteMss) (.synReceived, 1400)
  let (l, _) := l.process cx0 peer here (seg .rst 1001 (some 10001) .empty)
  checkEq "relisten MSS: back in LISTEN" l.state .listen
  for (what, mss) in [("no option", none), ("an MSS of 0", some 0)] do
    let (s, _) := l.process cx0 peer here (syn mss)
    checkEq s!"relisten MSS: {what}" (s.state, s.remoteMss) (.synReceived, 536)
    let (s, _) := s.dispatch cx0
    let (s, _) := s.process cx0 peer here (seg .none 1001 (some 10001) .empty)
    let .ok (s, _) := s.sendSlice ("".pushn 'a' 700).toUTF8 | check "relisten MSS: send" false
    checkEq s!"relisten MSS: {what}, the text sent"
      ((s.dispatch cx0).2.map (·.segment.payload.size)) (some 536)

def suite : TestM Unit := do
  check "a new socket satisfies the invariants" (Socket.new 64 64).broken.isEmpty
    s!"breaks {(Socket.new 64 64).broken}"
  eachInvariantBites
  synWindowUnscaled
  synAckWindow
  relisten
  edgeStays
  textAfterFin
  finAfterCutText
  finAfterOldText
  secondFin
  windowPastEdge
  resetBySeq
  closeInSynReceived
  windowScaleClamped
  ackOfUnsentData
  oldSegmentWindow
  completingWindow
  oldAck
  probesAfterTimeout
  resendsAfterPartialAck
  resendsFinAfterDuplicateAcks
  keepsUnsentFastRetransmission
  finNoDuplicate
  duplicatesInterrupted
  refusedTextAcked
  finAfterGapAcked
  resentFinAcked
  finInWindow
  fastRetransmitInWindow
  windowUpdateInLastAck
  probeWindowHonoured
  ackAtSndNxt
  abortInClosed
  openInTimeWait
  resetAtSndNxt
  mssForgottenByListener
  ackOfUnsentSyn
  badAckInSynSent
  synChallenged
  synInSynReceived
  halfOpenDiscovery
  for set in featureSets do checkSet set

end Smollet.Tests.Invariants
