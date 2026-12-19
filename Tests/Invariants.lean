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
states, and why.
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

def here : Std.Net.IPv4Addr := ⟨#v[192, 168, 1, 1]⟩
def peer : Std.Net.IPv4Addr := ⟨#v[192, 168, 1, 2]⟩

/-- An established connection with four bytes queued to send, none sent. -/
def established : TCP.Socket :=
  let s := Socket.new 64 64
  { s with
    state := .established
    tuple := some { localEp := { addr := here, port := 80 }, remoteEp := { addr := peer, port := 49500 } }
    localSeqNo := ⟨10001⟩, remoteLastSeq := ⟨10001⟩, remoteSeqNo := ⟨5000⟩
    remoteLastAck := some ⟨5000⟩, remoteLastWin := 64, remoteWinLen := 2
    txBuffer := (s.txBuffer.enqueueSlice "abcd".toUTF8).1 }

/-- Each invariant names a socket built to break it, and only it. -/
def eachInvariantBites : TestM Unit := do
  checkEq "the base socket satisfies the invariants" established.broken []
  let s := established
  let cases : List (String × TCP.Socket) := [
    ("buffers well formed", { s with txBuffer := { s.txBuffer with length := 65 } }),
    ("assembler well formed", { s with assembler := { s.assembler with contigs := [⟨0, 5⟩] } }),
    ("assembler fits the window", { s with assembler := { s.assembler with contigs := [⟨60, 10⟩] } }),
    ("send sequence", { s with remoteLastSeq := s.localSeqNo.add 5 }),
    ("receive sequence", { s with remoteLastAck := some (s.rcvNxt.add 1) }),
    ("window scales in range", { s with remoteWinShift := 15 }),
    ("remote MSS in range", { s with remoteMss := minRemoteMss - 1 }),
    ("tuple matches state", { s with tuple := none }),
    ("FIN matches state", { s with state := .closeWait })]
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
  check "sendsQueuedData lets a fast retransmission past the window"
    (s.sendsQueuedData { send "abc" with isFastRetransmit := true })

/-- smoltcp scales the window of its SYN|ACK, which went unscaled, to find
the edge of the receive window (`advertisedFitsBuffer`). With a 128 KiB
buffer (scale 2), data 200,000 bytes ahead is accepted, recorded by the
assembler and not written; once the peer fills the gap, it is delivered
with the stale bytes the buffer held. smoltcp 0.14.0 fails `len_written ==
payload_len` here in debug builds, and in release builds delivers the same
stale bytes (smoltcp-rs/smoltcp#1227). -/
def synWindowOverreach : TestM Unit := do
  let cx : TCP.Context := { now := ⟨0⟩, addresses := [{ address := here, prefixLen := 24 }],
                            isn := ⟨10000⟩ }
  let seg (control : Wire.Control) (seq : Nat) (ack : Option Nat) (payload : ByteArray) : Wire.TcpRepr :=
    { srcPort := 49500, dstPort := 80, control, seqNumber := ⟨seq.toUInt32⟩,
      ackNumber := ack.map (⟨·.toUInt32⟩), windowLen := 1000,
      windowScale := if control == .syn then some 0 else none, maxSegSize := none,
      sackPermitted := false, sackRanges := [], timestamp := none, payload }
  let .ok s := (Socket.new 131072 64).listen { port := 80 }
    | check "overreach: listen" false
  let (s, _) := s.process cx peer here (seg .syn 1000 none .empty)
  let (s, _) := s.dispatch cx
  check "overreach: the SYN|ACK's window is recorded unscaled and then scaled"
    (s.remoteLastWin == 65535 && s.remoteWinShift == 2 && !s.advertisedFitsBuffer)
  let (s, _) := s.process cx peer here (seg .none 1001 (some 10001) .empty)
  let (s, _) := s.process cx peer here (seg .none (1001 + 200000) (some 10001) ⟨#[88, 88, 88, 88]⟩)
  checkEq "overreach: the assembler holds bytes never written" (s.assembler.ranges, s.broken)
    ([(200000, 200004)], ["assembler fits the window"])
  -- The peer fills the gap with `A`s, and the application reads as it goes.
  let chunk := ByteArray.mk (Array.replicate 1000 65)
  let mut s := s
  let mut got : ByteArray := .empty
  for i in [0:200] do
    let (s', _) := s.process cx peer here (seg .none (1001 + i * 1000) (some 10001) chunk)
    let (s', _) := s'.dispatch cx
    match s'.recvSlice 200000 with
    | .ok (s', data) => s := s'; got := got ++ data
    | .error _ => check "overreach: the gap's data is received" false
  checkEq "overreach: the four bytes sent as `X` are delivered stale"
    (got.size, (got.extract 200000 200004).toList) (200004, [65, 65, 65, 65])

/-- smoltcp's window scale for a receive buffer of exactly 2³⁰ bytes, the
largest `Socket::new` accepts, is 15, past RFC 7323's 14, so
`windowScalesInRange` is proved only for smaller buffers. The scale is
computed here rather than from a socket, which would allocate 1 GiB.
Issue #27. -/
def windowScaleAt2To30 : TestM Unit := do
  checkEq "window scale: 2³⁰ - 1 bytes need scale 14" (Socket.winShiftFor ((1 <<< 30) - 1)) 14
  checkEq "window scale: 2³⁰ bytes get scale 15" (Socket.winShiftFor (1 <<< 30)) 15
  let s := { Socket.new 64 64 with remoteWinShift := Socket.winShiftFor (1 <<< 30) }
  checkEq "window scale: scale 15 breaks the invariant" s.broken ["window scales in range"]

def suite : TestM Unit := do
  check "a new socket satisfies the invariants" (Socket.new 64 64).broken.isEmpty
    s!"breaks {(Socket.new 64 64).broken}"
  eachInvariantBites
  synWindowOverreach
  windowScaleAt2To30
  let mut t : Tally := {}
  for entry in (← loadIndex).filter (·.vector) do
    let v ← loadVector entry.test
    for s in v.sockets do
      t := checkSocket v.context s!"{entry.test}#{s.index}" s t
  for f in t.failed.toList.take 40 do check "invariants" false f
  if t.failed.size > 40 then check "invariants" false s!"... and {t.failed.size - 40} more"
  let fromFixtures := (t.fixtureSteps.map (·.2)).sum
  let why := ", ".intercalate (t.fixtureSteps.map fun (k, n) => s!"{n} breaking {k}")
  check s!"invariants preserved by {t.checked + fromFixtures} steps ({fromFixtures} from \
    states a test made, checked on the invariants they keep: {why}), and {t.sends} \
    segments sent are queued data" t.failed.isEmpty

end Smollet.Tests.Invariants
