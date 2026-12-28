import Tests.Refinement

/-!
# Random traces against RFC 9293's spec

`Tests/Refinement.lean` follows the recorded vectors and hand-written traces
through the spec. This makes up traces: from `Socket.new`, each step is a
segment near the edges of the socket's sequence space, a dispatch or a user
call, and is followed in the spec (`Spec.kept`) under the same relation
(`Socket.Refines`). M4's proofs are of every step, so a departure this finds
is one that would stop a proof (ADR 0017).

The traces are the same on every run: each has a seed of its own. A failure
prints the trace. `SMOLLET_RANDOM=20 lake test` runs twenty times as many,
which is worth doing before a proof is begun.

**Known departures.** `departures` lists the ones not settled yet. Each says
how to repair a step that shows it, in the spec's TCB or in the labels, and
explains a rejected step only if the spec follows the step once repaired. So
a departure cannot hide another in the same step, and the trace goes on from
the repaired TCB. Each must still be found: when one is fixed, or becomes a
relaxation, its entry goes.

**What it does not reach.** Both addresses are IPv4. No segment carries a
timestamp or SACK, and congestion control is off. As the spec is about safety
alone, a segment owed and never sent is not seen.
-/

namespace Smollet.Tests.Random

open Lean (Json)
open Smollet.TCP
open Smollet.Tests.Vectors Smollet.Tests.Engine Smollet.Tests.Refinement

/-! ## Making up steps -/

abbrev Gen := StateM StdGen

def between (lo hi : Nat) : Gen Nat := fun g => randNat g lo hi

/-- One of `xs`; an entry listed twice is twice as likely. -/
def pick {α : Type} [Inhabited α] (xs : List α) : Gen α := do
  return xs[(← between 0 (xs.length - 1))]!

/-- What a family of traces varies. -/
structure Family where
  name : String
  rx : List Nat
  tx : List Nat := [8, 16]
  /-- Whether an octet's value depends on its sequence number alone, so that
  segments that overlap agree. -/
  agree : Bool := true
  traces : Nat
  deriving Inhabited

/-- A segment from the peer, its numbers near the edges the socket tests
them against, and now and then half the sequence space away. -/
def genSegment (f : Family) (s : TCP.Socket) (t : UInt64) : Gen Action := do
  let opening := s.state == .listen || s.state == .synSent
  let far : SeqNum := s.rcvNxt.add (2 ^ 31)
  let base ← if opening then pure ⟨1000⟩ else
    pick ((List.replicate 24 s.rcvNxt) ++ (List.replicate 6 s.advertisedEdge) ++
      (List.replicate 6 (s.rcvNxt.add 3)) ++ [far])
  let d ← pick [0, 0, 0, 0, 1, 2, 5]
  let seq := if (← between 0 2) == 0 then base.sub d else base.add d
  let ackBase ← pick [s.sndMax, s.sndMax, s.localSeqNo, s.localSeqNo, s.remoteLastSeq]
  let a ← pick [0, 0, 0, 0, 0, 1, 2]
  let ack := if (← between 0 3) == 0 then ackBase.sub a else ackBase.add a
  let noAck := (← between 0 24) == 0
  let control ← if opening then pick [Wire.Control.syn, .syn, .syn, .syn, .none, .rst, .fin]
    else pick ((List.replicate 20 Wire.Control.none) ++ (List.replicate 8 .psh) ++
      (List.replicate 12 .fin) ++ [.syn, .rst])
  let size ← pick [0, 0, 0, 1, 2, 4, 8, 9, 17]
  let first ← if f.agree then pure seq.val.toNat else between 0 25
  let scale ← pick [none, some 0, some 2]
  let mss ← pick [none, some 536, some 1400]
  let window ← pick [0, 0, 1, 2, 5, 1000, 1000]
  let isSyn := control == .syn
  return .input t peer here
    { srcPort := 49500, dstPort := 80, control, seqNumber := seq
      ackNumber := if s.state == .listen || noAck then none else some ack
      windowLen := window.toUInt16
      windowScale := if isSyn then scale else none
      maxSegSize := if isSyn then mss else none
      sackPermitted := false, sackRanges := [], timestamp := none
      payload := ⟨((List.range size).map fun i => (97 + (first + i) % 26).toUInt8).toArray⟩ } none

/-- A step to take: an action, or `prepare` with nothing sent, as when the
interface has no room (`LStep.prepare`). -/
inductive Move where
  | act (a : Action)
  | prepare (time : UInt64)

/-- The next step from `s`, some time after `now`. -/
def genMove (f : Family) (s : TCP.Socket) (now : UInt64) : Gen (Move × UInt64) := do
  let wait ← pick [0, 0, 0, 1, 10, 50, 300, 1000, 3000, 20000]
  let wait := if s.state == .timeWait && (← between 0 5) == 0 then 240000 else wait
  let t := now + ms wait
  let user (name : String) (args : List (String × Json) := []) : Move :=
    .act (.call t name (Json.mkObj args) Json.null)
  let anyPort80 := Json.mkObj [("addr", Json.null), ("port", (80 : Nat))]
  let readSize ← pick [1, 3, 8, 64]
  let text ← pick ["a", "ab", "abcd", "abcdefgh"]
  let n ← between 0 99
  let move ←
    if s.state == .closed && s.tuple.isNone then
      if n < 50 then pure (user "listen" [("local", anyPort80)])
      else if n < 90 then
        pure (user "connect" [("remote", "192.168.1.2:49500"), ("local", anyPort80)])
      else pure (user "recv_slice" [("len", Lean.toJson readSize)])
    else if n < 45 then .act <$> genSegment f s t
    else if n < 66 then pure (.act (.dispatch t .nothing false))
    else if n < 73 then pure (.prepare t)
    else if n < 84 then pure (user "send_slice" [("data", encodeHex text.toUTF8)])
    else if n < 91 then pure (user "recv_slice" [("len", Lean.toJson readSize)])
    else if n < 95 then pure (user "close")
    else if n < 96 then pure (user "abort")
    else if n < 97 then pure (user "set_keep_alive" [("interval", (1000000 : Nat))])
    else if n < 98 then pure (user "set_timeout" [("timeout", (5000000 : Nat))])
    else if n < 99 then pure (user "set_nagle_enabled" [("enabled", false)])
    else pure (user "set_ack_delay" [("delay", Json.null)])
  return (move, t)

/-- Take a step, with its labels (`stepOf`). -/
def take (e : Engine) : Move → Except String (Engine × Option (List Spec.Label))
  | .act a => stepOf e a
  | .prepare time =>
    let e := { e with now := ⟨time⟩ }
    .ok ({ e with socket := (e.socket.prepare e.context).1 }, some (e.socket.timerLabels e.context))

/-! ## Known departures -/

/-- A step to follow in the spec. -/
structure Case where
  before : TCP.Socket
  after : TCP.Socket
  tcb : Spec.Tcb
  labels : List Spec.Label
  /-- What a repair changes in the TCB the spec reaches. -/
  finish : Spec.Tcb → Spec.Tcb := id

/-- The segment that arrives in a step. -/
def Case.arrival (c : Case) : Option Spec.Seg :=
  c.labels.findSome? fun l => match l.event with
    | .arrive p _ => some p.seg
    | _ => none

/-- The step without its arrival: what it shows if the engine drops the
segment. -/
def Case.dropped (c : Case) : Case :=
  { c with labels := c.labels.filter fun l => match l.event with
      | .arrive .. => false
      | _ => true }

/-- The socket as the relation reads it. A FIN taken just past the window's
edge leaves RCV.NXT one past the edge until the next ACK goes, where the
window is measured as nearly 2³². It is 0 (`finPastEdge`). -/
def settled (s : TCP.Socket) : TCP.Socket :=
  if s.rxFinReceived && s.advertisedEdge.add 1 == s.rcvNxt then { s with advertisedEdge := s.rcvNxt }
  else s

/-- The TCB the spec reaches, related to the socket after the step. -/
def Case.follow (c : Case) : Option Spec.Tcb :=
  (Spec.followAll Spec.kept (fun t => decide ((settled c.after).Refines (c.finish t))) c.tcb
    c.labels).map c.finish

structure Departure where
  name : String
  /-- What becomes of it. -/
  triage : String
  /-- The step without the departure, if it may show it. -/
  repair : Case → Option Case

/-- An ACK with no text goes where sending would resume, not at SND.NXT. -/
def ackBelowSndNxt : Departure where
  name := "an ACK below SND.NXT"
  triage := "engine bug, #98; after a zero-window probe, to be kept as a relaxation"
  repair c :=
    let low (p : Spec.Packet) := p.seg.text.isEmpty && !p.seg.syn && !p.seg.fin && !p.seg.rst &&
      p.seg.seq == c.after.remoteLastSeq && p.seg.seq != c.after.sndMax
    let isLow (l : Spec.Label) := match l.event with
      | .transmit p => low p
      | _ => false
    if c.labels.any isLow then
      some { c with labels := c.labels.map fun l => match l.event with
        | .transmit p =>
          if low p then { l with event := .transmit { p with seg.seq := c.after.sndMax } } else l
        | _ => l }
    else none

/-- The segment that completes SYN-RECEIVED starts before the peer's SYN, and
its window is not taken. -/
def synReceivedWindow : Departure where
  name := "SYN-RECEIVED completed without its window"
  triage := "engine bug, to be filed"
  repair c := do
    let seg ← c.arrival
    guard (c.before.state == .synReceived && SeqNum.slt seg.seq c.before.sndWl1 &&
      c.after.sndWl1 == c.before.sndWl1)
    return { c with finish := fun t => { c.finish t with
      sndWnd := some c.before.remoteWinLen, sndWl1 := c.before.sndWl1, sndWl2 := c.before.sndWl2
      maxSndWnd := c.before.maxSndWnd } }

/-- Text that overlaps octets held out of order replaces them, where the spec
keeps the ones held. -/
def overlapReplaces : Departure where
  name := "overlapping text replaces the octets held"
  triage := "the spec's reading is to be widened"
  repair c := do
    let seg ← c.arrival
    let held := c.tcb.held.zipIdx.map fun (x, i) =>
      let at_ := SeqNum.dist seg.seq (c.tcb.rcvNxt.add i)
      if x.isSome && at_ < seg.text.length then seg.text[at_]? else x
    guard (!seg.syn && held != c.tcb.held)
    return { c with tcb := { c.tcb with held } }

/-- A SYN,ACK sent again after an ACK with a scaled window offers less than
the ACK did: its window field is not scaled, and holds at most 65,535. -/
def synAckShrinks : Departure where
  name := "a SYN,ACK sent again offers a smaller window"
  triage := "the spec is to allow it: the field holds no more"
  repair c := do
    guard (c.tcb.rcvWnd > 65535 && c.labels.any fun l => match l.event with
      | .transmit p => p.seg.syn && p.seg.ack.isSome && p.seg.wnd == 65535
      | _ => false)
    return { c with tcb := { c.tcb with rcvWnd := 65535 }
                    finish := fun t => { c.finish t with rcvWnd := c.tcb.rcvWnd } }

/-- A FIN just past the window's edge, with none of its text cut, is taken. -/
def finPastEdge : Departure where
  name := "a FIN just past the window is taken"
  triage := "to be kept as a relaxation (#94, slice 5)"
  repair c := do
    let seg ← c.arrival
    guard (seg.fin && !c.before.rxFinReceived && c.after.rxFinReceived &&
      seg.seq.add seg.text.length == c.tcb.rcvNxt.add c.tcb.rcvWnd)
    return { c with tcb := { c.tcb with rcvWnd := c.tcb.rcvWnd + 1 } }

/-- While RCV.NXT is one past the edge, after such a FIN and before the next
ACK goes, the engine takes the window for one with room
(`segmentInWindow`). The peer's next segment in order then lies before it and
is dropped, and one half the sequence space on lies inside it and is taken.
The window is 0: the first is to be taken, and the second dropped. -/
def misreadPastEdge : Departure where
  name := "the window after a FIN past it is misread"
  triage := "engine bug, to be filed"
  repair c := do
    let seg ← c.arrival
    let next := c.before.rcvNxt
    guard (c.before.rxFinReceived && c.before.advertisedEdge.add 1 == next)
    if seg.seq == next then return c.dropped
    guard (SeqNum.dist next seg.seq > 2 ^ 30 && SeqNum.dist seg.seq next > 2 ^ 30)
    -- Taken as if in order: the text and the FIN are ignored, as after any FIN.
    let labels := c.labels.map fun l => match l.event with
      | .arrive p iss => { l with event := .arrive { p with seg.text := [], seg.fin := false } iss }
      | .transmit p =>
        if p.seg.ack == some next then { l with event := .transmit { p with seg.ack := some seg.seq } }
        else l
      | _ => l
    return { c with labels, tcb := { c.tcb with rcvNxt := seg.seq }
                    finish := fun t => { c.finish t with rcvNxt := c.tcb.rcvNxt } }

/-- After the peer's FIN, a segment with another at RCV.NXT or past it is
dropped whole, unless it starts past RCV.NXT. -/
def secondFin : Departure where
  name := "a segment with a second FIN is dropped"
  triage := "engine bug, to be filed; the spec is to ignore the FIN"
  repair c := do
    let seg ← c.arrival
    let next := c.before.rcvNxt
    guard (seg.fin && c.before.rxFinReceived && SeqNum.sle seg.seq next &&
      SeqNum.sle next (seg.seq.add seg.text.length))
    return c.dropped

/-- A SYN in SYN-RECEIVED is dropped, where the RFC returns to LISTEN. -/
def synInSynReceived : Departure where
  name := "a SYN in SYN-RECEIVED is dropped"
  triage := "engine bug, to be filed"
  repair c := do
    let seg ← c.arrival
    guard (seg.syn && c.before.state == .synReceived && c.after.state == .synReceived)
    return c.dropped

/-- In TIME-WAIT, a segment with a FIN may leave the timer as it was. -/
def timeWaitKept : Departure where
  name := "a FIN in TIME-WAIT does not restart the timer"
  triage := "the spec's reading is to be widened (#94, slice 5)"
  repair c := do
    let seg ← c.arrival
    guard (seg.fin && c.before.state == .timeWait && c.after.state == .timeWait)
    return { c with finish := fun t => { c.finish t with timeWaitFrom := c.tcb.timeWaitFrom } }

def departures : List Departure :=
  [ackBelowSndNxt, synReceivedWindow, overlapReplaces, synAckShrinks, finPastEdge,
    misreadPastEdge, secondFin, synInSynReceived, timeWaitKept]

/-- Up to `n` of `xs` at once, fewest first. -/
def choices {α : Type} (xs : List α) (n : Nat) : List (List α) :=
  let rec go : List α → Nat → List (List α)
    | _, 0 => [[]]
    | [], _ + 1 => []
    | x :: xs, n + 1 => (go xs n).map (x :: ·) ++ go xs (n + 1)
  (List.range (n + 1)).flatMap (go xs)

/-- The fewest departures whose repairs let the spec follow the step, and
the TCB it reaches: none are needed if it follows the step as it is. -/
def explain (c : Case) : Option (List Departure × Spec.Tcb) :=
  (choices departures 3).findSome? fun ds => do
    let c ← ds.foldlM (fun c d => d.repair c) c
    return (ds, ← c.follow)

/-! ## Running traces -/

structure Tally where
  steps : Nat := 0
  /-- Steps from each state. -/
  states : List (String × Nat) := []
  /-- Steps each departure helped explain. -/
  found : List (String × Nat) := []
  /-- Steps nothing explains, the first with each cause, with its trace. -/
  unexplained : List (String × String) := []
  errors : List String := []

def count (xs : List (String × Nat)) (k : String) : List (String × Nat) :=
  bump xs k fun n => n.getD 0 + 1

def Tally.of (xs : List (String × Nat)) (k : String) : Nat := (xs.lookup k).getD 0

/-- A segment as a failure prints it: its fields that `describe` leaves out. -/
def renderFields (seg : Wire.TcpRepr) : String :=
  let some' {α : Type} [ToString α] (name : String) (x : Option α) : String :=
    (x.map fun x => s!" {name}={x}").getD ""
  s!"seq={seg.seqNumber.val}{some' "ack" (seg.ackNumber.map (·.val))} wnd={seg.windowLen}\
    {some' "wscale" seg.windowScale}{some' "mss" seg.maxSegSize} \
    text={(String.fromUTF8? seg.payload).getD "?"}"

/-- A step as a failure prints it. -/
def render (m : Move) (now : UInt64) (ls : List Spec.Label) : String :=
  let what := match m with
    | .act (.input _ _ _ seg _) => s!"arrives {renderFields seg}"
    | .act (.call _ name args _) => s!"{name} {args.compress}"
    | .act (.dispatch ..) => "dispatch"
    | .act .set => "set"
    | .prepare _ => "prepare"
  s!"{now / 1000} ms: {what} [{", ".intercalate (ls.map (describe ·.event))}]"

/-- Follow trace `i` of a family, forty steps or until one nothing explains.
`fault` changes the socket the spec's TCB is compared with, for the suite to
check that it is caught. -/
def runTrace (f : Family) (i : Nat) (t : Tally) (fault : TCP.Socket → TCP.Socket := id) : Tally :=
    Id.run do
  let ((rx, tx), g) := (do return (← pick f.rx, ← pick f.tx) : Gen (Nat × Nat)).run (mkStdGen i)
  let mut g := g
  let mut t := t
  let mut e := engine rx tx
  let mut tcb := Spec.seed e.socket
  let mut now : UInt64 := 0
  let mut log : Array String := #[s!"{f.name}, trace {i}: buffers of {rx} and {tx} bytes"]
  for _ in [0:40] do
    let ((m, now'), g') := (genMove f e.socket now).run g
    g := g'
    now := now'
    match take e m with
    | .error err => return { t with errors := s!"{f.name}, trace {i}: {err}" :: t.errors }
    | .ok (e', none) => e := e'
    | .ok (e', some labels) =>
      let c : Case := { before := e.socket, after := fault e'.socket, tcb, labels }
      t := { t with steps := t.steps + 1, states := count t.states (stateName e.socket.state.toSpec) }
      log := log.push (render m now labels)
      e := e'
      match explain c with
      | some (ds, tcb') =>
        t := { t with found := ds.foldl (count · ·.name) t.found }
        tcb := tcb'
      | none =>
        let why := whyRejected Spec.kept (settled c.after) tcb labels
        if (t.unexplained.lookup why).isNone then
          t := { t with unexplained := t.unexplained ++ [(why, "\n    ".intercalate log.toList)] }
        return t
  return t

def families : List Family := [
  { name := "small buffers", rx := [8, 16, 16, 64], traces := 6000 },
  { name := "text that disagrees where it overlaps", rx := [8, 16, 16, 64], agree := false,
    traces := 3000 },
  { name := "a scaled window", rx := [70000, 131072], traces := 600 }]

/-- Faults for the check to catch, which no departure may explain. -/
def faults : List (String × (TCP.Socket → TCP.Socket)) := [
  ("SND.NXT one too high", fun s => { s with sndMax := s.sndMax.add 1 }),
  ("SND.WND one too large", fun s => { s with remoteWinLen := s.remoteWinLen + 1 }),
  ("the receive window's edge one too far",
    fun s => { s with advertisedEdge := s.advertisedEdge.add 1 }),
  ("SND.UNA one too high", fun s => { s with localSeqNo := s.localSeqNo.add 1 }),
  ("a close forgotten", fun s => if s.state == .finWait1 then { s with state := .established } else s)]

def suite : TestM Unit := do
  let factor := ((← IO.getEnv "SMOLLET_RANDOM").bind String.toNat?).getD 1
  let mut found : List (String × Nat) := []
  for f in families do
    let mut t : Tally := {}
    for i in [0:f.traces * factor] do t := runTrace f i t
    for err in t.errors.take 5 do check f.name false err
    for (why, trace) in t.unexplained do check s!"{f.name}: {why}" false trace
    check s!"{f.name}: every step is followed or explained" (t.errors.isEmpty && t.unexplained.isEmpty)
      s!"{t.unexplained.length} causes unexplained in {t.steps} steps"
    -- Every state is reached, or the traces say little about it.
    for s in ["LISTEN", "SYN-SENT", "SYN-RECEIVED", "ESTABLISHED", "FIN-WAIT-1", "FIN-WAIT-2",
        "CLOSE-WAIT", "CLOSING", "LAST-ACK", "TIME-WAIT"] do
      check s!"{f.name}: steps from {s}" (Tally.of t.states s ≥ 20) s!"{Tally.of t.states s}"
    for (k, n) in t.found do found := bump found k fun m => m.getD 0 + n
  for d in departures do
    check s!"still found: {d.name} ({d.triage})" (Tally.of found d.name > 0)
  for (name, fault) in faults do
    let mut t : Tally := {}
    for i in [0:20] do t := runTrace families.head! i t fault
    check s!"caught: {name}" (!t.unexplained.isEmpty)

end Smollet.Tests.Random
