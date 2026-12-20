import Tests.Harness
import Tests.Vectors

/-!
# Replaying test vectors

A *subject* is a TCP implementation the vectors can drive: it starts from a
recorded state, takes each recorded step and answers what it sent, returned
or became. `replay` feeds a socket's steps to a subject and stops at the
first difference from the recording.

`recorded` answers from a vector itself. It exists to test the runner:
replaying a vector against itself must pass, and replaying a perturbed copy
must fail at the perturbed step. The engine is the other subject, in
`Tests/Engine.lean`.
-/

namespace Smollet.Tests.Replay

open Lean (Json)
open Smollet.Wire
open Smollet.Tests.Vectors
open Std.Net (IPAddr)

/-- Something the vectors can drive, with state `σ`. -/
structure Subject (σ : Type) where
  name : String
  /-- The state fields compared after every step. -/
  compared : List String
  /-- Start from a recorded initial state. -/
  init : Context → State → Except String σ
  /-- Change the given fields to the given values, as a test does by writing
  to them directly. -/
  set : σ → State → Except String σ
  input : σ → (time : UInt64) → (src dst : IPAddr) → TcpRepr → σ × Option TcpRepr
  dispatch : σ → (time : UInt64) → σ × Dispatch
  call : σ → (time : UInt64) → (name : String) → (args : Json) → σ × Json
  /-- The subject's state, under smoltcp's field names. -/
  snapshot : σ → State

/-- The first difference between a replay and its recording. -/
structure Mismatch where
  /-- The step, or `none` for the initial state. -/
  step : Option Nat
  what : String
  expected : String
  actual : String

def Mismatch.render (m : Mismatch) : String :=
  let place := match m.step with
    | some i => s!"step {i}"
    | none => "initial state"
  s!"{place}: {m.what}: expected {m.expected}, got {m.actual}"

def renderOption (o : Option TcpRepr) : String := o.elim "nothing" renderSegment

def getField (s : State) (k : String) : Json := (s.getObjVal? k).toOption.getD Json.null

/-- Compare the subject's state with the recorded one, field by field. -/
def compareState (step : Option Nat) (fields : List String) (expected actual : State) :
    Except Mismatch Unit := do
  for f in fields do
    let e := getField expected f
    let a := getField actual f
    unless e == a do
      throw { step, what := s!"state field {f}", expected := e.compress, actual := a.compress }

/-- Replay one socket of a vector against a subject. -/
def replay {σ : Type} (subject : Subject σ) (context : Context) (socket : Socket) :
    Except Mismatch Unit := do
  let mismatch (step : Option Nat) (what : String) (e : String) : Mismatch :=
    { step, what, expected := "success", actual := e }
  let mut st ← (subject.init context socket.initial).mapError (mismatch none "init")
  compareState none subject.compared socket.initial (subject.snapshot st)
  let mut expected := socket.initial
  for h : i in [0:socket.steps.size] do
    let step := socket.steps[i]
    expected := expected.mergeObj step.state
    match step.action with
    | .set =>
      st ← (subject.set st step.state).mapError (mismatch (some i) "set")
    | .input time src dst segment reply =>
      let (st', actual) := subject.input st time src dst segment
      st := st'
      unless actual = reply do
        throw { step := some i, what := "reply", expected := renderOption reply,
                actual := renderOption actual }
    | .dispatch time result _ =>
      -- Compared whole, PSH included, even where the Rust test ignored PSH:
      -- the vector holds the flag smoltcp actually sent.
      let (st', actual) := subject.dispatch st time
      st := st'
      unless actual = result do
        throw { step := some i, what := "dispatch", expected := result.render,
                actual := actual.render }
    | .call time name args result =>
      let (st', actual) := subject.call st time name args
      st := st'
      unless actual == result do
        throw { step := some i, what := s!"call {name}", expected := result.compress,
                actual := actual.compress }
    compareState (some i) subject.compared expected (subject.snapshot st)

/-! ## The recorded subject -/

/-- Where `recorded` is in its vector. -/
structure Cursor where
  next : Nat
  state : State

/-- The fields of a state object. -/
def fieldNames (s : State) : List String :=
  match s.getObj? with
  | .ok kvs => kvs.foldl (fun acc k _ => k :: acc) [] |>.reverse
  | .error _ => []

/-- A subject that answers each step as `socket` recorded it. It checks that
it is given exactly what the step recorded (time, addresses, segment, call
and arguments, fields set), so that a runner passing the wrong thing fails.
Given anything else, or out of step with its vector, it answers something
that differs from the recording, which the runner then reports. -/
def recorded (socket : Socket) : Subject Cursor :=
  let advance (c : Cursor) : Cursor × Option Step :=
    match socket.steps[c.next]? with
    | some s => ({ next := c.next + 1, state := c.state.mergeObj s.state }, some s)
    | none => ({ c with next := c.next + 1 }, none)
  { name := "recorded"
    compared := fieldNames socket.initial
    init := fun _ initial => pure { next := 0, state := initial }
    set := fun c given => match advance c with
      | (c, some { action := .set, state }) =>
        if state == given then pure c else throw "set different fields"
      | _ => throw "out of step"
    input := fun c time src dst seg => match advance c with
      | (c, some { action := .input t s d g reply, .. }) =>
        if t = time ∧ s = src ∧ d = dst ∧ g = seg then (c, reply)
        else (c, match reply with | some _ => none | none => some seg)
      | (c, _) => (c, some seg)
    dispatch := fun c time => match advance c with
      | (c, some { action := .dispatch t result _, .. }) =>
        if t = time then (c, result)
        else (c, if result = .error then .nothing else .error)
      | (c, _) => (c, .error)
    call := fun c time name args => match advance c with
      | (c, some { action := .call t n a result, .. }) =>
        if t = time ∧ n = name ∧ a == args then (c, result) else (c, Json.str "wrong call")
      | (c, _) => (c, Json.str "out of step")
    snapshot := fun c => c.state }

/-! ## Perturbations -/

/-- A way to change one step of a recording, if it applies to that step. -/
structure Perturbation where
  name : String
  apply : Step → Option Step

def bump (s : TcpRepr) : TcpRepr := { s with seqNumber := s.seqNumber.add 1 }

def perturbations : List Perturbation := [
  { name := "reply", apply := fun s => match s.action with
      | .input t src dst seg reply =>
        some { s with action := .input t src dst seg (some (reply.elim seg bump)) }
      | _ => none },
  { name := "dispatched segment", apply := fun s => match s.action with
      | .dispatch t (.segment seg h) p => some { s with action := .dispatch t (.segment (bump seg) h) p }
      | .dispatch t .nothing p => some { s with action := .dispatch t .error p }
      | _ => none },
  { name := "PSH flag", apply := fun s => match s.action with
      | .dispatch t (.segment seg h) p =>
        let flip : Control → Option Control
          | .none => some .psh
          | .psh => some .none
          | _ => none
        (flip seg.control).map fun c =>
          { s with action := .dispatch t (.segment { seg with control := c } h) p }
      | _ => none },
  { name := "input segment", apply := fun s => match s.action with
      | .input t src dst seg reply => some { s with action := .input t src dst (bump seg) reply }
      | _ => none },
  { name := "input source", apply := fun s => match s.action with
      | .input t src dst seg reply => some { s with action := .input t dst src seg reply }
      | _ => none },
  { name := "time", apply := fun s => match s.action with
      | .input t src dst seg reply => some { s with action := .input (t + 1) src dst seg reply }
      | .dispatch t r p => some { s with action := .dispatch (t + 1) r p }
      | .call t n a r => some { s with action := .call (t + 1) n a r }
      | .set => none },
  { name := "call result", apply := fun s => match s.action with
      | .call t n a _ => some { s with action := .call t n a (Json.str "perturbed") }
      | _ => none },
  { name := "call arguments", apply := fun s => match s.action with
      | .call t n a r => some { s with action := .call t n (a.setObjVal! "perturbed" true) r }
      | _ => none },
  { name := "state field", apply := fun s =>
      match fieldNames s.state with
      | f :: _ => some { s with state := s.state.setObjVal! f (Json.str "perturbed") }
      | [] => none }]

/-- Perturb the first step `p` applies to, returning its index. -/
def perturb (p : Perturbation) (socket : Socket) : Option (Nat × Socket) := do
  let i ← (List.range socket.steps.size).find? fun i =>
    (socket.steps[i]?.bind p.apply).isSome
  let s ← socket.steps[i]?.bind p.apply
  pure (i, { socket with steps := socket.steps.set! i s })

/-! ## Consistency -/

/-- Checks a vector makes sense on its own: steps change only fields the
state has, and every segment survives the wire format (the encoder and
decoder of the vectors, and smollet's `emit` and `parse` between the feature
set's addresses, so with its family's pseudo-header).

Time is not checked: it can go backwards, because smoltcp's `send!` and
`recv!` mean time 0 when the test gives none. -/
def validate (set : FeatureSet) (socket : Socket) : Except String Unit := do
  let fields := fieldNames socket.initial
  for h : i in [0:socket.steps.size] do
    let step := socket.steps[i]
    let ctx (e : String) := s!"step {i}: {e}"
    for f in fieldNames step.state do
      unless fields.contains f do throw (ctx s!"unknown state field {f}")
    let segments : List TcpRepr := match step.action with
      | .input _ _ _ seg reply => seg :: reply.toList
      | .dispatch _ (.segment seg _) _ => [seg]
      | _ => []
    for seg in segments do
      match decodeSegment (encodeSegment seg) with
      | .ok back =>
        unless back = seg do throw (ctx s!"segment does not survive JSON: {renderSegment seg}")
      | .error e => throw (ctx s!"segment does not survive JSON ({e}): {renderSegment seg}")
      let (src, dst) := (set.remote, set.localAddr)
      match TcpRepr.parse src dst (seg.emit src dst) with
      | .ok back =>
        unless back = seg do
          throw (ctx s!"segment does not survive the wire: {renderSegment seg} came back as {renderSegment back}")
      | .error e =>
        throw (ctx s!"segment does not parse after emitting ({repr e}): {renderSegment seg}")

/-! ## The suite -/

/-- The protocol features `oracle/generate.py` records with: one per set. -/
def protoFeatures : List String := featureSets.map (·.proto)

/-- Check one feature set's index and vectors. Every check names the set. -/
def checkSet (set : FeatureSet) : TestM Unit := do
  let index ← loadIndex set
  let tests := index.tests
  check s!"{set.name}: index lists smoltcp 0.14.0's 195 socket tests" (tests.size == 195)
    s!"{tests.size} tests"
  check s!"{set.name}: index was recorded with {set.proto} alone"
    (protoFeatures.filter index.features.contains == [set.proto]) s!"{index.features}"
  let files ← set.directory.readDir
  let onDisk := files.filterMap fun f =>
    if f.fileName != "index.json" && f.path.extension == some "json" then f.path.fileStem
    else none
  for e in tests do
    check s!"{set.name}: {e.test}: index matches the files" (e.vector == onDisk.contains e.test)
  for f in onDisk do
    check s!"{set.name}: {f}: listed in the index" (tests.any (·.test == f))
  for e in tests.filter (·.vector) do
    let v ← loadVector set e.test
    let test := s!"{set.name}: {e.test}"
    check s!"{test}: vector names its test" (v.test == e.test)
    check s!"{test}: panics as the index says" (v.panicked == e.panics)
    check s!"{test}: has a socket" (!v.sockets.isEmpty)
    for s in v.sockets do
      let name := s!"{test}#{s.index}"
      match validate set s with
      | .ok () => check s!"{name}: consistent" true
      | .error err => check s!"{name}: consistent" false err
      match replay (recorded s) v.context s with
      | .ok () => check s!"{name}: replays against itself" true
      | .error m => check s!"{name}: replays against itself" false m.render
      for p in perturbations do
        if let some (i, s') := perturb p s then
          match replay (recorded s) v.context s' with
          | .ok () => check s!"{name}: perturbed {p.name} is caught" false "replay passed"
          | .error m =>
            check s!"{name}: perturbed {p.name} is caught at its step" (m.step == some i)
              m.render

def suite : TestM Unit := do
  for set in featureSets do checkSet set

end Smollet.Tests.Replay
