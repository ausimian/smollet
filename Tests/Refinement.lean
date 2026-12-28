import Tests.Engine
import Smollet.TCP.Refinement

/-!
# The engine against RFC 9293's spec

ADR 0017 checks the refinement at run time before M4's later slices prove
it. This replays every socket of both vector sets through the engine, as
`Tests/Invariants.lean` does, smollet's own behaviour and departures from
smoltcp included, and follows each step in the spec:

- the spec starts from a TCB related to the vector's first socket
  (`Spec.seed`), and again after a `set` step, which writes fields directly;
- each step's labels (`Socket.LStep`) are followed in the spec with the
  relaxations smollet keeps (`Spec.kept`), searching every successor, to a
  TCB related to the socket after the step (`Spec.followAll`,
  `Socket.Refines`);
- a step that shows no label must leave the TCB related to the socket after
  it;
- a step from a socket a test broke on purpose, which no TCB is related to
  since `Refines` includes the invariants, is skipped and counted, as the
  invariant check counts it.

A step the spec rejects is reported, grouped by cause, and the spec starts
again from a TCB related to the socket after it, so that one departure is
reported once. Each rejection is either a bug of the engine, filed and fixed
on `main` (ADR 0013), a bug of the spec, fixed here, or a departure smollet
keeps, which needs a `Spec.Relaxation`. `expected` lists the ones still
open, and each must still be found.
-/

namespace Smollet.Tests.Refinement

open Lean (Json)
open Smollet.TCP
open Smollet.Tests.Vectors Smollet.Tests.Replay Smollet.Tests.Engine

/-! ## Describing labels -/

def flags (s : Spec.Seg) : String :=
  let cs := (if s.syn then ["SYN"] else []) ++ (if s.fin then ["FIN"] else []) ++
    (if s.rst then ["RST"] else []) ++ (if s.ack.isSome then ["ACK"] else [])
  let cs := if cs.isEmpty then "none" else ",".intercalate cs
  if s.text.isEmpty then cs else s!"{cs}+text"

def errName : Spec.Error → String
  | .connectionIllegal => "connection illegal"
  | .remoteSocketUnspecified => "remote socket unspecified"
  | .insufficientResources => "insufficient resources"
  | .connectionAlreadyExists => "connection already exists"
  | .connectionDoesNotExist => "connection does not exist"
  | .connectionClosing => "connection closing"

def result {α : Type} (r : Except Spec.Error α) (ok : α → String := fun _ => "ok") : String :=
  match r with
  | .ok a => ok a
  | .error e => s!"error {errName e}"

def stateName : Spec.State → String
  | .closed => "CLOSED"
  | .listen => "LISTEN"
  | .synSent => "SYN-SENT"
  | .synReceived => "SYN-RECEIVED"
  | .established => "ESTABLISHED"
  | .finWait1 => "FIN-WAIT-1"
  | .finWait2 => "FIN-WAIT-2"
  | .closeWait => "CLOSE-WAIT"
  | .closing => "CLOSING"
  | .lastAck => "LAST-ACK"
  | .timeWait => "TIME-WAIT"

def describe : Spec.Event → String
  | .openPassive _ r => s!"OPEN passive, {result r}"
  | .openActive _ _ _ r => s!"OPEN active, {result r}"
  | .send d r => s!"SEND {d.length} octets, {result r}"
  | .receive r => s!"RECEIVE, {result r fun d => if d.isEmpty then "ok, nothing" else "ok, octets"}"
  | .close r => s!"CLOSE, {result r}"
  | .abort r => s!"ABORT, {result r}"
  | .status r => s!"STATUS, {result r fun s => stateName s}"
  | .arrive p _ => s!"SEGMENT ARRIVES {flags p.seg}"
  | .transmit p => s!"send {flags p.seg}"
  | .timeout .user => "USER TIMEOUT"
  | .timeout .retransmission => "RETRANSMISSION TIMEOUT"
  | .timeout .timeWait => "TIME-WAIT TIMEOUT"

/-! ## Labelling the vectors' steps -/

/-- An engine step from `e`: the engine after it, and the labels it shows,
as `Socket.LStep` gives them; none if it is no labelled step, a query or a
segment the socket does not accept. -/
def stepOf (e : Engine) (action : Action) : Except String (Engine × Option (List Spec.Label)) := do
  let s := e.socket
  match action with
  | .set => throw "a set step is no engine step"
  | .input time src dst seg _ =>
    let e := { e with now := ⟨time⟩ }
    if !s.accepts src dst seg then return (e, none)
    unless seg.received do throw "a segment no IP packet carries"
    let (s', reply) := s.process e.context src dst seg
    return ({ e with socket := s' }, some (Socket.processLabels e.context src dst seg reply))
  | .dispatch time _ _ =>
    let e := { e with now := ⟨time⟩ }
    return ({ e with socket := (s.dispatch e.context).1 }, some (s.dispatchLabels e.context))
  | .call time name args _ =>
    let e := { e with now := ⟨time⟩ }
    let now := e.now
    let (e', _) ← Engine.call e name args
    let one (ev : Spec.Event) := some [Socket.label now ev]
    let ls : Option (List Spec.Label) ← match name with
      | "accepts" | "poll_at" | "peek_slice" => pure none
      | "send_slice" =>
        let data ← decodeHex (← strF args "data")
        pure <| match s.sendSlice data with
          | .ok (_, n) => one (.send (data.extract 0 n).toList (.ok ()))
          | .error er => one (.send data.toList (.error (s.sendError er)))
      | "recv" =>
        let len := (natF args "len").toOption.getD 0
        let f := fun (offered : ByteArray) => (len, offered.size)
        pure <| match s.recv f with
          | .ok _ => one (.receive (.ok (s.recvTaken f).toList))
          | .error er => one (.receive (.error (s.recvError er)))
      | "recv_slice" =>
        pure <| match s.recvSlice (← natF args "len") with
          | .ok (_, d) => one (.receive (.ok d.toList))
          | .error er => one (.receive (.error (s.recvError er)))
      | "listen" =>
        let ep ← withField args "local" decodeListenEndpoint
        pure <| match s.listen ep with
          | .ok _ => some [Socket.listenLabel now ep (.ok ())]
          | .error er => some [Socket.listenLabel now ep (.error (s.listenError er))]
      | "connect" =>
        let remote ← parseEndpoint (← strF args "remote")
        let localEp ← withField args "local" decodeListenEndpoint
        pure (some [Socket.connectLabel e.context remote localEp (s.connect e.context remote localEp)])
      | "close" => pure <| match s.closeErrorCheck with
          | .ok () => one (.close (.ok ()))
          | .error er => one (.close (.error (Socket.closeError er)))
      | "abort" => pure <| match s.abortErrorCheck with
          | .ok () => one (.abort (.ok ()))
          | .error er => one (.abort (.error (Socket.abortError er)))
      | "reset" => pure (one (.timeout .user))
      | "set_timeout" | "set_ack_delay" | "set_nagle_enabled" | "set_keep_alive"
      | "set_hop_limit" | "set_congestion_control" | "set_tsval_generator" => pure (some [])
      | _ => throw s!"unknown call {name}"
    return (e', ls)

/-! ## Following them in the spec -/

/-- Why the spec refuses `ls` from `t` toward `s'`: the first label no TCB
reachable so far takes, or, if all are taken, the parts of the relation the
TCB nearest to `s'` fails. -/
def whyRejected (rs : List Spec.Relaxation) (s' : TCP.Socket) (t : Spec.Tcb) (ls : List Spec.Label) : String := Id.run do
  let mut ts : List Spec.Tcb := [t]
  for l in ls do
    let next := ts.flatMap fun t => Spec.next rs t l
    if next.isEmpty then
      let states := ", ".intercalate ((ts.map (stateName ·.state)).eraseDups)
      -- An RST goes only as owed: say whether one was, and how it differs.
      let owed := match l.event with
        | .transmit p =>
          if !p.seg.rst then "" else
          match (ts.flatMap (fun (t : Spec.Tcb) => t.owed)).find? fun (q : Spec.Packet) => q.src == p.src && q.dst == p.dst with
          | none => ", none owed"
          | some q =>
            let diffs := (if q.seg.seq != p.seg.seq then ["SEQ"] else []) ++
              (if q.seg.ack != p.seg.ack then ["ACK"] else []) ++
              (if q.seg.wnd != p.seg.wnd then ["window"] else [])
            s!", one owed with another {"/".intercalate diffs}"
        | _ => ""
      return s!"refuses {describe l.event} in {states}{owed}"
    ts := next
  let nearest := ts.foldl (init := none) fun best t =>
    let u := s'.unrelated t
    match best with
    | some b => if u.length < b.length then some u else best
    | none => some u
  let events := ", then ".intercalate (ls.map (describe ·.event))
  let what := if events.isEmpty then "no event" else events
  s!"{what} in {stateName t.state}: not related by {", ".intercalate (nearest.getD [])}"

structure Tally where
  /-- Steps from a socket satisfying the invariants. -/
  checked : Nat := 0
  /-- Steps from a socket a test broke, by the first invariant broken. -/
  skipped : List (String × Nat) := []
  /-- Steps the spec rejects, by cause, with where. -/
  rejected : List (String × Array String) := []
  /-- Steps from a socket no TCB is related to, after a step the spec
  rejected left it so. -/
  unrelated : Nat := 0
  /-- Sockets `Spec.seed` gives no related TCB for, though the vector
  started from them or a test wrote them: a bug here. -/
  badSeeds : Array String := #[]
  failed : Array String := #[]

def bump {α : Type} (xs : List (String × α)) (k : String) (f : Option α → α) :
    List (String × α) :=
  match xs with
  | [] => [(k, f none)]
  | (k', v) :: rest => if k' == k then (k', f (some v)) :: rest else (k', v) :: bump rest k f

/-- Seed the spec from `s`, checking that the seed is related to it, unless
a test broke `s` on purpose. -/
def seedFrom (where_ : String) (s : TCP.Socket) (t : Tally) : Option Spec.Tcb × Tally :=
  let tcb := Spec.seed s
  if s.broken.isEmpty && !decide (s.Refines tcb) then
    (none, { t with badSeeds := t.badSeeds.push s!"{where_}: {s.unrelated tcb}" })
  else (some tcb, t)

/-- Seed the spec again from `s` after a step it rejected: none if no TCB is
related to `s`, as after a departure that leaves the engine where the spec
never is. -/
def reseed (s : TCP.Socket) : Option Spec.Tcb :=
  let tcb := Spec.seed s
  if decide (s.Refines tcb) then some tcb else none

/-- Follow one socket's steps. -/
def checkSocket (cx : Vectors.Context) (name : String) (vs : Vectors.Socket) (t : Tally) :
    Tally := Id.run do
  let subj := subject cx (fieldNames vs.initial)
  let mut t := t
  let mut e ← match subj.init cx vs.initial with
    | .ok e => e
    | .error err => return { t with failed := t.failed.push s!"{name}: init: {err}" }
  let (tcb0, t0) := seedFrom s!"{name} initial" e.socket t
  let mut tcb := tcb0
  t := t0
  for h : i in [0:vs.steps.size] do
    let step := vs.steps[i]
    let here := s!"{name} step {i} ({step.action.op})"
    if let .set := step.action then
      match subj.set e step.state with
      | .ok e' =>
        e := e'
        let (tcb', t') := seedFrom here e.socket t
        tcb := tcb'
        t := t'
      | .error err => return { t with failed := t.failed.push s!"{here}: {err}" }
      continue
    let before := e.socket
    let (e', ls) ← match stepOf e step.action with
      | .ok r => pure r
      | .error err => return { t with failed := t.failed.push s!"{here}: {err}" }
    e := e'
    let after := e.socket
    if let why :: _ := before.broken then
      t := { t with skipped := bump t.skipped why fun n => n.getD 0 + 1 }
      let (tcb', t') := seedFrom here after t
      tcb := tcb'
      t := t'
      continue
    t := { t with checked := t.checked + 1 }
    let ls := ls.getD []
    let some from_ := tcb
      | t := { t with unrelated := t.unrelated + 1 }
        tcb := reseed after
        continue
    match Spec.followAll Spec.kept (fun c => decide (after.Refines c)) from_ ls with
    | some tcb' => tcb := some tcb'
    | none =>
      let why := whyRejected Spec.kept after from_ ls
      t := { t with rejected := bump t.rejected why fun a => (a.getD #[]).push here }
      tcb := reseed after
  return t

/-! ## What the check still finds

The vector steps the spec rejects, by cause, the same in both sets. Each is
a departure of the engine's: an engine bug filed for `main` (ADR 0013), or
one to keep, which needs a `Spec.Relaxation`. An entry must still be found,
as `Tests/Departures.lean` asks of its entries, so the list goes when the
departure does. -/

structure Expected where
  cause : String
  steps : List String
  /-- What it is. -/
  triage : String

def expected : List Expected := []

/-- Check one feature set's vectors, reporting what the spec rejects. -/
def checkSet (set : FeatureSet) : TestM Unit := do
  let mut t : Tally := {}
  for entry in (← loadIndex set).tests.filter (·.vector) do
    let v ← loadVector set entry.test
    for s in v.sockets do
      t := checkSocket v.context s!"{entry.test}#{s.index}" s t
  let label := s!"{set.name}: refinement"
  for f in t.failed.toList.take 20 do check label false f
  for b in t.badSeeds.toList.take 20 do check s!"{label}: seed" false b
  let skipped := (t.skipped.map (·.2)).sum
  let why := ", ".intercalate (t.skipped.map fun (k, n) => s!"{n} breaking {k}")
  for (cause, at_) in t.rejected do
    let listed := expected.find? (·.cause == cause)
    check s!"{label}: rejected: {cause}" (listed.any (·.steps == at_.toList))
      s!"at {", ".intercalate at_.toList}{(listed.map (s!"; listed at {·.steps}")).getD ""}"
  for x in expected do
    check s!"{label}: still rejected: {x.cause}" (t.rejected.any (·.1 == x.cause))
  let rejected := (t.rejected.map (·.2.size)).sum
  checkEq s!"{label}: steps from a socket no TCB is related to, after a rejection"
    t.unrelated 0
  -- As PROOF_DEBT.md counts them, the same in both sets.
  checkEq s!"{label}: steps from sockets that keep the invariants" t.checked 835
  checkEq s!"{label}: steps skipped, from sockets a test broke" skipped 162
  checkEq s!"{label}: steps rejected" rejected 0
  check s!"{label}: {t.checked + skipped} steps: {t.checked - rejected - t.unrelated} \
    followed, {rejected} rejected, {t.unrelated} from a socket no TCB is related to after \
    a rejection, {skipped} skipped ({why})" (t.failed.isEmpty && t.badSeeds.isEmpty)

/-! ## Witnesses the vectors do not reach

Engine traces from `Socket.new`, through the same labels, search and
relation as the vectors, for the departures the vectors do not show. Each
names the first step the spec rejects, and why. -/

def here : Std.Net.IPAddr := .v4 ⟨#v[192, 168, 1, 1]⟩
def peer : Std.Net.IPAddr := .v4 ⟨#v[192, 168, 1, 2]⟩

/-- An engine with buffers of `rx` and `tx` bytes, at 192.168.1.1, whose
ISS is 10000. -/
def engine (rx tx : Nat := 64) : Engine :=
  { socket := TCP.Socket.new rx tx, now := ⟨0⟩, ipMtu := 1500,
    addresses := [{ address := here, prefixLen := 24 }], isn := ⟨10000⟩, tsval := 0 }

def ms (t : Nat) : UInt64 := (t * 1000).toUInt64

/-- A segment from the peer, port 49500 to 80, at `t` ms. -/
def seg (t : Nat) (control : Wire.Control) (seq : Nat) (ack : Option Nat) (text : String := "")
    (wnd : UInt16 := 1000) (wscale : Option UInt8 := none) (mss : Option UInt16 := none) :
    Action :=
  .input (ms t) peer here
    { srcPort := 49500, dstPort := 80, control, seqNumber := ⟨seq.toUInt32⟩,
      ackNumber := ack.map (⟨·.toUInt32⟩), windowLen := wnd, windowScale := wscale,
      maxSegSize := mss, sackPermitted := false, sackRanges := [], timestamp := none,
      payload := text.toUTF8 } none

def dispatch (t : Nat) : Action := .dispatch (ms t) .nothing false

def call (t : Nat) (name : String) (args : List (String × Json) := []) : Action :=
  .call (ms t) name (Json.mkObj args) Json.null

def listen : Action := call 0 "listen" [("local", Json.mkObj [("addr", Json.null), ("port", (80 : Nat))])]
def connect : Action :=
  call 0 "connect" [("remote", "192.168.1.2:49500"),
                    ("local", Json.mkObj [("addr", Json.null), ("port", (80 : Nat))])]
def sendText (t : Nat) (text : String) : Action := call t "send_slice" [("data", encodeHex text.toUTF8)]
def recvSlice (t : Nat) (n : Nat) : Action := call t "recv_slice" [("len", n)]

def setTimeout (ms : Nat) : Action := call 0 "set_timeout" [("timeout", (ms * 1000 : Nat))]

/-- A passive open to ESTABLISHED: the peer's SYN with ISS 1000 and our
SYN|ACK, and the peer's ACK. -/
def accepted (wscale : Option UInt8 := none) : List Action :=
  [listen, seg 0 .syn 1000 none (wscale := wscale), dispatch 0, seg 0 .none 1001 (some 10001)]

/-- An accepted connection closed at our end, and the peer's FIN: TIME-WAIT. -/
def timeWait : List Action :=
  accepted ++ [call 0 "close", dispatch 0, seg 0 .fin 1001 (some 10002)]

/-- Both ends close at once: CLOSING. -/
def closing : List Action :=
  accepted ++ [call 0 "close", dispatch 0, seg 0 .fin 1001 (some 10001)]

/-- The peer's FIN, then our close: LAST-ACK. -/
def lastAck : List Action :=
  accepted ++ [seg 0 .fin 1001 (some 10001), call 0 "close"]

/-- A passive OPEN on `port`, on any address. -/
def listenOn (port : Nat) : Action :=
  call 0 "listen" [("local", Json.mkObj [("addr", Json.null), ("port", port)])]

/-- The first step of `actions` from `e` that the spec rejects, and why. -/
def firstRejection (rs : List Spec.Relaxation) (e : Engine) (actions : List Action) :
    Except String (Option (Nat × String)) := do
  let mut e := e
  let mut tcb := Spec.seed e.socket
  for (a, i) in actions.zipIdx do
    let (e', ls) ← stepOf e a
    unless e.socket.broken.isEmpty do throw s!"step {i} starts from a broken socket"
    e := e'
    match Spec.followAll rs (fun c => decide (e.socket.Refines c)) tcb (ls.getD []) with
    | some t => tcb := t
    | none => return some (i, whyRejected rs e.socket tcb (ls.getD []))
  return none

/-- A trace, and the step the spec rejects in it, if any, with words its
cause must contain. A trace that witnesses a kept relaxation is followed
with `Spec.kept`, and `rejects` is what the spec rejects without it: the
relaxation is needed (ADR 0017). -/
structure Witness where
  name : String
  engine : Engine := engine
  actions : List Action
  rejects : Option (Nat × String)
  relaxes : Option Spec.Relaxation := none

def witnesses : List Witness := [
  { name := "a handshake, data each way and a close are followed"
    actions := accepted ++
      [seg 0 .psh 1001 (some 10001) "abc", recvSlice 0 3, sendText 0 "xyz", dispatch 0,
       seg 0 .none 1004 (some 10004), call 0 "close", dispatch 0, seg 0 .fin 1004 (some 10005),
       dispatch 0, dispatch 240000]
    rejects := none },
  { name := "ABORT in SYN-SENT sends an RST (ADR 0023)"
    actions := [connect, dispatch 0, call 0 "abort", dispatch 0]
    rejects := some (2, "ABORT, ok in SYN-SENT: not related by RST owed")
    relaxes := some .resetOnAbandon },
  { name := "CLOSE in SYN-SENT sends an RST (ADR 0023)"
    actions := [connect, dispatch 0, call 0 "close", dispatch 0]
    rejects := some (2, "CLOSE, ok in SYN-SENT: not related by RST owed")
    relaxes := some .resetOnAbandon },
  { name := "a user timeout sends an RST (ADR 0023)"
    actions := accepted ++ [setTimeout 1000, dispatch 0, sendText 0 "abc", dispatch 0,
      dispatch 2000]
    rejects := some (8, "refuses send RST,ACK in CLOSED, none owed")
    relaxes := some .resetOnAbandon },
  { name := "a user timeout in SYN-SENT sends an RST (ADR 0023)"
    actions := [connect, setTimeout 1000, dispatch 0, dispatch 2000]
    rejects := some (3, "refuses send RST,ACK in CLOSED, none owed")
    relaxes := some .resetOnAbandon },
  { name := "SEND in SYN-SENT is refused (ADR 0025)"
    actions := [connect, dispatch 0, sendText 0 "abc"]
    rejects := some (2, "refuses SEND 3 octets, error connection illegal in SYN-SENT")
    relaxes := some .callsRefusedBeforeEstablished },
  { name := "SEND in SYN-RECEIVED is refused (ADR 0025)"
    actions := [listen, seg 0 .syn 1000 none, sendText 0 "abc"]
    rejects := some (2, "refuses SEND 3 octets, error connection illegal in SYN-RECEIVED")
    relaxes := some .callsRefusedBeforeEstablished },
  { name := "RECEIVE in LISTEN is refused (ADR 0025)"
    actions := [listen, recvSlice 0 3]
    rejects := some (1, "refuses RECEIVE, error connection illegal in LISTEN")
    relaxes := some .callsRefusedBeforeEstablished },
  { name := "RECEIVE in SYN-RECEIVED is refused (ADR 0025)"
    actions := [listen, seg 0 .syn 1000 none, recvSlice 0 3]
    rejects := some (2, "refuses RECEIVE, error connection illegal in SYN-RECEIVED")
    relaxes := some .callsRefusedBeforeEstablished },
  { name := "RECEIVE in LAST-ACK returns the octets on hand (ADR 0022)"
    actions := accepted ++ [seg 0 .fin 1001 (some 10001) "abc", call 0 "close", recvSlice 0 3]
    rejects := some (6, "refuses RECEIVE, ok, octets in LAST-ACK")
    relaxes := some .unreadOutlastsClose },
  { name := "RECEIVE in CLOSING returns the octets on hand (ADR 0022)"
    actions := accepted ++ [call 0 "close", dispatch 0, seg 0 .fin 1001 (some 10001) "abc", recvSlice 0 3]
    rejects := some (7, "refuses RECEIVE, ok, octets in CLOSING")
    relaxes := some .unreadOutlastsClose },
  { name := "RECEIVE in TIME-WAIT returns the octets on hand (ADR 0022)"
    actions := accepted ++ [call 0 "close", dispatch 0, seg 0 .fin 1001 (some 10002) "abc", recvSlice 0 3]
    rejects := some (7, "refuses RECEIVE, ok, octets in TIME-WAIT")
    relaxes := some .unreadOutlastsClose },
  { name := "RECEIVE after LAST-ACK's ACK returns the octets on hand (ADR 0022)"
    actions := accepted ++ [seg 0 .fin 1001 (some 10001) "abc", call 0 "close", dispatch 0,
      seg 0 .none 1005 (some 10002), recvSlice 0 3]
    rejects := some (7, "SEGMENT ARRIVES ACK in LAST-ACK: not related by received")
    relaxes := some .unreadOutlastsClose },
  { name := "RECEIVE after an ABORT returns the octets on hand (ADR 0022)"
    actions := accepted ++ [seg 0 .psh 1001 (some 10001) "abc", call 0 "abort", recvSlice 0 3]
    rejects := some (5, "ABORT, ok in ESTABLISHED: not related by received")
    relaxes := some .unreadOutlastsClose },
  { name := "RECEIVE after a user timeout returns the octets on hand (ADR 0022)"
    actions := accepted ++ [setTimeout 1000, seg 0 .psh 1001 (some 10001) "abc", sendText 0 "xyz",
      dispatch 0, dispatch 2000, recvSlice 2000 3]
    rejects := some (8, "USER TIMEOUT, then send RST,ACK in ESTABLISHED: not related by received")
    relaxes := some .unreadOutlastsClose },
  { name := "RECEIVE after an RST returns the octets on hand, a reading of the RFC"
    actions := accepted ++ [seg 0 .psh 1001 (some 10001) "abc", seg 0 .rst 1004 none,
      recvSlice 0 2, recvSlice 0 2, recvSlice 0 2]
    rejects := none },
  { name := "a reset socket keeps no octets"
    actions := accepted ++ [seg 0 .psh 1001 (some 10001) "abc", seg 0 .rst 1004 none,
      call 0 "reset", listen]
    rejects := none },
  { name := "an ACK after a retransmission timeout goes at SND.NXT (#98)"
    actions := accepted ++
      [sendText 0 "abcdef", dispatch 0, seg 0 .none 1001 (some 10001) (wnd := 2),
       dispatch 2000, seg 2000 .none 5000 (some 10001)]
    rejects := none },
  -- The window has closed on an octet sent inside it, which the TCB cannot
  -- tell from a probe. SND.UNA is then SND.NXT - 1, a keep-alive's sequence
  -- number (MUST-26).
  { name := "an ACK goes at SND.UNA, with one octet outstanding at a zero window (ADR 0026)"
    actions := accepted ++
      [sendText 0 "a", dispatch 0, seg 0 .none 1001 (some 10001) (wnd := 0),
       dispatch 2000, seg 2000 .none 5000 (some 10001)]
    rejects := some (8, "refuses send ACK in ESTABLISHED")
    relaxes := some .ackBeforeProbe },
  -- The probe's octet is sent, but `remoteLastSeq` stays before it. A peer
  -- whose zero window refused the octet accepts only this number.
  { name := "an ACK after a zero-window probe goes at SND.UNA, not SND.NXT (ADR 0026)"
    actions := accepted ++
      [seg 0 .none 1001 (some 10001) (wnd := 0), sendText 0 "abcd", dispatch 0, dispatch 5000,
       seg 5010 .none 1001 (some 10001) "x" (wnd := 0), dispatch 5100]
    rejects := some (9, "refuses send ACK in ESTABLISHED")
    relaxes := some .ackBeforeProbe },
  { name := "a retransmission timeout at a zero window starts probes, not keep-alives (#129)"
    actions := accepted ++
      [call 0 "set_keep_alive" [("interval", (1000000 : Nat))], sendText 0 "abc", dispatch 0,
       seg 0 .none 1001 (some 10001) (wnd := 0), dispatch 2000, dispatch 5000, dispatch 9000,
       seg 9000 .none 1001 (some 10002) (wnd := 0), dispatch 20000,
       seg 20000 .none 1001 (some 10002), dispatch 20000]
    rejects := none },
  { name := "a partial ACK that closes the window leaves the rest to be sent again (#134)"
    actions := accepted ++
      [call 0 "set_keep_alive" [("interval", (1000000 : Nat))], sendText 0 "abcdef", dispatch 0,
       seg 10 .none 1001 (some 10004) (wnd := 0), seg 20 .none 1001 (some 10004), dispatch 30,
       dispatch 5000, dispatch 60000]
    rejects := none },
  { name := "our FIN goes again after three duplicate ACKs (#135)"
    actions := accepted ++ [call 0 "close", dispatch 0] ++
      List.replicate 4 (seg 10 .none 1001 (some 10001)) ++
      [dispatch 20, dispatch 60000, seg 60000 .none 1001 (some 10002)]
    rejects := none },
  { name := "our FIN waits for a window that its text fills (#130)"
    actions := accepted ++ [seg 0 .none 1001 (some 10001) (wnd := 6), sendText 0 "abcdef",
      call 0 "close", dispatch 0, dispatch 5, seg 10 .none 1001 (some 10007) (wnd := 6),
      dispatch 10, seg 20 .none 1001 (some 10008)]
    rejects := none },
  { name := "our FIN waits behind a byte in flight that fills the window (#130)"
    actions := accepted ++ [seg 0 .none 1001 (some 10001) (wnd := 1), sendText 0 "a", dispatch 0,
      call 0 "close", dispatch 5, seg 10 .none 1001 (some 10002) (wnd := 1), dispatch 10]
    rejects := none },
  { name := "a zero-window probe's byte carries no FIN, and the FIN is the next probe (#130)"
    actions := accepted ++ [seg 0 .none 1001 (some 10001) (wnd := 0), sendText 0 "a",
      call 0 "close", dispatch 0, dispatch 5000, seg 5010 .none 1001 (some 10002) (wnd := 0),
      dispatch 5010, dispatch 20000, dispatch 60000, seg 60010 .none 1001 (some 10003) (wnd := 0)]
    rejects := none },
  { name := "a close at a zero window sends the FIN as the probe, and no keep-alives (#130)"
    actions := accepted ++ [call 0 "set_keep_alive" [("interval", (1000000 : Nat))],
      seg 0 .none 1001 (some 10001) (wnd := 0), call 0 "close", dispatch 0, dispatch 1500,
      dispatch 5000, dispatch 20000]
    rejects := none },
  { name := "a fast retransmission of text that fills the window carries no FIN (#130)"
    actions := accepted ++ [seg 0 .none 1001 (some 10001) (wnd := 6), sendText 0 "abcdef",
      call 0 "close", dispatch 0] ++ List.replicate 4 (seg 10 .none 1001 (some 10001) (wnd := 6)) ++
      [dispatch 20]
    rejects := none },
  { name := "a fast retransmission sends no new data past the window (#140)"
    actions := accepted ++ [seg 0 .none 1001 (some 10001) (wnd := 4), sendText 0 "abcdefghij",
      dispatch 0] ++ List.replicate 3 (seg 10 .none 1001 (some 10001) (wnd := 4)) ++
      [dispatch 20, seg 30 .none 1001 (some 10005), dispatch 30]
    rejects := none },
  { name := "the window a keep-alive offers is honoured (#116)"
    actions := accepted ++ [call 0 "set_keep_alive" [("interval", (1000000 : Nat))], dispatch 0,
      seg 10 .none 1001 (some 10001) "abcdefgh", dispatch 100, recvSlice 100 8, dispatch 5000,
      seg 5010 .none 1009 (some 10001) ("".pushn 'x' 64), dispatch 5020]
    rejects := none },
  { name := "the window a zero-window probe offers is honoured (#116)"
    actions := accepted ++ [seg 0 .none 1001 (some 10001) (wnd := 0), sendText 0 "abcd",
      seg 10 .none 1001 (some 10001) "abcdefgh" (wnd := 0), dispatch 100, recvSlice 100 8,
      dispatch 5000, seg 5010 .none 1009 (some 10001) ("".pushn 'x' 64) (wnd := 0)]
    rejects := none },
  { name := "a window update in LAST-ACK lets the data and our FIN go (#113)"
    actions := accepted ++ [seg 0 .fin 1001 (some 10001) (wnd := 0), sendText 0 "abcd",
      call 0 "close", dispatch 10, seg 20 .none 1002 (some 10001), dispatch 20,
      seg 30 .none 1002 (some 10006)]
    rejects := none },
  { name := "our FIN goes again after three duplicate ACKs in LAST-ACK (#113)"
    actions := lastAck ++ [dispatch 0] ++ List.replicate 4 (seg 10 .none 1002 (some 10001)) ++
      [dispatch 20, seg 30 .none 1002 (some 10002)]
    rejects := none },
  { name := "a SYN and a SYN,ACK sent again offer the same window scale"
    engine := engine 131072 64
    actions := [connect, dispatch 0, dispatch 2000, call 0 "reset", listen,
      seg 0 .syn 1000 none (wscale := some 3), dispatch 0, dispatch 2000]
    rejects := none },
  { name := "a simultaneous open whose peer offers no window scale: our SYN,ACK offers none"
    engine := engine 131072 64
    actions := [connect, dispatch 0, seg 0 .syn 1000 none, dispatch 2000, dispatch 9000]
    rejects := none },
  { name := "MAY-12: an ACK just below SND.UNA is ignored, and the segment's text taken"
    actions := accepted ++
      [sendText 0 "abc", dispatch 0, seg 0 .none 1001 (some 10004),
       seg 0 .psh 1001 (some 10001) "xy", seg 0 .psh 1003 (some 10001) "z" (wnd := 5),
       dispatch 0]
    rejects := none },
  { name := "MAY-12: an ACK more than MAX.SND.WND below SND.UNA drops the segment, answered with an ACK"
    actions := accepted ++
      [sendText 0 "abc", dispatch 0, seg 0 .none 1001 (some 10004) (wnd := 10),
       seg 0 .psh 1001 (some 9003) "xy", seg 0 .psh 1001 (some 9004) "xy", dispatch 0]
    rejects := none },
  { name := "an old ACK in each state after our close is ignored"
    actions := accepted ++ [call 0 "close", dispatch 0, seg 0 .psh 1001 (some 10000) "ab",
      seg 0 .none 1003 (some 10002), seg 0 .psh 1003 (some 10001) "cd",
      seg 0 .fin 1005 (some 10001), seg 0 .none 1006 (some 10001)]
    rejects := none },
  { name := "an old ACK in CLOSING and in LAST-ACK is ignored"
    actions := closing ++ [seg 0 .none 1002 (some 10000), seg 0 .none 1002 (some 10002), call 0 "reset"] ++
      lastAck ++ [dispatch 0, seg 0 .none 1002 (some 10000), seg 0 .none 1002 (some 10002)]
    rejects := none },
  { name := "a segment out of the window with an old ACK draws an ACK"
    actions := accepted ++
      [sendText 0 "abc", dispatch 0, seg 0 .none 1001 (some 10004), seg 0 .psh 900 (some 10001) "xy"]
    rejects := none },
  { name := "the receive window runs to the furthest edge advertised, not the last"
    engine := engine 131072 64
    actions := accepted (some 0) ++ [dispatch 0, seg 0 .psh 1001 (some 10001) "a", dispatch 20,
      seg 20 .psh 132070 (some 10001) "xyz", seg 20 .psh 132073 (some 10001) "w"]
    rejects := none },
  { name := "a hole filled leaves the furthest edge advertised"
    engine := engine 131072 64
    actions := accepted (some 0) ++ [dispatch 0, seg 0 .psh 1002 (some 10001) "bc",
      seg 0 .psh 1001 (some 10001) "a", seg 0 .psh 132070 (some 10001) "xyz"]
    rejects := none },
  { name := "text that fills a hole replaces octets held past it (#149)"
    actions := accepted ++ [seg 0 .psh 1003 (some 10001) "XX", seg 0 .psh 1001 (some 10001) "abcd"]
    rejects := none },
  { name := "text past a hole replaces some of the octets held there (#149)"
    actions := accepted ++ [seg 0 .psh 1005 (some 10001) "wxyz", seg 0 .psh 1003 (some 10001) "cdeX",
      seg 0 .psh 1001 (some 10001) "ab"]
    rejects := none },
  { name := "text on a SYN|ACK is dropped (ADR 0020)"
    actions := [connect, dispatch 0, seg 0 .syn 1000 (some 10001) "abc"]
    rejects := some (2, "SEGMENT ARRIVES SYN,ACK+text in SYN-SENT: not related by RCV.NXT, RCV.WND, \
      received")
    relaxes := some .synAckTextDropped },
  { name := "TIME-WAIT: a segment in the window leaves the timer as it was"
    actions := accepted ++
      [call 0 "close", dispatch 0, seg 0 .fin 1001 (some 10002), seg 5000 .none 1002 (some 10002),
       dispatch 240000]
    rejects := none },
  { name := "TIME-WAIT: a retransmission of the peer's FIN restarts the timer"
    actions := accepted ++
      [call 0 "close", dispatch 0, seg 0 .fin 1001 (some 10002), seg 5000 .fin 1001 (some 10002),
       dispatch 241000, dispatch 245000]
    rejects := none },
  { name := "RECEIVE in SYN-SENT is refused (ADR 0025)"
    actions := [connect, dispatch 0, recvSlice 0 3]
    rejects := some (2, "refuses RECEIVE, error connection illegal in SYN-SENT")
    relaxes := some .callsRefusedBeforeEstablished },
  { name := "a SYN,ACK sent again offers 65,535 after an ACK with a scaled window offers more (#150)"
    engine := engine 70000
    -- The ACK's edge still stands, so the text past the SYN,ACK's is taken.
    actions := [listen, seg 0 .syn 1000 none (wscale := some 0), dispatch 0,
      seg 10 .none 900000 (some 10001), dispatch 1100, seg 1200 .none 1001 (some 10001),
      seg 1200 .none 70000 (some 10001) "abc"]
    rejects := none },
  { name := "check order: in SYN-RECEIVED, a bad ACK out of the window draws an RST (ADR 0019)"
    actions := [listen, seg 0 .syn 1000 none, dispatch 0, seg 0 .none 900000 (some 5)]
    rejects := some (3, "refuses send RST in SYN-RECEIVED, none owed")
    relaxes := some .resetBadAckInSynReceived },
  { name := "check order: in ESTABLISHED, an ACK past SND.NXT out of the window draws an ACK"
    actions := accepted ++ [seg 0 .none 900000 (some 20000)]
    rejects := none },
  { name := "check order: in TIME-WAIT, the peer's FIN again with an old ACK restarts the timer"
    actions := timeWait ++ [seg 5000 .fin 1001 (some 10001)]
    rejects := none },
  { name := "check order: in TIME-WAIT, the peer's FIN again with an ACK below MAY-12's leaves the timer"
    actions := timeWait ++ [seg 5000 .fin 1001 (some 9001)]
    rejects := none },
  { name := "check order: in TIME-WAIT, the peer's FIN again with no ACK leaves the timer"
    actions := timeWait ++ [seg 5000 .fin 1001 none]
    rejects := none },
  { name := "check order: in TIME-WAIT, the peer's FIN again with an ACK past SND.NXT leaves the timer"
    actions := timeWait ++ [seg 5000 .fin 1001 (some 20000)]
    rejects := none },
  { name := "an MSS option below 48 is taken as 48 (ADR 0021)"
    actions := [listen, seg 0 .syn 1000 none (mss := some 10), dispatch 0]
    rejects := some (1, "SEGMENT ARRIVES SYN in LISTEN: not related by send MSS")
    relaxes := some .peerMssFloor },
  { name := "an MSS option of 0 is taken as absent (ADR 0021)"
    actions := [connect, dispatch 0, seg 0 .syn 1000 (some 10001) (mss := some 0)]
    rejects := some (2, "SEGMENT ARRIVES SYN,ACK in SYN-SENT: not related by send MSS")
    relaxes := some .peerMssFloor },
  { name := "close in SYN-RECEIVED waits for the ACK of our SYN (ADR 0014)"
    actions := [listen, seg 0 .syn 1000 none, dispatch 0, call 0 "close"]
    rejects := some (3, "CLOSE, ok in SYN-RECEIVED: not related by state, close queued")
    relaxes := some .closeAfterSynAcked },
  { name := "a passive OPEN with no port on an open socket shows the RFC's error"
    actions := accepted ++ [listenOn 0]
    rejects := none },
  { name := "RECEIVE after the peer's FIN and an RST: no connection"
    actions := accepted ++ [seg 0 .fin 1001 (some 10001), seg 0 .rst 1002 none, recvSlice 0 3]
    rejects := none },
  { name := "TIME-WAIT: old text dropped there restarts the timer, as the spec allows"
    actions := timeWait ++ [seg 5000 .none 1000 (some 10002) "a", dispatch 240000, dispatch 245000]
    rejects := none },
  { name := "a SYN in the window in SYN-RECEIVED returns to LISTEN, and a new SYN connects (#152)"
    actions := [listen, seg 0 .syn 1000 none, dispatch 0, seg 0 .syn 1005 none,
      seg 0 .syn 2000 none, dispatch 0, seg 0 .syn 2005 (some 10001) "abc",
      seg 0 .syn 3000 none, dispatch 0, seg 0 .none 3001 (some 10001) "abc"]
    rejects := none },
  { name := "a SYN in the window in SYN-RECEIVED with a close queued deletes the TCB (#152)"
    actions := [listen, seg 0 .syn 1000 none, dispatch 0, call 0 "close", seg 0 .syn 1005 none]
    rejects := none },
  { name := "the peer's own SYN again in SYN-RECEIVED, with text or without, changes nothing (#152)"
    actions := [listen, seg 0 .syn 1000 none, seg 0 .syn 1000 none "abc", seg 0 .syn 1005 none,
      dispatch 0, seg 0 .syn 1000 none, seg 2000 .syn 1000 none "a", seg 4000 .syn 1000 none "abc",
      seg 6000 .syn 1000 (some 10001) "abc", seg 6000 .none 1001 (some 10001) "abc"]
    rejects := none },
  { name := "a SYN in SYN-RECEIVED after an active OPEN draws a challenge ACK (#152)"
    actions := [connect, seg 0 .syn 1000 none, seg 0 .syn 1005 none, dispatch 0,
      seg 0 .syn 1005 none, seg 2000 .syn 1005 (some 10001), seg 4000 .syn 1000 (some 10001) "abc",
      seg 4000 .none 1001 (some 10001) "abc"]
    rejects := none },
  { name := "a segment that starts before the peer's SYN completes SYN-RECEIVED and gives its window (#148)"
    actions := [listen, seg 0 .syn 1000 none (wnd := 5), dispatch 0,
      seg 0 .none 999 (some 10001) "abcd" (wnd := 77), call 0 "reset",
      listen, seg 0 .syn 1000 none (wnd := 5), dispatch 0, call 0 "close",
      seg 0 .fin 999 (some 10001) "abcd" (wnd := 77), call 0 "reset",
      connect, dispatch 0, seg 0 .syn 1000 none (wnd := 5), dispatch 0,
      seg 0 .none 999 (some 10001) "abcd" (wnd := 77)]
    rejects := none },
  { name := "ABORT in CLOSED answers connection does not exist"
    actions := [call 0 "abort", connect, dispatch 0, call 0 "abort", call 0 "abort", dispatch 0,
      call 0 "abort"]
    rejects := none },
  { name := "ABORT in SYN-RECEIVED, before and after the SYN|ACK, and with a close queued"
    actions := [listen, seg 0 .syn 1000 none, call 0 "abort", dispatch 0,
      listen, seg 0 .syn 1000 none, dispatch 0, call 0 "abort", dispatch 0,
      listen, seg 0 .syn 1000 none, call 0 "close", call 0 "abort", dispatch 0]
    rejects := none },
  { name := "ABORT with data in flight, after a retransmission timeout"
    actions := accepted ++ [sendText 0 "abcdef", dispatch 0, call 0 "abort", dispatch 2000]
    rejects := none },
  { name := "OPEN in TIME-WAIT is refused, passive and active"
    actions := timeWait ++ [listen, connect]
    rejects := none },
  { name := "ABORT in CLOSING sends an RST (ADR 0023)"
    actions := closing ++ [call 0 "abort", dispatch 0]
    rejects := some (7, "ABORT, ok in CLOSING: not related by RST owed")
    relaxes := some .resetOnAbandon },
  { name := "ABORT in LAST-ACK sends an RST (ADR 0023)"
    actions := lastAck ++ [call 0 "abort", dispatch 0]
    rejects := some (6, "ABORT, ok in LAST-ACK: not related by RST owed")
    relaxes := some .resetOnAbandon },
  { name := "ABORT in TIME-WAIT sends an RST (ADR 0023)"
    actions := timeWait ++ [call 0 "abort", dispatch 0]
    rejects := some (7, "ABORT, ok in TIME-WAIT: not related by RST owed")
    relaxes := some .resetOnAbandon },
  { name := "CLOSE in CLOSING answers connection closing"
    actions := closing ++ [call 0 "close"]
    rejects := none },
  { name := "CLOSE in LAST-ACK answers connection closing"
    actions := lastAck ++ [call 0 "close"]
    rejects := none },
  { name := "CLOSE in TIME-WAIT answers connection closing"
    actions := timeWait ++ [call 0 "close"]
    rejects := none },
  { name := "an active OPEN in LISTEN is refused (ADR 0024)"
    actions := [listen, connect]
    rejects := some (1, "refuses OPEN active, error connection already exists in LISTEN")
    relaxes := some .activeOpenInListenRefused },
  { name := "a second FIN at RCV.NXT in CLOSE-WAIT is ignored, its window taken (#151)"
    actions := accepted ++ [seg 0 .fin 1001 (some 10001), seg 0 .fin 1002 (some 10001) (wnd := 77),
      dispatch 20]
    rejects := none },
  { name := "a second FIN at RCV.NXT, after old text or in CLOSING and LAST-ACK, is ignored (#151)"
    actions := accepted ++ [seg 0 .fin 1001 (some 10001) "ab", sendText 0 "abc", dispatch 0,
      seg 0 .fin 1002 (some 10004) "bc", call 0 "reset"] ++
      closing ++ [seg 0 .fin 1002 (some 10002), call 0 "reset"] ++
      lastAck ++ [dispatch 0, seg 0 .fin 1002 (some 10002)]
    rejects := none },
  { name := "a second FIN just past the window, from before RCV.NXT, has its segment dropped (#151)"
    actions := accepted ++ [seg 0 .fin 1001 (some 10001) "abcd", call 0 "close", dispatch 20,
      seg 20 .fin 1005 (some 10002) ("".pushn 'x' 61),
      seg 20 .fin 1005 (some 10002) ("".pushn 'x' 60)]
    rejects := none },
  { name := "a second FIN at a zero window has its ACK taken (#151)"
    actions := accepted ++ [sendText 0 "abc", dispatch 0,
      seg 0 .fin 1001 (some 10001) ("".pushn 'x' 63), seg 0 .fin 1065 (some 10004)]
    rejects := none },
  { name := "a second FIN at RCV.NXT in TIME-WAIT is ignored (#151)"
    actions := timeWait ++ [seg 5000 .fin 1002 (some 10002)]
    rejects := none },
  { name := "a FIN after text already received is taken (#112)"
    actions := accepted ++ [seg 0 .psh 1001 (some 10001) "abcd", seg 0 .fin 1003 (some 10001) "cd",
      dispatch 20, recvSlice 20 8]
    rejects := none },
  { name := "a FIN after text already received, in FIN-WAIT-1 and FIN-WAIT-2"
    actions := accepted ++ [seg 0 .psh 1001 (some 10001) "abcd", call 0 "close", dispatch 0,
      seg 0 .fin 1003 (some 10001) "cd", call 0 "reset"] ++ accepted ++
      [seg 0 .psh 1001 (some 10001) "abcd", call 0 "close", dispatch 0, seg 0 .none 1005 (some 10002),
       seg 0 .fin 1003 (some 10002) "cd", seg 5000 .fin 1003 (some 10002) "cd", dispatch 245000]
    rejects := none },
  { name := "a FIN whose text is cut to the window waits for the rest (#115)"
    actions := accepted ++ [seg 0 .fin 1001 (some 10001) ("".pushn 'a' 64 ++ "b"), dispatch 20,
      recvSlice 20 64, dispatch 20, seg 20 .fin 1001 (some 10001) ("".pushn 'a' 64 ++ "b"),
      dispatch 40, recvSlice 40 64]
    rejects := none },
  { name := "a FIN after a hole is taken sent again, its text received"
    actions := accepted ++ [seg 0 .fin 1005 (some 10001) "ef", seg 0 .psh 1001 (some 10001) "abcd",
      seg 0 .fin 1005 (some 10001) "ef", dispatch 20]
    rejects := none },
  { name := "a listener forgets the MSS of a peer that sent an RST (#119)"
    actions := [listen, seg 0 .syn 1000 none (mss := some 1400), dispatch 0,
      seg 0 .rst 1001 (some 10001), seg 0 .syn 5000 none, dispatch 0, seg 0 .none 5001 (some 10001)]
    rejects := none },
  { name := "a listener forgets that MSS on an MSS of 0 too"
    actions := [listen, seg 0 .syn 1000 none (mss := some 1400), dispatch 0,
      seg 0 .rst 1001 (some 10001), seg 0 .syn 5000 none (mss := some 0), dispatch 0,
      seg 0 .none 5001 (some 10001)]
    rejects := none },
  { name := "a SYN,ACK before our SYN has gone is reset (#120)"
    actions := [connect, seg 0 .syn 1000 (some 10001) (wscale := some 3), dispatch 0,
      seg 0 .syn 1000 (some 10001) (wscale := some 3), dispatch 0]
    rejects := none },
  { name := "an ACK of our SYN,ACK before it has gone is reset (#120)"
    actions := [listen, seg 0 .syn 1000 none (wscale := some 3), seg 0 .none 1001 (some 10001),
      dispatch 0, seg 0 .none 1001 (some 10001), seg 0 .none 1001 (some 10001) "abc", dispatch 20]
    rejects := none },
  { name := "a simultaneous open before our SYN has gone, and an ACK of it"
    actions := [connect, seg 0 .syn 1000 none (wscale := some 3), seg 0 .none 1001 (some 10001),
      dispatch 0, seg 0 .none 1001 (some 10001), seg 0 .none 1001 (some 10001) "abc", dispatch 20]
    rejects := none },
  -- With nothing sent, no ACK is acceptable, one 2^31 from the ISS among them.
  { name := "an ACK half the sequence space from an ISS not yet sent is reset"
    actions := [listen, seg 0 .syn 1000 none, seg 0 .none 1001 (some (10000 + 2 ^ 31)), dispatch 0]
    rejects := none },
  { name := "a connection aborted before our SYN has gone"
    actions := [connect, call 0 "abort", dispatch 0]
    rejects := none },
  { name := "a FIN before text already held is not taken"
    actions := accepted ++ [seg 0 .psh 1005 (some 10001) "ef", seg 0 .fin 1001 (some 10001) "abcd",
      dispatch 20]
    rejects := none },
  { name := "text past a gap is answered when the assembler has no room for it (#167)"
    actions := accepted ++ [1003, 1005, 1007, 1009, 1011].map (seg 0 .psh · (some 10001) "x") ++
      [seg 0 .psh 1001 (some 10001) "ab", dispatch 20, recvSlice 20 8]
    rejects := none },
  { name := "a FIN with no text, past a gap, is ignored and answered (#169)"
    actions := accepted ++ [seg 0 .fin 1005 (some 10001), dispatch 20,
      seg 20 .psh 1001 (some 10001) "abcd", seg 20 .fin 1005 (some 10001), dispatch 40]
    rejects := none },
  { name := "the peer's FIN sent again is answered each time, in CLOSE-WAIT and TIME-WAIT (#171)"
    actions := accepted ++ [seg 0 .fin 1001 (some 10001), seg 20 .fin 1001 (some 10001),
      seg 20 .fin 1001 (some 10001), call 20 "reset"] ++ timeWait ++
      [seg 20 .fin 1001 (some 10002), seg 20 .fin 1001 (some 10002)]
    rejects := none },
  { name := "a second FIN after more text in CLOSE-WAIT is ignored, its ACK taken (#151)"
    actions := accepted ++ [seg 0 .fin 1001 (some 10001), sendText 0 "abc", dispatch 0,
      seg 0 .fin 1002 (some 10004) "xy"]
    rejects := none },
  { name := "a FIN after text already received, at a zero window, is dropped"
    actions := accepted ++ [seg 0 .psh 1001 (some 10001) ("".pushn 'a' 64), dispatch 20,
      seg 20 .fin 1063 (some 10001) "aa"]
    rejects := none },
  -- A FIN just past the window, in each of the segments that carry it.
  { name := "a FIN after text that fills the window is taken (ADR 0027)"
    actions := accepted ++ [seg 0 .fin 1001 (some 10001) ("".pushn 'a' 64), dispatch 20]
    rejects := some (4, "SEGMENT ARRIVES FIN,ACK+text in ESTABLISHED: not related by state, RCV.NXT")
    relaxes := some .finPastWindow },
  { name := "a FIN after old text and text that fills the window is taken (ADR 0027)"
    actions := accepted ++ [seg 0 .psh 1001 (some 10001) "ab",
      seg 0 .fin 1001 (some 10001) ("".pushn 'a' 64), dispatch 20]
    rejects := some (5, "SEGMENT ARRIVES FIN,ACK+text in ESTABLISHED: not related by state, RCV.NXT")
    relaxes := some .finPastWindow },
  { name := "a FIN alone at a zero window is taken, and the next ACK's window (ADR 0027, #153)"
    actions := accepted ++ [seg 0 .psh 1001 (some 10001) ("".pushn 'a' 64), dispatch 20,
      seg 20 .fin 1065 (some 10001), seg 20 .none 1066 (some 10001) (wnd := 77),
      seg 20 .none (1066 + 2 ^ 31 - 1) (some 10001) (wnd := 88), dispatch 40]
    rejects := some (6, "SEGMENT ARRIVES FIN,ACK in ESTABLISHED: not related by state, RCV.NXT")
    relaxes := some .finPastWindow },
  { name := "an RST before RCV.NXT, its text in the window, is dropped (#128)"
    actions := accepted ++ [seg 0 .rst 999 none "abcd"]
    rejects := none },
  { name := "an RST with text at a zero window resets the connection (MUST-66, #128)"
    actions := accepted ++ [seg 0 .psh 1001 (some 10001) ("".pushn 'a' 64), dispatch 20,
      seg 20 .rst 1065 none "b"]
    rejects := none },
  { name := "an RST with text before our SYN,ACK goes returns to LISTEN (#128)"
    actions := [listen, seg 0 .syn 1000 none, seg 0 .rst 1001 none "b"]
    rejects := none },
  { name := "text on a SYN in LISTEN is dropped, as the spec allows (ADR 0020)"
    actions := [listen, seg 0 .syn 1000 none "abc", dispatch 0]
    rejects := none },
  { name := "text on a SYN in SYN-SENT is dropped, as the spec allows (ADR 0020)"
    actions := [connect, dispatch 0, seg 0 .syn 1000 none "abc", dispatch 0]
    rejects := none }]

/-- The socket and the TCB after following `actions` from `e`. -/
def followTrace (e : Engine) (actions : List Action) : Except String (TCP.Socket × Spec.Tcb) := do
  let mut e := e
  let mut tcb := Spec.seed e.socket
  for a in actions do
    let (e', ls) ← stepOf e a
    e := e'
    match Spec.followAll Spec.kept (fun c => decide (e.socket.Refines c)) tcb (ls.getD []) with
    | some t => tcb := t
    | none => throw "rejected"
  return (e.socket, tcb)

/-- Each part of the relation flags a TCB built to break it, and only it,
on a connection with octets each way. -/
def relationBites : TestM Unit := do
  let actions := accepted ++
    [seg 0 .psh 1001 (some 10001) "abc", seg 0 .psh 1006 (some 10001) "fg", sendText 0 "xyz",
     dispatch 0]
  let .ok (s, t) := followTrace engine actions | check "relation: the trace is followed" false
  checkEq "relation: the socket and the TCB followed are related" (s.unrelated t) []
  check "relation: they hold octets each way, and some out of order"
    (!t.received.isEmpty && !t.held.isEmpty && !t.sendQueue.isEmpty)
  let cases : List (String × Spec.Tcb) := [
    ("state", { t with state := .closeWait }),
    ("close queued", { t with closeQueued := true }),
    ("endpoints", { t with remote := none }),
    ("SYN acknowledged", { t with synAcked := false }),
    ("SND.UNA", { t with sndUna := t.sndUna.add 1 }),
    ("SND.NXT", { t with sndNxt := t.sndNxt.add 1 }),
    ("SND.WND, SND.WL1, SND.WL2", { t with sndWnd := some 7 }),
    ("MAX.SND.WND", { t with maxSndWnd := t.maxSndWnd + 1 }),
    ("RCV.NXT", { t with rcvNxt := t.rcvNxt.add 1 }),
    ("RCV.WND", { t with rcvWnd := t.rcvWnd + 1 }),
    ("received", { t with received := t.received ++ [0] }),
    ("held", { t with held := t.held ++ [some 0] }),
    ("send queue", { t with sendQueue := t.sendQueue ++ [0] }),
    ("send MSS", { t with sndMss := s.remoteMss - 1 }),
    ("window scales", { t with peerScale := some 3, ourScale := some 3 })]
  for (name, broken) in cases do
    checkEq s!"relation: {name} flags a TCB breaking it" (s.unrelated broken) [name]
  -- SND.UNA ≤ remoteLastSeq ≤ SND.NXT is of the socket alone.
  let far := { s with remoteLastSeq := s.sndMax.add 1 }
  check "relation: SND.UNA ≤ remoteLastSeq ≤ SND.NXT flags a socket breaking it"
    ((far.unrelated t).contains "SND.UNA ≤ remoteLastSeq ≤ SND.NXT")
  -- The parts that hold only in some states, each from a trace to one.
  let inState (what : String) (actions : List Action) (name : String)
      (breakIt : TCP.Socket → Spec.Tcb → Spec.Tcb) : TestM Unit :=
    match followTrace engine actions with
    | .ok (s, t) =>
      checkEq s!"relation: {name} flags a TCB breaking it, {what}"
        (s.unrelated t, s.unrelated (breakIt s t)) ([], [name])
    | .error err => check s!"relation: the trace to {what} is followed" false err
  let synRcvd := [listen, seg 0 .syn 1000 none, dispatch 0]
  inState "in SYN-RECEIVED" synRcvd "passive or active" fun _ t => { t with origin := .active }
  -- Before the spec has taken a window, the next step still reads it.
  inState "in SYN-RECEIVED" synRcvd "MAX.SND.WND" fun _ t => { t with maxSndWnd := 0 }
  inState "in SYN-SENT" [connect, dispatch 0] "MAX.SND.WND" fun _ t => { t with maxSndWnd := 7 }
  inState "in SYN-RECEIVED" synRcvd "ISS" fun _ t => { t with iss := t.iss.add 1 }
  inState "in TIME-WAIT" timeWait "TIME-WAIT" fun _ t =>
    { t with timeWaitFrom := t.timeWaitFrom + Duration.ofMillis 1 }
  inState "after an ABORT" (accepted ++ [call 0 "abort"]) "RST owed" fun _ t => { t with owed := [] }
  inState "after an ABORT, its SEQ" (accepted ++ [call 0 "abort"]) "RST owed" fun _ t =>
    { t with owed := t.owed.map fun p => { p with seg := { p.seg with seq := p.seg.seq.add 1 } } }
  -- What the next segment in LISTEN and SYN-SENT reads.
  inState "in LISTEN" [listen] "RCV.WND" fun _ t => { t with rcvWnd := 1 }
  inState "in SYN-SENT" [connect, dispatch 0] "passive or active" fun _ t =>
    { t with origin := .passive t.localSocket }
  inState "in SYN-SENT" [connect, dispatch 0] "window scales offered" fun _ t =>
    { t with ourScale := none }
  let scaled := [listen, seg 0 .syn 1000 none (wscale := some 3), dispatch 0]
  inState "our scale, in SYN-RECEIVED" scaled "window scales offered" fun _ t =>
    { t with ourScale := none }
  inState "the peer's scale, in SYN-RECEIVED" scaled "window scales offered" fun _ t =>
    { t with peerScale := none }
  inState "a peer's scale it did not send, in SYN-RECEIVED" synRcvd "window scales offered"
    fun _ t => { t with peerScale := some 3 }
  match followTrace engine synRcvd with
  | .ok (s, t) =>
    checkEq "relation: a scale of ours that the peer's SYN ruled out is flagged"
      ({ s with remoteWinShift := 2 }.unrelated t) ["window scales offered"]
  | .error err => check "relation: the trace to SYN-RECEIVED is followed" false err
  inState "in SYN-SENT" [connect, dispatch 0] "RCV.NXT" fun _ t => { t with rcvNxt := ⟨1⟩ }
  inState "after an ABORT with octets unread"
    (accepted ++ [seg 0 .psh 1001 (some 10001) "abc", call 0 "abort"]) "received" fun _ t =>
    { t with received := [] }
  -- Of the socket alone: a close queued, or octets received, where neither can be.
  check "relation: a close queued outside SYN-RECEIVED is flagged"
    (({ s with closeQueued := true }.unrelated { t with closeQueued := true }) == ["close queued"])
  match followTrace engine synRcvd with
  | .ok (s, t) =>
    let s := { s with rxBuffer := (s.rxBuffer.enqueueSlice "a".toUTF8).1 }
    check "relation: octets received before ESTABLISHED are flagged"
      ((s.unrelated { t with received := [97] }).contains "nothing received before ESTABLISHED")
  | .error err => check "relation: the trace to SYN-RECEIVED is followed" false err

def checkWitnesses : TestM Unit := do
  for w in witnesses do
    let rs := match w.relaxes with
      | some r => Spec.kept.erase r
      | none => Spec.kept
    match firstRejection rs w.engine w.actions with
    | .error err => check s!"witness: {w.name}" false err
    | .ok got =>
      let ok := match got, w.rejects with
        | none, none => true
        | some (i, why), some (j, words) => i == j && (why.splitOn words).length > 1
        | _, _ => false
      check s!"witness: {w.name}" ok s!"rejects {got}"
    if w.relaxes.isSome then
      let got := firstRejection Spec.kept w.engine w.actions
      check s!"witness: {w.name}: followed with the relaxation"
        (match got with | .ok none => true | _ => false) s!"{repr got}"

def suite : TestM Unit := do
  relationBites
  checkWitnesses
  for set in featureSets do checkSet set

end Smollet.Tests.Refinement
