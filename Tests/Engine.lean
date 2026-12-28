import Tests.Harness
import Tests.Replay
import Tests.Departures

/-!
# smollet's engine against the vectors

The engine as a replay subject: it decodes a recorded socket state into a
`Smollet.TCP.Socket`, answers each step with the engine, and encodes its
state back under smoltcp's field names.

The suite checks the engine three ways:

- **States.** Every recorded state decodes and encodes back to itself,
  `observed` included, so the queries and `poll_at` agree with smoltcp's in
  every state the vectors reach.
- **Steps.** Every step, started from the state recorded before it, gives
  the recorded result and state. A step whose socket holds out-of-order data
  is skipped here, because the vectors record only the received bytes that
  are queued, not those waiting in the assembler.
- **Replays.** Every socket, replayed whole from its initial state.

A step listed in `Tests/Departures.lean` is checked against its entry
rather than its recording, in all three. Each entry must still be needed:
the step as recorded, from the state before it, must fail.

Each check runs over the vectors of both feature sets, IPv4 and IPv6, and
reports each set's count apart.
-/

namespace Smollet.Tests.Engine

open Lean (Json)
open Smollet.Storage Smollet.TCP Smollet.Wire
open Smollet.Tests.Vectors Smollet.Tests.Replay
open Std.Net (IPv4Addr)

/-- The engine and what a step's `Context` is built from. -/
structure Engine where
  socket : TCP.Socket
  now : Instant
  ipMtu : Nat
  addresses : List Cidr
  isn : SeqNum
  /-- The constant the tests' timestamp generator gives. -/
  tsval : UInt32

def Engine.context (e : Engine) : TCP.Context :=
  { now := e.now, ipMtu := e.ipMtu, addresses := e.addresses, isn := e.isn, tsval := e.tsval }

/-! ## Decoding -/

def parseEndpoint (s : String) : Except String Endpoint := do
  let (addr, port) ← splitEndpoint s
  pure { addr, port }

def parseCidr (s : String) : Except String Cidr :=
  match s.splitOn "/" with
  | [a, p] => do
    let some prefixLen := p.toNat? | throw s!"bad prefix in {s}"
    let some c := Cidr.new? (← parseAddr a) prefixLen | throw s!"prefix too long in {s}"
    pure c
  | _ => throw s!"not a CIDR: {s}"

def instant (j : Json) : Except String Instant := (⟨·⟩) <$> u64 j
def duration (j : Json) : Except String Duration := (⟨·⟩) <$> u64 j
def seqNum (j : Json) : Except String SeqNum := (⟨·⟩) <$> u32 j

def decodeState : String → Except String TCP.State
  | "closed" => pure .closed
  | "listen" => pure .listen
  | "syn_sent" => pure .synSent
  | "syn_received" => pure .synReceived
  | "established" => pure .established
  | "fin_wait_1" => pure .finWait1
  | "fin_wait_2" => pure .finWait2
  | "close_wait" => pure .closeWait
  | "closing" => pure .closing
  | "last_ack" => pure .lastAck
  | "time_wait" => pure .timeWait
  | s => throw s!"unknown state {s}"

def decodeTimer (j : Json) : Except String Timer := do
  match ← strF j "kind" with
  | "idle" => pure (.idle (← optField j "keep_alive_at" instant))
  | "retransmit" => pure (.retransmit (← withField j "expires_at" instant))
  | "fast_retransmit" => pure .fastRetransmit
  | "zero_window_probe" =>
    pure (.zeroWindowProbe (← withField j "expires_at" instant) (← withField j "delay" duration))
  | "close" => pure (.close (← withField j "expires_at" instant))
  | k => throw s!"unknown timer {k}"

def decodeRtte (j : Json) : Except String RttEstimator := do
  pure {
    haveMeasurement := ← boolF j "have_measurement"
    srtt := ← withField j "srtt" u32
    rttvar := ← withField j "rttvar" u32
    rto := ← withField j "rto" u32
    timestamp := ← optField j "sample" fun s => do
      pure (← withField s "at" instant, ← withField s "seq" seqNum)
    maxSeqSent := ← optField j "max_seq_sent" seqNum
    rtoCount := ← withField j "rto_count" u8 }

def decodeRing (j : Json) : Except String RingBuffer := do
  pure (RingBuffer.ofParts (← natF j "capacity") (← natF j "read_at")
    (← decodeHex (← strF j "data")))

def decodeAssembler (capacity : Nat) (j : Json) : Except String Assembler := do
  let ranges ← (← j.getArr?).toList.mapM fun r => do
    match ← r.getArr? with
    | #[l, r] => pure (← l.getNat?, ← r.getNat?)
    | _ => throw "an assembler range is not a pair"
  pure (Assembler.ofRanges capacity ranges)

/-- A `usize`, where `"max"` is `usize::MAX`. -/
def usize (j : Json) : Except String Nat :=
  if j == Json.str "max" then pure usizeMax else j.getNat?

def decodeCongestion (j : Json) : Except String Congestion := do
  match ← strF j "kind" with
  | "none" => pure .none
  | "reno" =>
    pure (.reno {
      cwnd := ← withField j "cwnd" usize
      mss := ← withField j "mss" usize
      ssthresh := ← withField j "ssthresh" usize
      rwnd := ← withField j "rwnd" usize
      inFastRecovery := ← boolF j "in_fast_recovery"
      inRtoRecovery := ← boolF j "in_rto_recovery" })
  | k => throw s!"unknown congestion control {k}"

def decodeAckDelayTimer (j : Json) : Except String AckDelayTimer := do
  match ← strF j "kind" with
  | "idle" => pure .idle
  | "waiting" => pure (.waiting (← withField j "at" instant))
  | "immediate" => pure .immediate
  | k => throw s!"unknown delayed-ACK timer {k}"

def decodeListenEndpoint (j : Json) : Except String ListenEndpoint := do
  pure { addr := ← optField j "addr" fun a => do parseAddr (← a.getStr?),
         port := ← withField j "port" u16 }

def decodeTuple (j : Json) : Except String Tuple := do
  pure { localEp := ← parseEndpoint (← strF j "local"),
         remoteEp := ← parseEndpoint (← strF j "remote") }

/-- Decode a whole recorded state, at time `now`. -/
def decodeEngine (cx : Vectors.Context) (now : Instant) (tsval : UInt32) (j : Vectors.State) :
    Except String Engine := do
  let ts ← optField j "tsval" u32
  let socket : TCP.Socket := {
    state := ← decodeState (← strF j "state")
    timer := ← withField j "timer" decodeTimer
    rtte := ← withField j "rtte" decodeRtte
    assembler := ← withField j "assembler" (decodeAssembler cx.assemblerCapacity)
    rxBuffer := ← withField j "rx_buffer" decodeRing
    rxFinReceived := ← boolF j "rx_fin_received"
    -- smoltcp has no such field: its `close` leaves SYN-RECEIVED at once.
    closeQueued := false
    txBuffer := ← withField j "tx_buffer" decodeRing
    timeout := ← optField j "timeout" duration
    keepAlive := ← optField j "keep_alive" duration
    hopLimit := ← optField j "hop_limit" u8
    listenEndpoint := ← withField j "listen_endpoint" decodeListenEndpoint
    tuple := ← optField j "tuple" decodeTuple
    localSeqNo := ← withField j "local_seq_no" seqNum
    remoteSeqNo := ← withField j "remote_seq_no" seqNum
    remoteLastSeq := ← withField j "remote_last_seq" seqNum
    sndMax := ⟨0⟩
    remoteLastAck := ← optField j "remote_last_ack" seqNum
    remoteLastWin := ← withField j "remote_last_win" u16
    -- smoltcp has no such field: its edge is what it works out from these.
    advertisedEdge := ⟨0⟩
    remoteWinShift := ← withField j "remote_win_shift" u8
    remoteWinLen := ← natF j "remote_win_len"
    sndWl1 := ⟨0⟩
    sndWl2 := ⟨0⟩
    maxSndWnd := 0
    remoteWinScale := ← optField j "remote_win_scale" u8
    remoteHasSack := ← boolF j "remote_has_sack"
    remoteMss := ← natF j "remote_mss"
    remoteLastTs := ← optField j "remote_last_ts" instant
    localRxLastSeq := ← optField j "local_rx_last_seq" seqNum
    localRxLastAck := ← optField j "local_rx_last_ack" seqNum
    localRxDupAcks := ← withField j "local_rx_dup_acks" u8
    pendingFastRetransmit := ← boolF j "pending_fast_retransmit"
    ackDelay := ← optField j "ack_delay" duration
    ackDelayTimer := ← withField j "ack_delay_timer" decodeAckDelayTimer
    challengeAckTimer := ← withField j "challenge_ack_timer" instant
    nagle := ← boolF j "nagle"
    congestion := ← withField j "congestion" decodeCongestion
    timestampsEnabled := ts.isSome
    lastRemoteTsval := ← withField j "last_remote_tsval" u32 }
  -- smoltcp has no `sndMax`: it takes an ACK for anything queued (#85).
  -- Where the RTT estimator records that sending has got past SND.UNA, it
  -- says how far, which is where an ACK alone goes (#98). Otherwise a
  -- recorded state is taken to have sent all of it, so that the ACKs
  -- smoltcp takes there are taken. But for our FIN: the estimator says
  -- whether it has gone, which decides whether it may go past the peer's
  -- window (#130). And but for the SYN,ACK of a passive open: before it goes no
  -- ACK has, and sending is still at the ISS.
  let (sentSyn, wantsFin) := TCP.Socket.sentFlags socket.state
  let sentFin := wantsFin && socket.rtte.maxSeqSent.all
    (SeqNum.sgt · (socket.localSeqNo.add socket.txBuffer.len))
  let sentSyn := sentSyn && !(socket.state == .synReceived && socket.listenEndpoint.port != 0 &&
    socket.remoteLastAck.isNone && socket.rtte.maxSeqSent.isNone &&
    socket.remoteLastSeq == socket.localSeqNo)
  let queuedEnd := socket.localSeqNo.add
    (socket.txBuffer.len + (if sentSyn then 1 else 0) + (if sentFin then 1 else 0))
  let sentEnd := (socket.rtte.maxSeqSent.filter fun m =>
    SeqNum.sgt m socket.localSeqNo && SeqNum.sle m queuedEnd).getD queuedEnd
  let socket := { socket with
    advertisedEdge := (socket.remoteLastAck.getD ⟨0⟩).add
      (socket.remoteLastWin.toNat <<< socket.remoteWinShift.toNat)
    sndMax := sentEnd
    -- Nor SND.WL1 and SND.WL2 (#86). A recorded state is taken to have last
    -- taken the window from a segment older than any in its receive window,
    -- so that the next segment's window is taken, as smoltcp takes it.
    sndWl1 := socket.remoteSeqNo.add (2 ^ 32 - 2 ^ 30)
    sndWl2 := socket.localSeqNo
    -- Nor MAX.SND.WND (#99): the window it holds is the largest known.
    maxSndWnd := socket.remoteWinLen }
  let addresses ← (← arrF j "interface_addresses").toList.mapM fun a => do parseCidr (← a.getStr?)
  pure { socket, now, ipMtu := cx.ipMtu, addresses, isn := cx.initialSeqNo,
         tsval := ts.getD tsval }

/-! ## Encoding -/

def opt {α : Type} (o : Option α) (f : α → Json) : Json := o.elim Json.null f
def jInstant (t : Instant) : Json := t.micros.toNat
def jDuration (d : Duration) : Json := d.micros.toNat
def jSeq (s : SeqNum) : Json := s.val.toNat
def jUsize (n : Nat) : Json := if n == usizeMax then "max" else n
def renderEndpoint (e : Endpoint) : String := s!"{renderAddr e.addr}:{e.port}"

def stateName : TCP.State → String
  | .closed => "closed"
  | .listen => "listen"
  | .synSent => "syn_sent"
  | .synReceived => "syn_received"
  | .established => "established"
  | .finWait1 => "fin_wait_1"
  | .finWait2 => "fin_wait_2"
  | .closeWait => "close_wait"
  | .closing => "closing"
  | .lastAck => "last_ack"
  | .timeWait => "time_wait"

def encodeTimer : Timer → Json
  | .idle when => Json.mkObj [("kind", "idle"), ("keep_alive_at", opt when jInstant)]
  | .retransmit t => Json.mkObj [("kind", "retransmit"), ("expires_at", jInstant t)]
  | .fastRetransmit => Json.mkObj [("kind", "fast_retransmit")]
  | .zeroWindowProbe t d =>
    Json.mkObj [("kind", "zero_window_probe"), ("expires_at", jInstant t), ("delay", jDuration d)]
  | .close t => Json.mkObj [("kind", "close"), ("expires_at", jInstant t)]

def encodeRtte (r : RttEstimator) : Json :=
  Json.mkObj [("have_measurement", r.haveMeasurement), ("srtt", r.srtt.toNat),
    ("rttvar", r.rttvar.toNat), ("rto", r.rto.toNat),
    ("sample", opt r.timestamp fun (t, s) => Json.mkObj [("at", jInstant t), ("seq", jSeq s)]),
    ("max_seq_sent", opt r.maxSeqSent jSeq), ("rto_count", r.rtoCount.toNat)]

def encodeRing (b : RingBuffer) : Json :=
  Json.mkObj [("capacity", b.capacity), ("read_at", b.readAt), ("data", encodeHex b.contents)]

def encodeCongestion : Congestion → Json
  | .none => Json.mkObj [("kind", "none")]
  | .reno r => Json.mkObj [("kind", "reno"), ("cwnd", jUsize r.cwnd), ("mss", jUsize r.mss),
      ("ssthresh", jUsize r.ssthresh), ("rwnd", jUsize r.rwnd),
      ("in_fast_recovery", r.inFastRecovery), ("in_rto_recovery", r.inRtoRecovery)]

def encodeAckDelayTimer : AckDelayTimer → Json
  | .idle => Json.mkObj [("kind", "idle")]
  | .waiting t => Json.mkObj [("kind", "waiting"), ("at", jInstant t)]
  | .immediate => Json.mkObj [("kind", "immediate")]

def encodePollAt : PollAt → Json
  | .now => Json.mkObj [("kind", "now")]
  | .time t => Json.mkObj [("kind", "time"), ("at", jInstant t)]
  | .ingress => Json.mkObj [("kind", "ingress")]

def encodeEngine (e : Engine) : Vectors.State :=
  let s := e.socket
  let observed := Json.mkObj [
    ("poll_at", encodePollAt (s.pollAt e.context)), ("is_open", s.isOpen),
    ("is_listening", s.isListening), ("is_active", s.isActive), ("may_send", s.maySend),
    ("may_recv", s.mayRecv), ("can_send", s.canSend), ("can_recv", s.canRecv),
    ("send_queue", s.sendQueue), ("recv_queue", s.recvQueue),
    ("timestamp_enabled", s.timestampEnabled)]
  Json.mkObj [
    ("state", stateName s.state), ("timer", encodeTimer s.timer), ("rtte", encodeRtte s.rtte),
    ("assembler", Json.arr (s.assembler.ranges.toArray.map fun (l, r) => Json.arr #[l, r])),
    ("rx_buffer", encodeRing s.rxBuffer), ("rx_fin_received", s.rxFinReceived),
    ("tx_buffer", encodeRing s.txBuffer), ("timeout", opt s.timeout jDuration),
    ("keep_alive", opt s.keepAlive jDuration), ("hop_limit", opt s.hopLimit (·.toNat)),
    ("listen_endpoint", Json.mkObj [("addr", opt s.listenEndpoint.addr fun a => renderAddr a),
      ("port", s.listenEndpoint.port.toNat)]),
    ("tuple", opt s.tuple fun t => Json.mkObj [("local", renderEndpoint t.localEp),
      ("remote", renderEndpoint t.remoteEp)]),
    ("local_seq_no", jSeq s.localSeqNo), ("remote_seq_no", jSeq s.remoteSeqNo),
    ("remote_last_seq", jSeq s.remoteLastSeq), ("remote_last_ack", opt s.remoteLastAck jSeq),
    ("remote_last_win", s.remoteLastWin.toNat), ("remote_win_shift", s.remoteWinShift.toNat),
    ("remote_win_len", s.remoteWinLen), ("remote_win_scale", opt s.remoteWinScale (·.toNat)),
    ("remote_has_sack", s.remoteHasSack), ("remote_mss", s.remoteMss),
    ("remote_last_ts", opt s.remoteLastTs jInstant),
    ("local_rx_last_seq", opt s.localRxLastSeq jSeq),
    ("local_rx_last_ack", opt s.localRxLastAck jSeq),
    ("local_rx_dup_acks", s.localRxDupAcks.toNat),
    ("pending_fast_retransmit", s.pendingFastRetransmit),
    ("ack_delay", opt s.ackDelay jDuration), ("ack_delay_timer", encodeAckDelayTimer s.ackDelayTimer),
    ("challenge_ack_timer", jInstant s.challengeAckTimer), ("nagle", s.nagle),
    ("congestion", encodeCongestion s.congestion),
    ("tsval", if s.timestampsEnabled then (e.tsval.toNat : Json) else Json.null),
    ("last_remote_tsval", s.lastRemoteTsval.toNat),
    ("interface_addresses", Json.arr (e.addresses.toArray.map fun c =>
      Json.str s!"{renderAddr c.address}/{c.prefixLen}")),
    ("observed", observed)]

/-! ## Calls -/

def ok (j : Json) : Json := Json.mkObj [("ok", j)]
def err (name : String) : Json := Json.mkObj [("error", name)]

def listenErrorName : ListenError → String
  | .invalidState => "invalid_state"
  | .unaddressable => "unaddressable"

def connectErrorName : ConnectError → String
  | .invalidState => "invalid_state"
  | .unaddressable => "unaddressable"

def recvErrorName : RecvError → String
  | .invalidState => "invalid_state"
  | .finished => "finished"

def closeErrorName : CloseError → String
  | .invalidState => "invalid_state"
  | .closing => "closing"

def abortErrorName : AbortError → String
  | .invalidState => "invalid_state"

/-- Answer a call by smoltcp's name, as the recorder encodes its result. -/
def call (e : Engine) (name : String) (args : Json) : Except String (Engine × Json) := do
  let s := e.socket
  let with_ (s : TCP.Socket) : Engine := { e with socket := s }
  let unit (s : TCP.Socket) : Except String (Engine × Json) := pure (with_ s, Json.null)
  match name with
  | "accepts" =>
    let src ← parseAddr (← strF args "src_addr")
    let dst ← parseAddr (← strF args "dst_addr")
    pure (e, Json.bool (s.accepts src dst (← withField args "segment" decodeSegment)))
  | "poll_at" => pure (e, encodePollAt (s.pollAt e.context))
  | "send_slice" =>
    match s.sendSlice (← decodeHex (← strF args "data")) with
    | .ok (s, n) => pure (with_ s, ok n)
    | .error .invalidState => pure (e, err "invalid_state")
  | "recv" =>
    -- A failed `recv` never runs the test's closure, so records no length.
    let len := (natF args "len").toOption.getD 0
    match s.recv fun offered => (len, (offered.size, offered.extract 0 len)) with
    | .ok (s, (offered, data)) =>
      pure (with_ s, ok (Json.mkObj [("offered", offered), ("data", encodeHex data)]))
    | .error er => pure (e, err (recvErrorName er))
  | "recv_slice" =>
    match s.recvSlice (← natF args "len") with
    | .ok (s, data) => pure (with_ s, ok (encodeHex data))
    | .error er => pure (e, err (recvErrorName er))
  | "peek_slice" =>
    match s.peekSlice (← natF args "len") with
    | .ok data => pure (e, ok (encodeHex data))
    | .error er => pure (e, err (recvErrorName er))
  | "listen" =>
    match s.listen (← withField args "local" decodeListenEndpoint) with
    | .ok s => pure (with_ s, ok Json.null)
    | .error er => pure (e, err (listenErrorName er))
  | "connect" =>
    let remote ← parseEndpoint (← strF args "remote")
    match s.connect e.context remote (← withField args "local" decodeListenEndpoint) with
    | .ok s => pure (with_ s, ok Json.null)
    | .error er => pure (e, err (connectErrorName er))
  -- smoltcp's `close` answers nothing; smollet's answers RFC 9293's error,
  -- and changes nothing then (#102).
  | "close" =>
    match s.closeErrorCheck with
    | .ok () => unit s.close
    | .error er => pure (e, err (closeErrorName er))
  -- As for `close`: an error in CLOSED (#105).
  | "abort" =>
    match s.abortErrorCheck with
    | .ok () => unit s.abort
    | .error er => pure (e, err (abortErrorName er))
  | "reset" => unit s.reset
  | "set_timeout" => unit (s.setTimeout (← optField args "timeout" duration))
  | "set_ack_delay" => unit (s.setAckDelay (← optField args "delay" duration))
  | "set_nagle_enabled" => unit (s.setNagleEnabled (← boolF args "enabled"))
  | "set_keep_alive" => unit (s.setKeepAlive (← optField args "interval" duration))
  | "set_hop_limit" => unit (s.setHopLimit (← optField args "hop_limit" u8))
  | "set_congestion_control" =>
    match ← strF args "control" with
    | "none" => unit (s.setCongestionControl .none)
    | "reno" => unit (s.setCongestionControl .reno)
    | c => throw s!"unknown congestion control {c}"
  | "set_tsval_generator" =>
    let ts ← optField args "tsval" u32
    pure ({ e with socket := s.setTimestamps ts.isSome, tsval := ts.getD e.tsval }, Json.null)
  | _ => throw s!"unknown call {name}"

/-! ## The subject -/

/-- Fields whose recorded value cannot replace the engine's own: the vectors
record only the queued part of the receive buffer. A `set` that does not name
them keeps the engine's. -/
def keptUnlessSet : List String := ["rx_buffer", "tx_buffer", "assembler"]

def subject (cx : Vectors.Context) (fields : List String) : Subject Engine :=
  { name := "engine"
    compared := fields
    init := fun _ initial => decodeEngine cx ⟨0⟩ 0 initial
    set := fun e changed => do
      let e' ← decodeEngine cx e.now e.tsval ((encodeEngine e).mergeObj changed)
      let socket := e'.socket
      let keep (k : String) : Bool := (changed.getObjVal? k).toOption.isNone
      let socket := if keep "rx_buffer" then { socket with rxBuffer := e.socket.rxBuffer } else socket
      let socket := if keep "tx_buffer" then { socket with txBuffer := e.socket.txBuffer } else socket
      let socket := if keep "assembler" then { socket with assembler := e.socket.assembler } else socket
      -- smoltcp has no field for the edge: a `set` of what it works the edge
      -- out from sets it, as in smoltcp, and any other keeps the engine's.
      let socket :=
        if ["remote_last_ack", "remote_last_win", "remote_win_shift"].all keep then
          { socket with advertisedEdge := e.socket.advertisedEdge }
        else socket
      pure { e' with socket }
    input := fun e time src dst seg =>
      let e := { e with now := ⟨time⟩ }
      -- The harness asserts `accepts` first; answering the segment itself
      -- makes a refusal a mismatch.
      if !e.socket.accepts src dst seg then (e, some seg)
      else
        let (s, reply) := e.socket.process e.context src dst seg
        ({ e with socket := s }, reply.map (·.segment))
    dispatch := fun e time =>
      let e := { e with now := ⟨time⟩ }
      let (s, out) := e.socket.dispatch e.context
      ({ e with socket := s }, match out with
        | some p => .segment p.segment p.hopLimit
        | none => .nothing)
    call := fun e time name args =>
      let e := { e with now := ⟨time⟩ }
      match call e name args with
      | .ok r => r
      | .error msg => (e, Json.str s!"error: {msg}")
    snapshot := encodeEngine }

/-! ## The suite -/

/-- The time a socket is at before step `i`: that of the last input or
dispatch before it, or 0. -/
def timeBefore (steps : Array Step) (i : Nat) : UInt64 := Id.run do
  let mut t : UInt64 := 0
  for h : j in [0:i] do
    if h' : j < steps.size then
      match steps[j].action with
      | .input time .. | .dispatch time .. => t := time
      | _ => pure ()
  return t

/-- The state before each step, and after the last. -/
def statesOf (s : Vectors.Socket) : Array Vectors.State := Id.run do
  let mut out := #[s.initial]
  let mut st := s.initial
  for step in s.steps do
    st := st.mergeObj step.state
    out := out.push st
  return out

def holdsOutOfOrder (st : Vectors.State) : Bool :=
  match st.getObjVal? "assembler" with
  | .ok (.arr a) => !a.isEmpty
  | _ => false

structure Tally where
  passed : Nat := 0
  skipped : Nat := 0
  failed : Array String := #[]

/-- Check every recorded state round-trips through the engine. -/
def checkStates (cx : Vectors.Context) (name : String) (s : Vectors.Socket) (t : Tally) : Tally :=
  (statesOf s).foldl (init := t) fun t st =>
    match decodeEngine cx ⟨0⟩ 0 st with
    | .error e => { t with failed := t.failed.push s!"{name}: decode: {e}" }
    | .ok e =>
      let back := encodeEngine e
      match compareState none (fieldNames st) st back with
      | .ok () => { t with passed := t.passed + 1 }
      | .error m => { t with failed := t.failed.push s!"{name}: {m.render}" }

/-- Check each step from the state recorded before it. -/
def checkSteps (cx : Vectors.Context) (name : String) (s : Vectors.Socket) (t : Tally) : Tally :=
  Id.run do
  let states := statesOf s
  let fields := fieldNames s.initial
  let mut t := t
  for h : i in [0:s.steps.size] do
    let step := s.steps[i]
    let before := states.getD i Json.null
    if holdsOutOfOrder before then
      t := { t with skipped := t.skipped + 1 }
      continue
    let one : Vectors.Socket := { index := s.index, initial := before, steps := #[step] }
    let subj := { subject cx fields with
      init := fun _ st => decodeEngine cx ⟨timeBefore s.steps i⟩ 0 st }
    match replay subj cx one with
    | .ok () => t := { t with passed := t.passed + 1 }
    | .error m =>
      t := { t with failed := t.failed.push s!"{name} step {i} ({step.action.op}): {m.render}" }
  return t

def report (label : String) (t : Tally) (limit : Nat := 40) : TestM Unit := do
  for f in t.failed.toList.take limit do check label false f
  if t.failed.size > limit then
    check label false s!"... and {t.failed.size - limit} more"
  check s!"{label}: {t.passed} pass{if t.skipped > 0 then s!", {t.skipped} skipped" else ""}"
    t.failed.isEmpty

/-- Out-of-window data is ACKed even while challenge ACKs are rate-limited,
and so is a FIN carrying data, but not a SYN. No vector reaches this. -/
def challengeAckExemption : TestM Unit := do
  let a : IPv4Addr := ⟨#v[192, 168, 1, 1]⟩
  let b : IPv4Addr := ⟨#v[192, 168, 1, 2]⟩
  let armed : Instant := ⟨5000000⟩
  let s : TCP.Socket := { Socket.new 64 64 with
    state := .established
    tuple := some { localEp := { addr := a, port := 80 }, remoteEp := { addr := b, port := 49500 } }
    localSeqNo := ⟨500⟩, remoteLastSeq := ⟨500⟩, sndMax := ⟨500⟩, remoteSeqNo := ⟨100⟩
    remoteLastAck := some ⟨100⟩, remoteLastWin := 64, advertisedEdge := ⟨164⟩,
    challengeAckTimer := armed }
  let cx : TCP.Context := { now := ⟨1000000⟩, addresses := [{ address := a, prefixLen := 24 }],
                            isn := ⟨10000⟩ }
  let seg (control : Control) : TcpRepr :=
    { srcPort := 49500, dstPort := 80, control, seqNumber := ⟨1000⟩, ackNumber := some ⟨500⟩,
      windowLen := 64, windowScale := none, maxSegSize := none, sackPermitted := false,
      sackRanges := [], timestamp := none, payload := ⟨#[1, 2, 3]⟩ }
  for (c, name) in [(Control.none, "data"), (.psh, "PSH"), (.fin, "FIN")] do
    let (s', reply) := s.process cx b a (seg c)
    check s!"out-of-window {name} is ACKed despite the rate limit"
      (reply.map (·.segment.ackNumber) == some (some ⟨100⟩) && s'.challengeAckTimer == armed)
  let (s', reply) := s.process cx b a (seg .syn)
  check "out-of-window SYN is rate-limited" (reply.isNone && s'.challengeAckTimer == armed)

/-- Check that a departure names a step of `recorded`, and that the step
as recorded fails from the state before it in `taken`, the socket as smollet
takes it: otherwise smollet now does as smoltcp there, and the entry should
go. -/
def checkDeparture (cx : Vectors.Context) (recorded taken : Vectors.Socket)
    (d : Departures.Departure) (t : Tally) : Tally :=
  let name := s!"{d.test}#{d.socket} step {d.step} (#{d.issue})"
  match recorded.steps[d.step]? with
  | none => { t with failed := t.failed.push s!"{name}: no such step" }
  | some step =>
    let one : Vectors.Socket :=
      { index := recorded.index, initial := (statesOf taken).getD d.step Json.null,
        steps := #[step] }
    let subj := { subject cx (fieldNames recorded.initial) with
      init := fun _ st => decodeEngine cx ⟨timeBefore recorded.steps d.step⟩ 0 st }
    match replay subj cx one with
    | .ok () => { t with failed := t.failed.push s!"{name}: the engine now does as recorded" }
    | .error _ => { t with passed := t.passed + 1 }

/-- Check one feature set's vectors. -/
def checkSet (set : FeatureSet) : TestM Unit := do
  let mut states : Tally := {}
  let mut steps : Tally := {}
  let mut replays : Tally := {}
  let mut departures : Tally := {}
  let tests := (← loadIndex set).tests.filter (·.vector) |>.map (·.test)
  for d in Departures.departures.filter (·.set == set.name) do
    unless tests.contains d.test do
      departures := { departures with failed := departures.failed.push s!"{d.test}: no such vector" }
  for test in tests do
    let v ← loadVector set test
    for recorded in v.sockets do
      let s := Departures.apply set.name test recorded
      for d in Departures.of set.name test recorded.index do
        departures := checkDeparture v.context recorded s d departures
      let name := s!"{test}#{s.index}"
      states := checkStates v.context name s states
      steps := checkSteps v.context name s steps
      -- Every recorded field is compared, and the engine encodes no other.
      let fields := fieldNames s.initial
      match decodeEngine v.context ⟨0⟩ 0 s.initial with
      | .ok e =>
        unless fieldNames (encodeEngine e) == fields do
          replays := { replays with failed := replays.failed.push s!"{name}: fields differ" }
      | .error _ => pure ()
      match replay (subject v.context fields) v.context s with
      | .ok () => replays := { replays with passed := replays.passed + 1 }
      | .error m => replays := { replays with failed := replays.failed.push s!"{name}: {m.render}" }
  report s!"{set.name}: recorded states round-trip" states
  report s!"{set.name}: steps from recorded states" steps
  report s!"{set.name}: whole replays" replays
  report s!"{set.name}: departures still needed" departures

def suite : TestM Unit := do
  challengeAckExemption
  for set in featureSets do checkSet set

end Smollet.Tests.Engine
