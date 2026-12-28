import Tests.Vectors

/-!
# Departures from smoltcp

The vector steps smollet takes differently from smoltcp on purpose, because
an RFC asks it to (ADR 0013). This is the one list of them. The engine
replay (`Tests/Engine.lean`) checks a listed step against its entry rather
than against the recording, and fails an entry whose step, as recorded,
the engine now reproduces, so the list holds every departure and nothing
else.

An entry gives what smollet holds after the step, as recorded state fields
merged over the recording's object by object, and what it sends there if
that differs. The
fields are smoltcp's: state smollet keeps that smoltcp has no field for,
such as `Socket.closeQueued`, is not recorded, so a step from a departure's
state is checked only in the whole replay, where the engine's state carries
over.
-/

namespace Smollet.Tests.Departures

open Lean (Json)
open Smollet.Tests.Vectors

/-- A vector step smollet takes differently from smoltcp. -/
structure Departure where
  /-- The vector set, as `FeatureSet.name` gives it. -/
  set : String
  /-- The vector, by its test's name. -/
  test : String
  socket : Nat
  step : Nat
  /-- The issue that records the RFC's text and smoltcp's behaviour. -/
  issue : Nat
  /-- What smollet does there instead. -/
  instead : String
  /-- Fields of the recorded state after the step that smollet holds
  otherwise, merged over the recording's object by object (`mergeDeep`). -/
  state : Json
  /-- The step as smollet takes it, if what it sends differs. -/
  action : Option Action := none

/-- What every socket observes after `close` in SYN-RECEIVED, with the
close queued: as in SYN-RECEIVED, nothing yet to receive. -/
private def closeQueuedObserved : Json := Json.mkObj [
  ("poll_at", Json.mkObj [("kind", "now")]),
  ("is_open", true), ("is_listening", false), ("is_active", true),
  ("may_send", false), ("may_recv", false), ("can_send", false), ("can_recv", false),
  ("send_queue", (0 : Nat)), ("recv_queue", (0 : Nat)), ("timestamp_enabled", false)]

/-- What a socket with nothing queued observes in ESTABLISHED, once the peer
has been heard from. -/
private def establishedObserved : Json := Json.mkObj [
  ("poll_at", Json.mkObj [("kind", "ingress")]),
  ("is_open", true), ("is_listening", false), ("is_active", true),
  ("may_send", true), ("may_recv", true), ("can_send", true), ("can_recv", false),
  ("send_queue", (0 : Nat)), ("recv_queue", (0 : Nat)), ("timestamp_enabled", false)]

/-- The steps that enter TIME-WAIT, or restart it, and the steps after them
that report `poll_at` at the close timer's expiry: by test (socket 0) and
step, with the instant TIME-WAIT began, in microseconds, and whether the
step records the timer, or `poll_at`, or both. smoltcp's close timer runs
10 s (`CLOSE_DELAY`); smollet's runs 2×MSL, 240 s (#89). TIME-WAIT
states a test writes directly keep the timer the test gave them. -/
private def timeWaitSteps : List (String × Nat × Nat × Bool × Bool) := [
  ("test_closing_ack_fin", 3, 1000000, true, true),
  ("test_fin_wait_2_fin", 1, 1000000, true, false),
  ("test_local_close", 5, 0, true, false),
  ("test_local_close", 6, 0, false, true),
  ("test_mutual_close_with_data_1", 5, 0, true, false),
  ("test_mutual_close_with_data_2", 6, 0, true, false),
  ("test_mutual_close_with_data_2", 7, 0, false, true),
  ("test_rx_close_fin_in_fin_wait_2", 1, 0, true, false),
  ("test_simultaneous_close", 7, 0, true, true),
  ("test_simultaneous_close_combined_fin_ack", 4, 0, true, false),
  ("test_simultaneous_close_combined_fin_ack", 5, 0, false, true),
  ("test_simultaneous_close_raced", 5, 0, true, true),
  ("test_simultaneous_close_raced_with_data", 6, 0, true, true),
  ("test_time_wait_no_window_update", 1, 0, true, false),
  ("test_time_wait_no_window_update", 2, 0, false, true),
  ("test_time_wait_no_window_update", 3, 0, false, true),
  ("test_time_wait_retransmit", 3, 5000000, true, true)]

/-- The steps that close a socket where CLOSE changes nothing, and the
error RFC 9293 §3.10.4 answers there, where smoltcp's `close` answers
nothing (#102). -/
private def closeErrors : List (String × Nat × String) := [
  ("test_closed_close", 0, "invalid_state"),
  ("test_syn_sent_close", 0, "invalid_state"),
  ("test_closing_close", 1, "closing"),
  ("test_last_ack_close", 1, "closing"),
  ("test_time_wait_close", 1, "closing")]

/-- Every departure, in both vector sets where both show it. -/
def departures : List Departure :=
  featureSets.flatMap fun set =>
    { set := set.name, test := "test_syn_received_close", socket := 0, step := 1, issue := 35,
      instead := "close stays in SYN-RECEIVED until our SYN is acknowledged, rather than \
        moving to FIN-WAIT-1",
      state := Json.mkObj [("state", "syn_received"), ("observed", closeQueuedObserved)] } ::
    (timeWaitSteps.map fun (test, step, start, timer, pollAt) =>
      let expiry := start + 240000000
      { set := set.name, test, socket := 0, step, issue := 89,
        instead := "TIME-WAIT lasts 2×MSL, 240 s, rather than smoltcp's 10 s",
        state := Json.mkObj (
          (if timer then [("timer", Json.mkObj [("kind", "close"), ("expires_at", expiry)])]
            else []) ++
          (if pollAt then
            [("observed", Json.mkObj [("poll_at", Json.mkObj [("kind", "time"), ("at", expiry)])])]
            else [])) }) ++
    (closeErrors.map fun (test, step, error) =>
      { set := set.name, test, socket := 0, step, issue := 102,
        instead := s!"close answers RFC 9293's error, {error}, rather than nothing",
        state := Json.mkObj [],
        action := some (.call 0 "close" (Json.mkObj []) (Json.mkObj [("error", error)])) }) ++
    [{ set := set.name, test := "test_listen_twice", socket := 0, step := 1, issue := 103,
       instead := "listen in LISTEN answers invalid_state, rather than ok",
       state := Json.mkObj [],
       action := some (.call 0 "listen"
         (Json.mkObj [("local", Json.mkObj [("addr", Json.null), ("port", (80 : Nat))])])
         (Json.mkObj [("error", "invalid_state")])) },
     { set := set.name, test := "test_established_bad_ack", socket := 0, step := 1, issue := 99,
       instead := "a segment with an ACK below SND.UNA is processed without it, rather than \
         dropped",
       state := Json.mkObj [("local_rx_last_seq", (4294957296 : Nat)),
         ("remote_last_ts", (0 : Nat)),
         ("observed", establishedObserved)] },
     { set := set.name, test := "test_fin_wait_1_retransmit_reset_after_ack", socket := 0,
       step := 9, issue := 130,
       instead := "the last six bytes fill the peer's window, so our FIN waits rather than \
         going past it",
       state := Json.mkObj [("remote_last_seq", (10019 : Nat)),
         ("rtte", Json.mkObj [("sample", Json.mkObj [("seq", (10019 : Nat))]),
           ("max_seq_sent", (10019 : Nat))])],
       action := some (.dispatch 1020000 (.segment
         { srcPort := 80, dstPort := 49500, control := .psh, seqNumber := ⟨10013⟩,
           ackNumber := some ⟨4294957296⟩, windowLen := 64, payload := "ABCDEF".toUTF8 } 64)
         true) }] ++
    (["test_last_ack_ack_not_of_fin", "test_last_ack_duplicate_ack_challenge_ack"].map fun test =>
      { set := set.name, test, socket := 0, step := 3, issue := 113,
        instead := "an ACK of nothing new in LAST-ACK is taken as well as answered",
        state := Json.mkObj [("local_rx_last_ack", (10001 : Nat))] }) ++
    ([("test_fast_retransmit_duplicate_detection_with_data", "text"),
      ("test_fast_retransmit_duplicate_detection_with_window_update", "a window update"),
      ("test_fast_retransmit_zero_window", "an ACK that closes the window")].map
      fun (test, what) =>
      { set := set.name, test, socket := 0, step := 6, issue := 161,
        instead := s!"{what} that repeats the last ACK leaves the count of duplicate ACKs alone",
        state := Json.mkObj [("local_rx_dup_acks", (2 : Nat))] }) ++
    [{ set := set.name, test := "test_time_wait_retransmit", socket := 0, step := 3, issue := 171,
       instead := "the ACK of the peer's FIN sent again leaves the limit on challenge ACKs alone",
       state := Json.mkObj [("challenge_ack_timer", (0 : Nat))] }]

/-- The departures in one vector socket. -/
def of (set test : String) (socket : Nat) : List Departure :=
  departures.filter fun d => d.set == set && d.test == test && d.socket == socket

/-- `b` merged over `a`, object by object: a field that is an object in
both is merged in turn, so an entry can give one field of `observed`. -/
partial def mergeDeep (a b : Json) : Json :=
  match a, b with
  | .obj ka, .obj kb =>
    .obj <| kb.foldl (init := ka) fun acc k v =>
      acc.insert k (match ka.get? k with
        | some old => mergeDeep old v
        | none => v)
  | _, _ => b

/-- A socket's steps as smollet takes them. -/
def apply (set test : String) (s : Socket) : Socket :=
  (of set test s.index).foldl (init := s) fun s d =>
    { s with steps := s.steps.modify d.step fun step =>
        { action := d.action.getD step.action, state := mergeDeep step.state d.state } }

end Smollet.Tests.Departures
