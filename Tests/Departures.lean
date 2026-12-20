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
merged over the recording's, and what it sends there if that differs. The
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
  otherwise, merged over the recording's. -/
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

/-- Every departure, in both vector sets where both show it. -/
def departures : List Departure :=
  featureSets.map fun set =>
    { set := set.name, test := "test_syn_received_close", socket := 0, step := 1, issue := 35,
      instead := "close stays in SYN-RECEIVED until our SYN is acknowledged, rather than \
        moving to FIN-WAIT-1",
      state := Json.mkObj [("state", "syn_received"), ("observed", closeQueuedObserved)] }

/-- The departures in one vector socket. -/
def of (set test : String) (socket : Nat) : List Departure :=
  departures.filter fun d => d.set == set && d.test == test && d.socket == socket

/-- A socket's steps as smollet takes them. -/
def apply (set test : String) (s : Socket) : Socket :=
  (of set test s.index).foldl (init := s) fun s d =>
    { s with steps := s.steps.modify d.step fun step =>
        { action := d.action.getD step.action, state := step.state.mergeObj d.state } }

end Smollet.Tests.Departures
