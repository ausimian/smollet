import Smollet
import Tests.Harness

/-!
# RTT estimator, timer and congestion control

smoltcp 0.14.0's `test_rtt_estimator` and `test_timer_retransmit` (from the
socket tests, which build no socket and so have no vector), and the unit
tests of `congestion::reno`. Reno's hooks here take no time or RTT, which
Reno ignores, so the tests leave them out too.
-/

namespace Smollet.Tests.Congestion

open Smollet Smollet.TCP

def rtt : TestM Unit := do
  -- test_rtt_estimator
  let rtos := [6000, 5000, 4252, 3692, 3272, 2956, 2720, 2540, 2408, 2308, 2232, 2176, 2132,
    2100, 2076, 2060, 2048, 2036, 2028, 2024, 2020, 2016, 2012, 2012]
  let mut r : RttEstimator := {}
  let mut seen := #[]
  for _ in rtos do
    r := r.sample 2000
    seen := seen.push r.retransmissionTimeout.totalMillis.toNat
  checkEq "rtt_estimator" seen.toList rtos
  -- smoltcp's `Instant - Instant` is an absolute difference, so an ACK that
  -- arrives "before" the segment was sent still samples a positive RTT.
  let late := (({} : RttEstimator).onSend (.ofMillis 500) ⟨100⟩).onAck (.ofMillis 200) ⟨100⟩
  checkEq "an ACK from the past samples the absolute difference" (late.haveMeasurement, late.srtt)
    (true, 300)
  -- `>` on sequence numbers is `sgt`, so the antipode is not newer.
  let sent := ({} : RttEstimator).onSend (.ofMillis 0) ⟨0⟩
  checkEq "on_send: the antipode is not new" (sent.onSend (.ofMillis 1) ⟨0x80000000⟩).maxSeqSent
    (some ⟨0⟩)
  -- Three timeouts forget the measurements.
  let backedOff := (({} : RttEstimator).sample 100).onRto.onRto.onRto
  checkEq "on_rto: three forget" (backedOff.haveMeasurement, backedOff.rtoCount, backedOff.rto)
    (false, 0, 8000)

def timer : TestM Unit := do
  -- test_timer_retransmit
  let rto := Duration.ofMillis 100
  let r := Timer.new
  check "timer: idle does not retransmit" !(r.shouldRetransmit (.ofMillis 1000))
  let r := r.setForRetransmit (.ofMillis 1000) rto
  check "timer: not at 1000" !(r.shouldRetransmit (.ofMillis 1000))
  check "timer: not at 1050" !(r.shouldRetransmit (.ofMillis 1050))
  check "timer: at 1101" (r.shouldRetransmit (.ofMillis 1101))
  let r := r.setForRetransmit (.ofMillis 1101) rto
  check "timer: not at 1101" !(r.shouldRetransmit (.ofMillis 1101))
  check "timer: not at 1150" !(r.shouldRetransmit (.ofMillis 1150))
  check "timer: not at 1200" !(r.shouldRetransmit (.ofMillis 1200))
  check "timer: at 1301" (r.shouldRetransmit (.ofMillis 1301))
  let r := Timer.setForIdle (.ofMillis 1301) none
  check "timer: idle again" !(r.shouldRetransmit (.ofMillis 1350))
  -- Closing is sticky against retransmission.
  checkEq "timer: close ignores retransmit"
    ((Timer.setForClose (.ofMillis 0)).setForRetransmit (.ofMillis 5) rto)
    (Timer.setForClose (.ofMillis 0))
  -- Zero-window probes back off to 60 s.
  let z := (List.range 12).foldl (fun t _ => t.rewindZeroWindowProbe (.ofMillis 0))
    (Timer.setForZeroWindowProbe (.ofMillis 0) (.ofMillis 1000))
  checkEq "timer: zero-window probe backs off to 60 s" z
    (.zeroWindowProbe (.ofMillis 60000) (.ofMillis 60000))
  checkEq "poll_at: earliest" (PollAt.min (.time (.ofMillis 5)) .ingress) (.time (.ofMillis 5))

def mss : Nat := 1024

/-- The tests' `ack`: `len` bytes ACKed. -/
def ack (r : Reno) (len : Nat) : Reno := r.onAck len

def congestionAvoidanceWorks : TestM Unit := do
  -- congestion_avoidance_works
  let mut r : Reno := { ({} : Reno).setMss mss with cwnd := mss * 32, ssthresh := mss * 16 }
  let mut ok := true
  for _ in [0:10] do
    let initial := r.cwnd
    r := ack r mss
    ok := ok && r.cwnd < initial + mss
  check "congestion_avoidance_works: under 1 MSS per ACK" ok
  r := ack { r with cwnd := r.rwnd - 1 } mss
  checkEq "congestion_avoidance_works: capped at rwnd" r.cwnd r.rwnd

def fastRecoveryWorks : TestM Unit := do
  -- fast_recovery_works
  let mut r : Reno := { ({} : Reno).setMss mss with cwnd := mss * 32 }
  let initial := r.cwnd
  for _ in [0:3] do r := r.onDupAck mss
  checkEq "fast_recovery_works: dup ACKs before recovery" r.cwnd initial
  let inflight := initial / 2
  r := r.onLoss inflight
  checkEq "fast_recovery_works: enter" (r.ssthresh, r.cwnd) (inflight / 2, inflight / 2 + 3 * mss)
  let initial := r.cwnd
  let mut ok := true
  for _ in [0:3] do
    for _ in [0:3] do
      let c := r.cwnd
      r := r.onDupAck mss
      ok := ok && r.cwnd == c + mss
    let (c, s) := (r.cwnd, r.ssthresh)
    r := r.onLoss c
    ok := ok && r.cwnd == c && r.ssthresh == s
  check "fast_recovery_works: inflate, no second cut" ok
  checkEq "fast_recovery_works: inflated" r.cwnd (initial + mss * 9)
  r := ack r mss
  checkEq "fast_recovery_works: exit deflates" r.cwnd r.ssthresh
  let initial := r.cwnd
  r := ack r mss
  check "fast_recovery_works: then congestion avoidance" (r.cwnd < initial + mss)

def slowStartWorks : TestM Unit := do
  -- slow_start_works
  let mut r : Reno := { ({} : Reno).setMss mss with cwnd := mss * 32, ssthresh := mss * 16 }
  let inflight := r.cwnd
  r := r.onRto inflight
  checkEq "slow_start_works: rto" (r.ssthresh, r.cwnd) (inflight / 2, mss)
  let initial := r.cwnd
  let mut ok := true
  for _ in [0:10] do
    let c := r.cwnd
    r := ack r (mss * 2)
    ok := ok && r.cwnd == c + mss
  check "slow_start_works: at most 1 MSS per ACK" (ok && r.cwnd == initial + mss * 10)
  let initial := r.cwnd
  ok := true
  for _ in [0:10] do
    let c := r.cwnd
    r := ack r (mss / 2)
    ok := ok && r.cwnd == c + mss / 2
  check "slow_start_works: bytes ACKed under 1 MSS" (ok && r.cwnd == initial + mss / 2 * 10)
  let initial := r.cwnd
  r := ack { r with ssthresh := initial + mss } mss
  checkEq "slow_start_works: reaches ssthresh" (r.cwnd, r.ssthresh) (initial + mss, initial + mss)
  let initial := r.cwnd
  r := ack r mss
  check "slow_start_works: then congestion avoidance" (r.cwnd < initial + mss)

def progressToCaViaRto : TestM Unit := do
  -- progress_to_ca_via_rto
  let mut r : Reno := ({} : Reno).setMss mss
  let initial := r.cwnd
  for _ in [0:30] do r := ack r mss
  check "progress_to_ca_via_rto: slow start" (r.cwnd == initial + mss * 30 && r.cwnd < r.ssthresh)
  let rtoCwnd := r.cwnd
  r := r.onRto rtoCwnd
  checkEq "progress_to_ca_via_rto: rto" (r.cwnd, r.ssthresh) (mss, rtoCwnd / 2)
  let mut ok := true
  for _ in [0:100] do
    if r.cwnd < r.ssthresh then
      let c := r.cwnd
      r := ack r mss
      ok := ok && r.cwnd == c + mss
  check "progress_to_ca_via_rto: slow start again" (ok && r.cwnd == r.ssthresh)
  let initial := r.cwnd
  r := ack r mss
  check "progress_to_ca_via_rto: congestion avoidance" (r.cwnd > initial && r.cwnd < initial + mss)

def progressToCaViaLoss : TestM Unit := do
  -- progress_to_ca_via_loss
  let mut r : Reno := ({} : Reno).setMss mss
  let initial := r.cwnd
  for _ in [0:30] do r := ack r mss
  check "progress_to_ca_via_loss: slow start" (r.cwnd == initial + mss * 30 && r.cwnd < r.ssthresh)
  let lossCwnd := r.cwnd
  let expected := lossCwnd / 2
  r := r.onLoss lossCwnd
  checkEq "progress_to_ca_via_loss: loss" (r.ssthresh, r.cwnd, r.inFastRecovery)
    (expected, expected + 3 * mss, true)
  let mut ok := true
  for _ in [0:9] do
    let c := r.cwnd
    r := r.onDupAck mss
    ok := ok && r.cwnd == c + mss
  check "progress_to_ca_via_loss: inflate" ok
  r := ack r mss
  checkEq "progress_to_ca_via_loss: deflate" (r.cwnd, r.inFastRecovery) (expected, false)
  let initial := r.cwnd
  r := ack r mss
  check "progress_to_ca_via_loss: congestion avoidance" (r.cwnd > initial && r.cwnd < initial + mss)

def zeroLengthAckDoesNotExitFastRecovery : TestM Unit := do
  -- zero_length_ack_does_not_exit_fast_recovery
  let r : Reno := { ({} : Reno).setMss mss with cwnd := mss * 32 }
  let r := r.onLoss r.cwnd
  let r' := ack r 0
  checkEq "zero_length_ack_does_not_exit_fast_recovery" (r'.inFastRecovery, r'.cwnd, r'.ssthresh)
    (true, r.cwnd, r.ssthresh)
  let r' := ack r' mss
  checkEq "zero_length_ack_does_not_exit_fast_recovery: new data exits"
    (r'.inFastRecovery, r'.cwnd) (false, r.ssthresh)

def zeroLengthAckDoesNotGrowWindow : TestM Unit := do
  -- zero_length_ack_does_not_grow_window
  let r : Reno := ({} : Reno).setMss mss
  checkEq "zero_length_ack_does_not_grow_window: slow start" (ack r 0).cwnd r.cwnd
  let r := { r with cwnd := mss * 32, ssthresh := mss * 16 }
  checkEq "zero_length_ack_does_not_grow_window: avoidance" (ack r 0).cwnd (mss * 32)

def repeatedRtoHoldsSsthresh : TestM Unit := do
  -- repeated_rto_holds_ssthresh
  let r : Reno := { ({} : Reno).setMss mss with cwnd := mss * 32 }
  let r := r.onRto (mss * 32)
  checkEq "repeated_rto_holds_ssthresh: first" (r.ssthresh, r.cwnd) (mss * 16, mss)
  let r := r.onRto mss
  checkEq "repeated_rto_holds_ssthresh: held" (r.ssthresh, r.cwnd) (mss * 16, mss)
  let r := (ack r mss).onRto (mss * 4)
  checkEq "repeated_rto_holds_ssthresh: after new data" r.ssthresh (mss * 2)

def renoBounds : TestM Unit := do
  -- test_reno
  let remoteWindow := 64 * 1024
  let mut ok := true
  for i in [0:10] do
    for j in [0:9] do
      let mut r : Reno := ({} : Reno).setMss 1480
      r := r.setRemoteWindow remoteWindow
      r := r.onAck 4096
      let n := i ^ (j + 1)
      r := if i % 2 == 0 then r.onRto r.cwnd else r.onLoss r.cwnd
      r := r.onAck n
      ok := ok && r.cwnd ≥ r.mss && r.cwnd ≤ remoteWindow
  check "reno: window between MSS and the remote window" ok

def renoMinCwnd : TestM Unit := do
  -- reno_min_cwnd
  let mut r : Reno := ({} : Reno).setRemoteWindow (64 * 1024)
  let mut ok := true
  for _ in [0:100] do
    r := r.onRto r.cwnd
    ok := ok && r.cwnd ≥ r.mss
  check "reno_min_cwnd" ok

def renoSetRwnd : TestM Unit := do
  -- reno_set_rwnd (smoltcp only prints the result)
  checkEq "reno_set_rwnd" (({} : Reno).setRemoteWindow (64 * 1024 * 1024)).rwnd (64 * 1024 * 1024)

def reno : TestM Unit := do
  congestionAvoidanceWorks
  fastRecoveryWorks
  slowStartWorks
  progressToCaViaRto
  progressToCaViaLoss
  zeroLengthAckDoesNotExitFastRecovery
  zeroLengthAckDoesNotGrowWindow
  repeatedRtoHoldsSsthresh
  renoBounds
  renoMinCwnd
  renoSetRwnd

end Smollet.Tests.Congestion
