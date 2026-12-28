import Smollet.TCP.Invariants.Buffers

/-!
# The peer's MSS stays in range

Every step keeps the peer's MSS at least `minRemoteMss` (`remoteMssInRange`):
`takeMss` raises a smaller one and gives the default for none, and `reset`
restores the default.
-/

set_option experimental.vcgen true

namespace Smollet.TCP.Socket

open Smollet.Storage Smollet.Wire Std.WP
open Std.Net (IPAddr)

theorem defaultMss_ge : defaultMss ≥ minRemoteMss := by decide

theorem takeMss_remoteMssInRange {s : Socket} {repr : TcpRepr} :
    (s.takeMss repr).remoteMss ≥ minRemoteMss := by
  rw [takeMss_remoteMss]
  split
  · split
    · exact defaultMss_ge
    · exact Nat.le_max_right _ _
  · exact defaultMss_ge

theorem process_remoteMssInRange {s : Socket} {cx : Context} {src dst : IPAddr}
    {repr : TcpRepr} (h : s.remoteMssInRange) :
    (s.process cx src dst repr).1.remoteMssInRange := by
  simp only [remoteMssInRange, decide_eq_true_eq] at h
  apply process_of_wp (fun o => o.1.remoteMssInRange)
  vcgen [processPhases, checkAck, trimToWindow, transition]
  all_goals simp +zetaDelta only [remoteMssInRange, remoteMss_ite, ite_self,
    leaveSynReceived_remoteMss, challengeAckReply_fst,
    ackReply_fst, takeSynOptions, receive_remoteMss, updateTimers_remoteMss, takeAck_remoteMss, h,
    takeMss_remoteMssInRange, decide_true]

theorem prepare_remoteMssInRange {s : Socket} {cx : Context} (h : s.remoteMssInRange) :
    (s.prepare cx).1.remoteMssInRange := by
  simp only [remoteMssInRange, decide_eq_true_eq] at h
  generalize hr : s.prepare cx = r
  apply Id.of_run_eq_wp hr
  vcgen [prepare]
  all_goals simp +zetaDelta only [remoteMssInRange, Socket.reset, runTimers_remoteMss, h, defaultMss_ge,
    decide_true]

theorem dispatch_remoteMssInRange {s : Socket} {cx : Context} (h : s.remoteMssInRange) :
    (s.dispatch cx).1.remoteMssInRange := by
  have := prepare_remoteMssInRange (cx := cx) h
  unfold dispatch
  split <;> simp_all [remoteMssInRange]

theorem new_remoteMssInRange (rx tx : Nat) : (new rx tx).remoteMssInRange := by
  simp [new, remoteMssInRange, defaultMss_ge]

/-- Every step keeps the peer's MSS at least `minRemoteMss`. -/
theorem Step.remoteMssInRange : Preserves (·.remoteMssInRange) := by
  intro s s' h hs
  have hreset : s.reset.remoteMssInRange := by
    simp [Socket.remoteMssInRange, Socket.reset, defaultMss_ge]
  cases h with
  | process => exact process_remoteMssInRange hs
  | prepare => exact prepare_remoteMssInRange hs
  | dispatch => exact dispatch_remoteMssInRange hs
  | listen h =>
    obtain ⟨_, rfl⟩ := listen_ok h
    simpa [Socket.remoteMssInRange] using hreset
  | connect h => obtain ⟨_, rfl⟩ := connect_ok h; simpa [Socket.remoteMssInRange] using hreset
  | sendSlice h => obtain ⟨_, _, rfl⟩ := sendSlice_ok h; exact hs
  | recv h => obtain ⟨_, rfl⟩ := recv_ok h; exact hs
  | recvSlice h => rw [recvSlice_ok h]; exact hs
  | reset => simpa [Socket.remoteMssInRange] using hreset
  | close => simp only [Socket.close]; split <;> exact hs
  | setKeepAlive => simp only [Socket.setKeepAlive]; split <;> exact hs
  | setHopLimit => simp only [Socket.setHopLimit]; split <;> exact hs
  | setCongestionControl => rename_i c; cases c <;> exact hs
  | bind => exact hs
  | _ => exact hs

end Smollet.TCP.Socket
