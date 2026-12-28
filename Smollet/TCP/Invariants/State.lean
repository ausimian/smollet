import Smollet.TCP.Invariants.Buffers

/-!
# The connection state agrees with the peer, endpoint and FIN

Every step keeps a listening socket with an endpoint and no peer, and a
synchronizing or synchronized one with a peer (`tupleMatchesState`), and
keeps the peer's FIN received in exactly the states after it, CLOSED aside
(`finMatchesState`). Neither needs another invariant: each depends on the
state, the peer, the listen endpoint and the FIN alone, and of `process`'s
phases only `transition` changes those.
-/

set_option experimental.vcgen true

namespace Smollet.TCP.Socket

open Smollet.Storage Smollet.Wire Std.WP
open Std.Net (IPAddr)

/-! ## The phases that leave the connection alone -/

section
variable {s : Socket} {cx : Context} {src dst : IPAddr} {repr : TcpRepr}

@[simp] theorem receive_tupleMatchesState {payload : ByteArray} {offset : Nat} :
    (s.receive cx src dst repr payload offset).1.tupleMatchesState = s.tupleMatchesState := by
  simp [tupleMatchesState]

@[simp] theorem updateTimers_tupleMatchesState {n : Nat} {all : Bool} :
    (s.updateTimers cx repr n all).tupleMatchesState = s.tupleMatchesState := by
  simp [tupleMatchesState]

@[simp] theorem takeAck_tupleMatchesState {n : Nat} :
    (s.takeAck cx repr n).tupleMatchesState = s.tupleMatchesState := by
  simp [tupleMatchesState]

@[simp] theorem ackReply_tupleMatchesState :
    (s.ackReply cx src dst repr).1.tupleMatchesState = s.tupleMatchesState := by
  simp [ackReply_fst, tupleMatchesState]

@[simp] theorem challengeAckReply_tupleMatchesState :
    (s.challengeAckReply cx src dst repr).1.tupleMatchesState = s.tupleMatchesState := by
  rw [challengeAckReply_fst]
  split <;> simp [ackReply_fst, tupleMatchesState]

@[simp] theorem receive_finMatchesState {payload : ByteArray} {offset : Nat} :
    (s.receive cx src dst repr payload offset).1.finMatchesState = s.finMatchesState := by
  simp [finMatchesState]

@[simp] theorem updateTimers_finMatchesState {n : Nat} {all : Bool} :
    (s.updateTimers cx repr n all).finMatchesState = s.finMatchesState := by
  simp [finMatchesState]

@[simp] theorem takeAck_finMatchesState {n : Nat} :
    (s.takeAck cx repr n).finMatchesState = s.finMatchesState := by
  simp [finMatchesState]

@[simp] theorem ackReply_finMatchesState :
    (s.ackReply cx src dst repr).1.finMatchesState = s.finMatchesState := by
  simp [ackReply_fst, finMatchesState]

@[simp] theorem challengeAckReply_finMatchesState :
    (s.challengeAckReply cx src dst repr).1.finMatchesState = s.finMatchesState := by
  rw [challengeAckReply_fst]
  split <;> simp [ackReply_fst, finMatchesState]

theorem leaveSynReceived_tupleMatchesState : s.leaveSynReceived.tupleMatchesState = true := by
  unfold leaveSynReceived
  split <;> simp_all [tupleMatchesState]

theorem leaveSynReceived_finMatchesState (hs : s.state = .synReceived)
    (h : s.finMatchesState = true) : s.leaveSynReceived.finMatchesState = true := by
  unfold leaveSynReceived
  split <;> simp_all [finMatchesState]

end

/-! ## `tupleMatchesState` -/

theorem transition_tupleMatchesState (s : Socket) (cx : Context) (src dst : IPAddr)
    (repr : TcpRepr) (control : Control) (ackOfFin : Bool) :
    ⦃ s.tupleMatchesState = true ⦄ s.transition cx src dst repr control ackOfFin
      ⦃ fun s' => s'.tupleMatchesState = true; fun o => o.1.tupleMatchesState = true ⦄ := by
  constructor
  intro h
  rw [Except.wp_apply_eq]
  unfold transition
  cases ackOfFin <;> by_cases hp : s.listenEndpoint.port = 0 <;>
    cases hk : repr.ackNumber.isSome <;> cases hq : s.closeQueued <;> split <;>
    simp_all [Lean.Order.pushExcept, throw, throwThe, MonadExceptOf.throw, pure, Except.pure,
      tupleMatchesState, takeSynOptions, leaveSynReceived]

theorem process_tupleMatchesState {s : Socket} {cx : Context} {src dst : IPAddr}
    {repr : TcpRepr} (h : s.tupleMatchesState) :
    (s.process cx src dst repr).1.tupleMatchesState := by
  apply process_of_wp (fun o => o.1.tupleMatchesState)
  vcgen [processPhases, checkAck, trimToWindow, transition_tupleMatchesState]
  all_goals try simp +zetaDelta only [receive_tupleMatchesState, updateTimers_tupleMatchesState,
    takeAck_tupleMatchesState, challengeAckReply_tupleMatchesState, ackReply_tupleMatchesState,
    apply_ite tupleMatchesState]
  all_goals first | assumption | exact leaveSynReceived_tupleMatchesState |
    (simp +zetaDelta only [tupleMatchesState, ite_self] at h ⊢; exact h)

/-- `prepare` closes the socket or leaves its state, peer, endpoint and FIN
alone. -/
theorem prepare_connection (s : Socket) (cx : Context) :
    (s.prepare cx).1.state = .closed ∨
      (s.prepare cx).1.state = s.state ∧ (s.prepare cx).1.tuple = s.tuple ∧
      (s.prepare cx).1.listenEndpoint = s.listenEndpoint ∧
      (s.prepare cx).1.rxFinReceived = s.rxFinReceived := by
  have hst := s.runTimers_state cx.now
  generalize hr : s.prepare cx = r
  apply Id.of_run_eq_wp hr
  vcgen [prepare]
  all_goals simp +zetaDelta only [Socket.reset, true_or, runTimers_tuple,
    runTimers_listenEndpoint, runTimers_rxFinReceived, and_true]
  all_goals rcases hst with h | h <;> simp only [h, true_or, or_true]

theorem prepare_tupleMatchesState {s : Socket} {cx : Context} (h : s.tupleMatchesState) :
    (s.prepare cx).1.tupleMatchesState := by
  rcases s.prepare_connection cx with hc | ⟨hs, ht, hl, -⟩
  · simp [tupleMatchesState, hc]
  · simpa [tupleMatchesState, hs, ht, hl] using h

/-! ## `finMatchesState` -/

theorem transition_finMatchesState (s : Socket) (cx : Context) (src dst : IPAddr)
    (repr : TcpRepr) (control : Control) (ackOfFin : Bool) :
    ⦃ s.finMatchesState = true ⦄ s.transition cx src dst repr control ackOfFin
      ⦃ fun s' => s'.finMatchesState = true; fun o => o.1.finMatchesState = true ⦄ := by
  constructor
  intro h
  rw [Except.wp_apply_eq]
  unfold transition
  cases ackOfFin <;> by_cases hp : s.listenEndpoint.port = 0 <;>
    cases hk : repr.ackNumber.isSome <;> cases hq : s.closeQueued <;> split <;>
    simp_all [Lean.Order.pushExcept, throw, throwThe, MonadExceptOf.throw, pure, Except.pure,
      finMatchesState, takeSynOptions, leaveSynReceived]

theorem process_finMatchesState {s : Socket} {cx : Context} {src dst : IPAddr}
    {repr : TcpRepr} (h : s.finMatchesState) :
    (s.process cx src dst repr).1.finMatchesState := by
  apply process_of_wp (fun o => o.1.finMatchesState)
  vcgen [processPhases, checkAck, trimToWindow, transition_finMatchesState]
  all_goals try simp +zetaDelta only [receive_finMatchesState, updateTimers_finMatchesState,
    takeAck_finMatchesState, challengeAckReply_finMatchesState, ackReply_finMatchesState,
    apply_ite finMatchesState]
  all_goals first | assumption | exact leaveSynReceived_finMatchesState ‹_› h |
    (simp +zetaDelta only [finMatchesState, ite_self] at h ⊢; exact h)

theorem prepare_finMatchesState {s : Socket} {cx : Context} (h : s.finMatchesState) :
    (s.prepare cx).1.finMatchesState := by
  rcases s.prepare_connection cx with hc | ⟨hs, -, -, hf⟩
  · simp [finMatchesState, hc]
  · simpa [finMatchesState, hs, hf] using h

theorem afterSend_finMatchesState {s : Socket} {cx : Context} {sent : Sent} :
    (s.afterSend cx sent).finMatchesState = s.finMatchesState := by
  simp [finMatchesState]

theorem afterSend_tupleMatchesState {s : Socket} {cx : Context} {sent : Sent}
    (h : s.tupleMatchesState) : (s.afterSend cx sent).tupleMatchesState := by
  by_cases hc : s.state = .closed
  · simp [tupleMatchesState, hc]
  · simpa [tupleMatchesState, afterSend_tuple hc] using h

theorem dispatch_tupleMatchesState {s : Socket} {cx : Context} (h : s.tupleMatchesState) :
    (s.dispatch cx).1.tupleMatchesState := by
  have := prepare_tupleMatchesState (cx := cx) h
  unfold dispatch
  split <;> simp_all [afterSend_tupleMatchesState]

theorem dispatch_finMatchesState {s : Socket} {cx : Context} (h : s.finMatchesState) :
    (s.dispatch cx).1.finMatchesState := by
  have := prepare_finMatchesState (cx := cx) h
  unfold dispatch
  split <;> simp_all [afterSend_finMatchesState]

theorem new_tupleMatchesState (rx tx : Nat) : (new rx tx).tupleMatchesState := by
  simp [new, tupleMatchesState]

theorem new_finMatchesState (rx tx : Nat) : (new rx tx).finMatchesState := by
  simp [new, finMatchesState]

/-! ## Every step -/

/-- Every step keeps a listening socket with an endpoint and no peer, and a
synchronizing or synchronized one with a peer. -/
theorem Step.tupleMatchesState : Preserves (·.tupleMatchesState) := by
  intro s s' h hs
  cases h with
  | process => exact process_tupleMatchesState hs
  | prepare => exact prepare_tupleMatchesState hs
  | dispatch => exact dispatch_tupleMatchesState hs
  | listen h =>
    obtain ⟨hp, rfl⟩ := listen_ok h
    simp [Socket.tupleMatchesState, Socket.reset, hp]
  | connect h => obtain ⟨_, rfl⟩ := connect_ok h; simp [Socket.tupleMatchesState]
  | sendSlice h => obtain ⟨_, _, rfl⟩ := sendSlice_ok h; exact hs
  | recv h => obtain ⟨_, rfl⟩ := recv_ok h; exact hs
  | recvSlice h => rw [recvSlice_ok h]; exact hs
  | reset => simp [Socket.tupleMatchesState, Socket.reset]
  | close =>
    simp only [Socket.close]
    split <;> simp_all [Socket.tupleMatchesState]
  | abort => simp [Socket.tupleMatchesState, Socket.abort]
  | setKeepAlive => simp only [Socket.setKeepAlive]; split <;> exact hs
  | setHopLimit => simp only [Socket.setHopLimit]; split <;> exact hs
  | setCongestionControl => rename_i c; cases c <;> exact hs
  | bind hl => cases hst : s.state <;> simp_all [Socket.tupleMatchesState]
  | _ => exact hs

/-- Every step keeps the peer's FIN received in exactly the states after it,
CLOSED aside. -/
theorem Step.finMatchesState : Preserves (·.finMatchesState) := by
  intro s s' h hs
  cases h with
  | process => exact process_finMatchesState hs
  | prepare => exact prepare_finMatchesState hs
  | dispatch => exact dispatch_finMatchesState hs
  | listen h =>
    obtain ⟨_, rfl⟩ := listen_ok h
    simp [Socket.finMatchesState, Socket.reset]
  | connect h => obtain ⟨_, rfl⟩ := connect_ok h; simp [Socket.finMatchesState, Socket.reset]
  | sendSlice h => obtain ⟨_, _, rfl⟩ := sendSlice_ok h; exact hs
  | recv h => obtain ⟨_, rfl⟩ := recv_ok h; exact hs
  | recvSlice h => rw [recvSlice_ok h]; exact hs
  | reset => simp [Socket.finMatchesState, Socket.reset]
  | close =>
    simp only [Socket.close]
    split <;> simp_all [Socket.finMatchesState]
  | abort => simp [Socket.finMatchesState, Socket.abort]
  | setKeepAlive => simp only [Socket.setKeepAlive]; split <;> exact hs
  | setHopLimit => simp only [Socket.setHopLimit]; split <;> exact hs
  | setCongestionControl => rename_i c; cases c <;> exact hs
  | _ => exact hs

end Smollet.TCP.Socket
