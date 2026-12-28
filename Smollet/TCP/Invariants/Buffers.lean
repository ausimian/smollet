import Smollet.TCP.Invariants
import Smollet.TCP.Frame

/-!
# Buffers stay well formed

Every step keeps both ring buffers well formed (`buffersWellFormed`), and
keeps their capacities.
-/

set_option experimental.vcgen true

namespace Smollet.TCP.Socket

open Smollet.Storage Smollet.Wire Std.WP
open Std.Net (IPAddr)

attribute [local simp] RingBuffer.wellFormed_enqueueSlice RingBuffer.wellFormed_dequeueMany
  RingBuffer.wellFormed_dequeueSlice

theorem takeAck_txBuffer_wellFormed {s : Socket} {cx : Context} {repr : TcpRepr} {n : Nat}
    (h : s.txBuffer.wellFormed) : (s.takeAck cx repr n).txBuffer.wellFormed := by
  simp only [takeAck_txBuffer]
  split
  · exact RingBuffer.wellFormed_dequeueAllocated h _
  · exact h

/-! ## Capacity -/

/-- The receive buffer's capacity after `process`. -/
theorem process_rxBuffer_capacity (s : Socket) (cx : Context) (src dst : IPAddr)
    (repr : TcpRepr) :
    (s.process cx src dst repr).1.rxBuffer.capacity = s.rxBuffer.capacity := by
  apply process_of_wp (fun o => o.1.rxBuffer.capacity = s.rxBuffer.capacity)
  vcgen [processPhases, checkAck, trimToWindow, transition]
  all_goals simp +zetaDelta only [rxBuffer_ite, ite_self, leaveSynReceived_rxBuffer,
    challengeAckReply_fst, ackReply_fst, takeMss_rxBuffer, takeSynOptions,
    receive_rxBuffer_capacity, updateTimers_rxBuffer, takeAck_rxBuffer]

theorem prepare_rxBuffer_capacity (s : Socket) (cx : Context) :
    (s.prepare cx).1.rxBuffer.capacity = s.rxBuffer.capacity := by
  generalize h : s.prepare cx = r
  apply Id.of_run_eq_wp h
  vcgen [prepare] <;> simp +zetaDelta only [Socket.reset, runTimers_rxBuffer,
    RingBuffer.capacity_clear]

theorem dispatch_rxBuffer_capacity (s : Socket) (cx : Context) :
    (s.dispatch cx).1.rxBuffer.capacity = s.rxBuffer.capacity := by
  have := s.prepare_rxBuffer_capacity cx
  unfold dispatch
  split <;> simp_all

/-- No step changes the receive buffer's capacity. -/
theorem Step.rxBuffer_capacity {s s' : Socket} (h : Step s s') :
    s'.rxBuffer.capacity = s.rxBuffer.capacity := by
  cases h with
  | process => exact s.process_rxBuffer_capacity _ _ _ _
  | prepare => exact s.prepare_rxBuffer_capacity _
  | dispatch => exact s.dispatch_rxBuffer_capacity _
  | listen h => obtain ⟨_, rfl⟩ := listen_ok h; simp [Socket.reset]
  | connect h => obtain ⟨_, rfl⟩ := connect_ok h; simp [Socket.reset]
  | sendSlice h => obtain ⟨_, _, rfl⟩ := sendSlice_ok h; rfl
  | recv h => obtain ⟨_, rfl⟩ := recv_ok h; simp
  | recvSlice h => rw [recvSlice_ok h]; simp
  | reset => simp [Socket.reset]
  | close => simp only [Socket.close]; split <;> rfl
  | setKeepAlive => simp only [Socket.setKeepAlive]; split <;> rfl
  | setHopLimit => simp only [Socket.setHopLimit]; split <;> rfl
  | setCongestionControl => rename_i c; cases c <;> rfl
  | _ => rfl

/-- The transmit buffer's capacity after `process`. -/
theorem process_txBuffer_capacity (s : Socket) (cx : Context) (src dst : IPAddr)
    (repr : TcpRepr) :
    (s.process cx src dst repr).1.txBuffer.capacity = s.txBuffer.capacity := by
  apply process_of_wp (fun o => o.1.txBuffer.capacity = s.txBuffer.capacity)
  vcgen [processPhases, checkAck, trimToWindow, transition]
  all_goals simp +zetaDelta only [txBuffer_ite, ite_self, leaveSynReceived_txBuffer,
    challengeAckReply_fst, ackReply_fst, takeMss_txBuffer, takeSynOptions,
    receive_txBuffer, updateTimers_txBuffer, takeAck_txBuffer,
    apply_ite RingBuffer.capacity, RingBuffer.capacity_dequeueAllocated]

theorem prepare_txBuffer_capacity (s : Socket) (cx : Context) :
    (s.prepare cx).1.txBuffer.capacity = s.txBuffer.capacity := by
  generalize h : s.prepare cx = r
  apply Id.of_run_eq_wp h
  vcgen [prepare] <;> simp +zetaDelta only [Socket.reset, runTimers_txBuffer,
    RingBuffer.capacity_clear]

theorem dispatch_txBuffer_capacity (s : Socket) (cx : Context) :
    (s.dispatch cx).1.txBuffer.capacity = s.txBuffer.capacity := by
  have := s.prepare_txBuffer_capacity cx
  unfold dispatch
  split <;> simp_all

/-- No step changes the transmit buffer's capacity. -/
theorem Step.txBuffer_capacity {s s' : Socket} (h : Step s s') :
    s'.txBuffer.capacity = s.txBuffer.capacity := by
  cases h with
  | process => exact s.process_txBuffer_capacity _ _ _ _
  | prepare => exact s.prepare_txBuffer_capacity _
  | dispatch => exact s.dispatch_txBuffer_capacity _
  | listen h => obtain ⟨_, rfl⟩ := listen_ok h; simp [Socket.reset]
  | connect h => obtain ⟨_, rfl⟩ := connect_ok h; simp [Socket.reset]
  | sendSlice h => obtain ⟨_, _, rfl⟩ := sendSlice_ok h; simp
  | recv h => obtain ⟨_, rfl⟩ := recv_ok h; rfl
  | recvSlice h => rw [recvSlice_ok h]
  | reset => simp [Socket.reset]
  | close => simp only [Socket.close]; split <;> rfl
  | setKeepAlive => simp only [Socket.setKeepAlive]; split <;> rfl
  | setHopLimit => simp only [Socket.setHopLimit]; split <;> rfl
  | setCongestionControl => rename_i c; cases c <;> rfl
  | _ => rfl

/-! ## Well-formedness -/

theorem process_buffersWellFormed {s : Socket} {cx : Context} {src dst : IPAddr}
    {repr : TcpRepr} (h : s.buffersWellFormed) :
    (s.process cx src dst repr).1.buffersWellFormed := by
  simp only [buffersWellFormed, Bool.and_eq_true] at h
  obtain ⟨h₁, h₂⟩ := h
  apply process_of_wp (fun o => o.1.buffersWellFormed)
  vcgen [processPhases, checkAck, trimToWindow, transition]
  all_goals simp +zetaDelta only [buffersWellFormed, rxBuffer_ite, txBuffer_ite, ite_self,
    leaveSynReceived_rxBuffer, leaveSynReceived_txBuffer, challengeAckReply_fst,
    ackReply_fst, takeMss_rxBuffer, takeMss_txBuffer, takeSynOptions,
    receive_txBuffer, updateTimers_txBuffer, updateTimers_rxBuffer, takeAck_rxBuffer,
    receive_rxBuffer_wellFormed, takeAck_txBuffer_wellFormed, h₁, h₂, Bool.and_true]

theorem prepare_buffersWellFormed {s : Socket} {cx : Context} (h : s.buffersWellFormed) :
    (s.prepare cx).1.buffersWellFormed := by
  simp only [buffersWellFormed, Bool.and_eq_true] at h
  obtain ⟨h₁, h₂⟩ := h
  generalize hr : s.prepare cx = r
  apply Id.of_run_eq_wp hr
  vcgen [prepare]
  all_goals simp +zetaDelta only [buffersWellFormed, Socket.reset, RingBuffer.wellFormed_clear,
    runTimers_rxBuffer, runTimers_txBuffer, h₁, h₂, Bool.and_true]

theorem dispatch_buffersWellFormed {s : Socket} {cx : Context} (h : s.buffersWellFormed) :
    (s.dispatch cx).1.buffersWellFormed := by
  have := prepare_buffersWellFormed (cx := cx) h
  unfold dispatch
  split <;> simp_all [buffersWellFormed]

theorem new_buffersWellFormed (rx tx : Nat) : (new rx tx).buffersWellFormed := by
  simp [new, buffersWellFormed]

/-- Every step keeps both buffers well formed. -/
theorem Step.buffersWellFormed : Preserves (·.buffersWellFormed) := by
  intro s s' h hs
  have hs' := hs
  simp only [Socket.buffersWellFormed, Bool.and_eq_true] at hs'
  cases h with
  | process => exact process_buffersWellFormed hs
  | prepare => exact prepare_buffersWellFormed hs
  | dispatch => exact dispatch_buffersWellFormed hs
  | listen h =>
    obtain ⟨_, rfl⟩ := listen_ok h; simp_all [Socket.buffersWellFormed, Socket.reset]
  | connect h =>
    obtain ⟨_, rfl⟩ := connect_ok h; simp_all [Socket.buffersWellFormed, Socket.reset]
  | sendSlice h => obtain ⟨_, _, rfl⟩ := sendSlice_ok h; simp_all [Socket.buffersWellFormed]
  | recv h => obtain ⟨_, rfl⟩ := recv_ok h; simp_all [Socket.buffersWellFormed]
  | recvSlice h => rw [recvSlice_ok h]; simp_all [Socket.buffersWellFormed]
  | reset => simp [Socket.buffersWellFormed, Socket.reset]
  | close => simp only [Socket.close]; split <;> exact hs
  | setKeepAlive => simp only [Socket.setKeepAlive]; split <;> exact hs
  | setHopLimit => simp only [Socket.setHopLimit]; split <;> exact hs
  | setCongestionControl => rename_i c; cases c <;> exact hs
  | bind => exact hs
  | _ => exact hs

end Smollet.TCP.Socket
