import Smollet.TCP.Invariants.Buffers
import Smollet.Storage.AssemblerCovers
import Smollet.Storage.AssemblerWellFormed

/-!
# The assembler stays well formed

Every step keeps the assembler's contigs within its capacity, none empty and
each after a hole (`assemblerWellFormed`). It needs no other invariant: of
`process`'s phases only `receive` changes the assembler, through
`addThenRemoveFront` (`Assembler.wellFormed_addThenRemoveFront`), and
`reset` clears it.

No step changes the assembler's capacity either (`Step.assembler_capacity`).
`Socket.new` makes it `assemblerContigs`.
-/

set_option experimental.vcgen true

namespace Smollet.TCP.Socket

open Smollet.Storage Smollet.Wire Std.WP
open Std.Net (IPAddr)

theorem receive_assembler_wellFormed {s : Socket} {cx : Context} {src dst : IPAddr}
    {repr : TcpRepr} {payload : ByteArray} {offset : Nat} (h : s.assembler.wellFormed) :
    (s.receive cx src dst repr payload offset).1.assembler.wellFormed := by
  simp only [receive]
  split
  · exact h
  · split
    · exact h
    · rename_i hok
      have := Assembler.wellFormed_addThenRemoveFront h hok
      repeat' split
      all_goals simp_all [ackReply]

theorem process_assemblerWellFormed {s : Socket} {cx : Context} {src dst : IPAddr}
    {repr : TcpRepr} (h : s.assemblerWellFormed) :
    (s.process cx src dst repr).1.assemblerWellFormed := by
  simp only [assemblerWellFormed] at h
  apply process_of_wp (fun o => o.1.assemblerWellFormed)
  vcgen [processPhases, checkAck, trimToWindow, transition]
  all_goals simp +zetaDelta only [assemblerWellFormed, assembler_ite, ite_self,
    leaveSynReceived_assembler, challengeAckReply_fst, ackReply_fst, takeMss_assembler,
    takeSynOptions, takeAck_assembler, updateTimers_assembler, receive_assembler_wellFormed, h]

theorem prepare_assemblerWellFormed {s : Socket} {cx : Context} (h : s.assemblerWellFormed) :
    (s.prepare cx).1.assemblerWellFormed := by
  simp only [assemblerWellFormed] at h
  generalize hr : s.prepare cx = r
  apply Id.of_run_eq_wp hr
  vcgen [prepare]
  all_goals simp +zetaDelta only [assemblerWellFormed, Socket.reset, Assembler.wellFormed_clear,
    runTimers_assembler, h]

theorem dispatch_assemblerWellFormed {s : Socket} {cx : Context} (h : s.assemblerWellFormed) :
    (s.dispatch cx).1.assemblerWellFormed := by
  have := prepare_assemblerWellFormed (cx := cx) h
  unfold dispatch
  split <;> simp_all [assemblerWellFormed]

theorem new_assemblerWellFormed (rx tx : Nat) : (new rx tx).assemblerWellFormed := by
  simp [new, assemblerWellFormed]

/-- Every step keeps the assembler's contigs within its capacity, none empty
and each after a hole. -/
theorem Step.assemblerWellFormed : Preserves (·.assemblerWellFormed) := by
  intro s s' h hs
  have hreset : s.reset.assemblerWellFormed := by
    simp [Socket.assemblerWellFormed, Socket.reset]
  cases h with
  | process => exact process_assemblerWellFormed hs
  | prepare => exact prepare_assemblerWellFormed hs
  | dispatch => exact dispatch_assemblerWellFormed hs
  | listen h =>
    obtain ⟨_, rfl⟩ := listen_ok h
    simpa [Socket.assemblerWellFormed] using hreset
  | connect h =>
    obtain ⟨_, rfl⟩ := connect_ok h; simpa [Socket.assemblerWellFormed] using hreset
  | sendSlice h => obtain ⟨_, _, rfl⟩ := sendSlice_ok h; exact hs
  | recv h => obtain ⟨_, rfl⟩ := recv_ok h; exact hs
  | recvSlice h => rw [recvSlice_ok h]; exact hs
  | reset => exact hreset
  | close => simp only [Socket.close]; split <;> exact hs
  | setKeepAlive => simp only [Socket.setKeepAlive]; split <;> exact hs
  | setHopLimit => simp only [Socket.setHopLimit]; split <;> exact hs
  | setCongestionControl => rename_i c; cases c <;> exact hs
  | _ => exact hs

/-! ## Its capacity -/

theorem receive_assembler_capacity {s : Socket} {cx : Context} {src dst : IPAddr}
    {repr : TcpRepr} {payload : ByteArray} {offset : Nat} :
    (s.receive cx src dst repr payload offset).1.assembler.capacity = s.assembler.capacity := by
  simp only [receive]
  split
  · rfl
  · split
    · rfl
    · rename_i hok
      have := Assembler.capacity_addThenRemoveFront hok
      repeat' split
      all_goals exact this

theorem process_assembler_capacity (s : Socket) (cx : Context) (src dst : IPAddr)
    (repr : TcpRepr) :
    (s.process cx src dst repr).1.assembler.capacity = s.assembler.capacity := by
  apply process_of_wp (fun o => o.1.assembler.capacity = s.assembler.capacity)
  vcgen [processPhases, checkAck, trimToWindow, transition]
  all_goals simp +zetaDelta only [assembler_ite, ite_self, leaveSynReceived_assembler,
    challengeAckReply_fst, ackReply_fst, takeMss_assembler, takeSynOptions,
    takeAck_assembler, updateTimers_assembler, receive_assembler_capacity]

theorem prepare_assembler_capacity (s : Socket) (cx : Context) :
    (s.prepare cx).1.assembler.capacity = s.assembler.capacity := by
  generalize h : s.prepare cx = r
  apply Id.of_run_eq_wp h
  vcgen [prepare] <;> simp +zetaDelta only [Socket.reset, Assembler.clear, runTimers_assembler]

/-- No step changes how many ranges the assembler can hold. -/
theorem Step.assembler_capacity {s s' : Socket} (h : Step s s') :
    s'.assembler.capacity = s.assembler.capacity := by
  cases h with
  | process => exact s.process_assembler_capacity _ _ _ _
  | prepare => exact s.prepare_assembler_capacity _
  | @dispatch _ cx =>
    have := s.prepare_assembler_capacity cx
    unfold Socket.dispatch
    split <;> simp_all
  | listen h => obtain ⟨_, rfl⟩ := listen_ok h; rfl
  | connect h => obtain ⟨_, rfl⟩ := connect_ok h; rfl
  | sendSlice h => obtain ⟨_, _, rfl⟩ := sendSlice_ok h; rfl
  | recv h => obtain ⟨_, rfl⟩ := recv_ok h; rfl
  | recvSlice h => rw [recvSlice_ok h]
  | reset => rfl
  | close => simp only [Socket.close]; split <;> rfl
  | setKeepAlive => simp only [Socket.setKeepAlive]; split <;> rfl
  | setHopLimit => simp only [Socket.setHopLimit]; split <;> rfl
  | setCongestionControl => rename_i c; cases c <;> rfl
  | _ => rfl

end Smollet.TCP.Socket
