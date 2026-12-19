import Smollet.TCP.Invariants.Buffers

/-!
# Window scales stay in range

Every step keeps both window scales within RFC 7323's limit of 14
(`windowScalesInRange`), provided the receive buffer holds less than 2³⁰
bytes.

**smoltcp quirk.** Our window scale is the one a receive buffer of that
capacity needs (`winShiftFor`), and smoltcp's `Socket::new` accepts buffers
of up to 2³⁰ bytes, panicking only above that. A buffer of exactly 2³⁰
bytes gets scale 15, which RFC 7323 forbids. smollet keeps the behaviour:
`Tests/Invariants.lean` pins it, and the theorems here assume a smaller
buffer. No step changes the buffer's capacity (`Step.rxBuffer_capacity`),
so the assumption is about how the socket was made.
-/

set_option experimental.vcgen true

namespace Smollet.TCP.Socket

open Smollet.Storage Smollet.Wire Std.WP
open Std.Net (IPv4Addr)

/-- The window scale a receive buffer under 2³⁰ bytes needs is at most 14. -/
theorem winShiftFor_le {c : Nat} (h : c < 2 ^ 30) : winShiftFor c ≤ 14 := by
  have hb : bitLength c ≤ 30 := by
    unfold bitLength
    split
    · omega
    · have := (Nat.log2_lt (by omega)).mpr h
      omega
  simp only [winShiftFor, UInt8.le_iff_toNat_le, Nat.toUInt8, UInt8.toNat_ofNat]
  simp
  omega

theorem process_windowScalesInRange {s : Socket} {cx : Context} {src dst : IPv4Addr}
    {repr : TcpRepr} (hr : repr.received) (h : s.windowScalesInRange) :
    (s.process cx src dst repr).1.windowScalesInRange := by
  simp only [windowScalesInRange, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h₁, h₂⟩ := h
  simp only [TcpRepr.received, Bool.and_eq_true] at hr
  replace hr := hr.1
  apply process_of_wp (fun o => o.1.windowScalesInRange)
  vcgen [processPhases, checkAck, trimToWindow, transition]
  all_goals simp +zetaDelta only [windowScalesInRange, remoteWinShift_ite, remoteWinScale_ite,
    ite_self, challengeAckReply_fst, ackReply_fst, takeMss_remoteWinShift, takeSynOptions,
    receive_remoteWinShift, receive_remoteWinScale, updateTimers_remoteWinShift,
    updateTimers_remoteWinScale, takeAck_remoteWinShift, takeAck_remoteWinScale, h₁, h₂, hr,
    decide_true, Bool.and_true]
  all_goals (split <;> simp [h₁])

theorem reset_windowScalesInRange {s : Socket} (hc : s.rxBuffer.capacity < 2 ^ 30) :
    s.reset.windowScalesInRange := by
  simp [windowScalesInRange, Socket.reset, winShiftFor_le hc]

theorem prepare_windowScalesInRange {s : Socket} {cx : Context}
    (hc : s.rxBuffer.capacity < 2 ^ 30) (h : s.windowScalesInRange) :
    (s.prepare cx).1.windowScalesInRange := by
  have hw := winShiftFor_le hc
  simp only [windowScalesInRange, Bool.and_eq_true] at h
  obtain ⟨h₁, h₂⟩ := h
  generalize hr : s.prepare cx = r
  apply Id.of_run_eq_wp hr
  vcgen [prepare]
  all_goals simp +zetaDelta only [windowScalesInRange, Socket.reset, runTimers_remoteWinShift,
    runTimers_remoteWinScale, runTimers_rxBuffer, h₁, h₂, hw, decide_true, Option.all_none,
    Bool.and_true]

theorem dispatch_windowScalesInRange {s : Socket} {cx : Context}
    (hc : s.rxBuffer.capacity < 2 ^ 30) (h : s.windowScalesInRange) :
    (s.dispatch cx).1.windowScalesInRange := by
  have := prepare_windowScalesInRange (cx := cx) hc h
  unfold dispatch
  split <;> simp_all [windowScalesInRange]

theorem new_windowScalesInRange {rx : Nat} (hc : rx < 2 ^ 30) (tx : Nat) :
    (new rx tx).windowScalesInRange := by
  simp [new, windowScalesInRange, winShiftFor_le hc]

/-- Every step keeps both window scales within 14, for a receive buffer
under 2³⁰ bytes. -/
theorem Step.windowScalesInRange {s s' : Socket} (h : Step s s')
    (hc : s.rxBuffer.capacity < 2 ^ 30) (hs : s.windowScalesInRange) :
    s'.windowScalesInRange := by
  cases h with
  | process _ hr => exact process_windowScalesInRange hr hs
  | prepare => exact prepare_windowScalesInRange hc hs
  | dispatch => exact dispatch_windowScalesInRange hc hs
  | listen h =>
    rcases listen_ok h with rfl | ⟨_, rfl⟩
    · exact hs
    · simpa [Socket.windowScalesInRange] using reset_windowScalesInRange hc
  | connect h =>
    obtain ⟨_, rfl⟩ := connect_ok h
    simpa [Socket.windowScalesInRange] using reset_windowScalesInRange hc
  | sendSlice h => obtain ⟨_, _, rfl⟩ := sendSlice_ok h; exact hs
  | recv h => obtain ⟨_, rfl⟩ := recv_ok h; exact hs
  | recvSlice h => rw [recvSlice_ok h]; exact hs
  | reset => exact reset_windowScalesInRange hc
  | close => simp only [Socket.close]; split <;> exact hs
  | setKeepAlive => simp only [Socket.setKeepAlive]; split <;> exact hs
  | setHopLimit => simp only [Socket.setHopLimit]; split <;> exact hs
  | setCongestionControl => rename_i c; cases c <;> exact hs
  | bind => exact hs
  | _ => exact hs

end Smollet.TCP.Socket
