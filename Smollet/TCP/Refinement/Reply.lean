import Smollet.TCP.Refinement.ArriveOpen

/-!
# The replies `process` sends

`process` answers a segment with an RST, or with an ACK that `ackReply` builds.
The spec sends the ACK in a step of its own, after the segment's, so the two
make up one step of the engine (`Socket.processLabels`). `simulates_ackReply`
and `simulates_challengeAckReply` add the second step to the first.

The ACK offers a window, and the spec allows no window that moves the right edge
back by a unit of the window field or more (`Spec.Tcb.advertise`). So the window
left has to fit the buffer and the field, which `RoomOk` says.
-/

namespace Smollet.TCP.Socket

open Smollet.Storage Smollet.Wire
open Smollet.Spec (kept Steps Tcb)
open Std.Net (IPAddr)

variable {s : Socket} {t t₀ : Tcb} {cx : Context} {src dst : IPAddr} {repr : TcpRepr}

/-! ## The receive window -/

/-- The later of two sequence numbers, measured from the first. -/
theorem max_eq_add (x e : SeqNum) :
    x.max e = x.add (if SeqNum.slt x e then SeqNum.dist x e else 0) := by
  have hd := SeqNum.dist_lt x e
  have he := SeqNum.add_dist x e
  generalize SeqNum.dist x e = d at hd he ⊢
  subst he
  have h1 := SeqNum.dist_add_self x d
  have h2 := SeqNum.slt_iff_dist x (x.add d)
  rw [SeqNum.dist_self_add] at h2
  simp only [SeqNum.max, SeqNum.sgt_eq, h1, decide_eq_true_eq, h2]
  split <;> split
  · omega
  · rw [SeqNum.add_zero]
  · rfl
  · obtain rfl : d = 0 := by omega
    rfl

theorem receiveWindow_eq (s : Socket) : s.receiveWindow = (s.rcvNxt, s.rcvNxt.add s.room) := by
  cases ha : s.remoteLastAck with
  | none => rw [room_none ha, SeqNum.add_zero]; simp [receiveWindow, ha, rcvNxt]
  | some a =>
    rw [room_some ha, ← max_eq_add]
    simp only [receiveWindow, ha, rcvNxt]

/-- RCV.WND, once the peer's SYN is received, is what is left of the window. -/
theorem rcvWnd_eq (h : s.state ≠ .synSent) : s.rcvWnd = s.room := by
  have hw := s.receiveWindow_eq
  have hr : s.room < 2 ^ 32 := by
    cases ha : s.remoteLastAck with
    | none => rw [room_none ha]; omega
    | some a =>
      rw [room_some ha]
      have := SeqNum.dist_lt s.rcvNxt s.advertisedEdge
      split <;> omega
  simp only [rcvWnd, beq_iff_eq, h, ↓reduceIte]
  cases ha : s.remoteLastAck with
  | none => simp [room_none ha]
  | some a =>
    simp only [receiveWindow, ha, Prod.mk.injEq] at hw
    simp only [Option.isSome_some, ↓reduceIte]
    have h2 : s.rcvNxt.max s.advertisedEdge = s.rcvNxt.add s.room := hw.2
    rw [h2, SeqNum.dist_self_add, Nat.mod_eq_of_lt hr]

/-- What is left of the window is no more than the buffer's free space, nor than
an ACK can offer. -/
structure RoomOk (s : Socket) : Prop where
  small : s.room ≤ 2 ^ 30
  window : s.room ≤ s.rxBuffer.window
  scale : s.room ≤ 0xFFFF <<< s.remoteWinShift.toNat
  shift : s.remoteWinShift ≤ 14

theorem RoomOk.congr {s' : Socket} (h : RoomOk s) (hr : s'.rxBuffer = s.rxBuffer)
    (hn : s'.remoteSeqNo = s.remoteSeqNo) (ha : s'.remoteLastAck = s.remoteLastAck)
    (he : s'.advertisedEdge = s.advertisedEdge) (hw : s'.remoteWinShift = s.remoteWinShift) :
    RoomOk s' := by
  have hrm := room_congr hr hn ha he
  exact ⟨hrm ▸ h.small, by rw [hrm, hr]; exact h.window, by rw [hrm, hw]; exact h.scale,
    hw ▸ h.shift⟩

theorem RelatedParts.roomOk (h : RelatedParts s t) : RoomOk s := by
  obtain ⟨-, -, -, h4, -, h6, h7, -, -, -, -, -, h13, -⟩ := invariants_iff.mp h.invariants
  simp only [windowScalesInRange, Bool.and_eq_true, decide_eq_true_eq] at h7
  exact ⟨room_le h6, ((advertisedFitsBuffer_iff s).mp h4).2, (windowFitsScale_iff s).mp h13, h7.1⟩

/-- The window an ACK offers, unscaled again, is less than one unit short of the
window left. -/
theorem RoomOk.lt_offer (h : RoomOk s) :
    s.room < s.scaledWindow.toNat <<< s.remoteWinShift.toNat + 2 ^ s.remoteWinShift.toNat := by
  obtain ⟨-, h2, h3, -⟩ := h
  generalize hk : s.remoteWinShift.toNat = k at *
  have hs : s.scaledWindow.toNat = min 0xFFFF (s.rxBuffer.window / 2 ^ k) := by
    simp only [scaledWindow, sat16, hk, Nat.shiftRight_eq_div_pow, Nat.toUInt16_eq,
      UInt16.toNat_ofNat']
    generalize s.rxBuffer.window / 2 ^ k = q
    omega
  rw [Nat.shiftLeft_eq] at h3
  rw [hs, Nat.shiftLeft_eq, ← Nat.succ_mul]
  rcases Nat.le_total 0xFFFF (s.rxBuffer.window / 2 ^ k) with hc | hc
  · rw [Nat.min_eq_left hc, Nat.succ_mul]
    have := Nat.two_pow_pos k
    omega
  · rw [Nat.min_eq_right hc]
    refine Nat.lt_of_le_of_lt h2 ?_
    rw [Nat.mul_comm]
    exact Nat.lt_mul_div_succ _ (Nat.two_pow_pos k)

/-! ## The ACK -/

/-- The TCB once an ACK has offered `wnd`. -/
def offered (t : Tcb) (wnd : Nat) : Tcb := { t with rcvWnd := max t.rcvWnd wnd }

theorem ne_of_synReceived (h : s.synReceived = true) :
    s.state ≠ .closed ∧ s.state ≠ .listen ∧ s.state ≠ .synSent := by
  refine ⟨?_, ?_, ?_⟩ <;> intro hs <;> simp [synReceived, hs] at h

/-- After `ackReply` the socket holds the furthest edge, as the TCB does. -/
theorem Linked.ackReply (h : Linked s t) (hs : s.synReceived = true) (hr : RoomOk s) :
    Linked (s.ackReply cx src dst repr).1
      (offered t (s.scaledWindow.toNat <<< s.remoteWinShift.toNat)) := by
  obtain ⟨hc, hl, hss⟩ := ne_of_synReceived hs
  exact { h with
    rcvWnd := fun _ _ => by
      simp only [offered]
      rw [h.rcvWnd hc hl, rcvWnd_eq hss]
      rw [rcvWnd_eq (s := (s.ackReply cx src dst repr).1) hss]
      have hk := s.scaledWindow_shift_le
      have h14 : 0xFFFF <<< s.remoteWinShift.toNat ≤ 0xFFFF <<< 14 := by
        simp only [Nat.shiftLeft_eq]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
          (UInt8.le_iff_toNat_le.mp hr.shift))
      have := scaled_le_scaled s.scaledWindow s.remoteWinShift.toNat
      exact (room_ack (s := s) (t := (s.ackReply cx src dst repr).1) (a := s.rcvNxt) rfl rfl rfl
        (Nat.lt_of_le_of_lt (Nat.le_trans this h14) (by decide)) hr.small hr.window).symm
    rcvWndListen := fun hx => absurd hx hl }

/-- An ACK alone goes at SND.NXT, or before a zero-window probe's octet
(ADR 0026). -/
theorem Linked.ackSeq_ok (h : Linked s t) (hs : s.synReceived = true) :
    s.ackSeq = s.sndMax ∨ kept.contains .ackBeforeProbe = true ∧ t.state.synchronized = true ∧
      t.sndWnd = some 0 ∧ s.sndMax = s.localSeqNo.add 1 ∧ s.ackSeq = s.localSeqNo ∧
      t.synAcked = true := by
  obtain ⟨hc, hl, hss⟩ := ne_of_synReceived hs
  by_cases hp : s.probeOutstanding = true
  · simp only [ackSeq, hp, ↓reduceIte]
    simp only [probeOutstanding, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hp
    obtain ⟨⟨⟨-, hnr⟩, hw⟩, hn⟩ := hp
    have hack : s.synAcked = true := by cases hq : s.state <;> simp_all [Socket.synAcked]
    have hsync : t.state.synchronized = true := by
      rw [h.state]; cases hq : s.state <;> simp_all [State.toSpec, Spec.State.synchronized]
    have hwnd : t.sndWnd = some 0 := by
      have := h.sndWnd
      split at this
      · rename_i w heq; rw [heq, this.1, hw]
      · simp_all
    have hsend := h.sending hc hl
    rw [hn] at hsend ⊢
    have hd := SeqNum.dist_lt s.localSeqNo s.remoteLastSeq
    have e := SeqNum.add_dist s.localSeqNo s.remoteLastSeq
    generalize SeqNum.dist s.localSeqNo s.remoteLastSeq = d at hd e
    rw [← e] at hsend ⊢
    simp only [SeqNum.sle_iff_dist, SeqNum.dist_self_add, SeqNum.dist_add_add] at hsend
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
    · exact .inr ⟨by decide, hsync, hwnd, rfl, SeqNum.add_zero _, by
        rw [h.synAcked hc hl, hack]⟩
    · exact .inl rfl
  · left
    simp [ackSeq, hp]

/-- An ACK once the peer's SYN is received, and ours has gone, is one the spec
allows. After a zero-window probe it may lie before the probe's octet
(ADR 0026). -/
theorem step_ackReply (h : Linked s t) (hs : s.synReceived = true) (hr : RoomOk s)
    (hgone : s.state = .synReceived → s.sndMax ≠ s.localSeqNo)
    (hm : t.receives (.ofRepr src dst repr) = true) :
    ∃ p, (s.ackReply cx src dst repr).2 = some p ∧
      Spec.Step kept t (label cx.now (.transmit p.toSpec))
        (offered t (s.scaledWindow.toNat <<< s.remoteWinShift.toNat)) := by
  obtain ⟨hc, hl, hss⟩ := ne_of_synReceived hs
  refine ⟨_, rfl, ?_⟩
  simp only [Spec.Step, label, Spec.next, Tcb.transmit]
  apply List.mem_append_right
  simp only [Tcb.receives, Bool.and_eq_true, beq_iff_eq, Spec.Packet.ofRepr] at hm
  have hsend : t.sends (Packet.toSpec ((s.ackReply cx src dst repr).2.get rfl)) = true := by
    simp [Tcb.sends, hm.1, hm.2, Packet.toSpec, Spec.Packet.ofRepr, Socket.ackReply, reply]
  -- Our shift is the spec's.
  have hshift : t.rcvShift = s.remoteWinShift.toNat := by
    by_cases hsr : s.state = .synReceived
    · obtain ⟨h1, h2, h3⟩ := h.scalesOffered hsr
      cases hw : s.remoteWinScale with
      | none => simp [Tcb.rcvShift, h1, hw, h2 hw]
      | some w => simp [Tcb.rcvShift, h1, hw, h3 (by simp [hw]) (hgone hsr)]
    · exact (h.scales hs (by cases hq : s.state <;> simp_all [synAcked])).2
  have hadv : t.advertise (s.scaledWindow.toNat <<< s.remoteWinShift.toNat)
      (2 ^ s.remoteWinShift.toNat) =
        some (offered t (s.scaledWindow.toNat <<< s.remoteWinShift.toNat)) := by
    have := hr.lt_offer
    rw [Tcb.advertise, h.rcvWnd hc hl, rcvWnd_eq hss, ite_eq_right (by omega)]
    simp only [offered, h.rcvWnd hc hl, rcvWnd_eq hss]
  have hempty : ByteArray.empty.toList = [] := by rw [ByteArray.toList_eq_bytes]; rfl
  have hmem : offered t (s.scaledWindow.toNat <<< s.remoteWinShift.toNat) ∈
      t.emitAck kept (Spec.Seg.ofRepr ((s.ackReply cx src dst repr).2.get rfl).segment) := by
    refine Tcb.mem_emitAck ?_ rfl rfl hempty rfl ?_ (by rw [hshift]; exact hadv)
    · rw [h.rcvNxt hc hl]; rfl
    · rw [(h.sndNxt hc hl).1, h.sndUna hc hl]
      exact h.ackSeq_ok hs
  have hst : t.emit kept (Packet.toSpec ((s.ackReply cx src dst repr).2.get rfl)).seg =
      t.emitAck kept (Spec.Seg.ofRepr ((s.ackReply cx src dst repr).2.get rfl).segment) := by
    have h1 := h.state
    simp only [Tcb.emit]
    cases hq : s.state <;> simp_all [State.toSpec] <;> rfl
  rw [← hst] at hmem
  exact (ite_eq_left hsend).symm ▸ hmem

/-- The engine takes a segment and answers it with an ACK: two steps of the
spec. -/
theorem simulates_ackReply {l : Spec.Label} (h : Linked s t) (hs : s.synReceived = true)
    (hr : RoomOk s) (hgone : s.state = .synReceived → s.sndMax ≠ s.localSeqNo)
    (hm : t.receives (.ofRepr src dst repr) = true) (hst : Spec.Step kept t₀ l t)
    (hi : (s.ackReply cx src dst repr).1.invariants.all (·.2) = true) :
    Simulates t₀ (l :: (s.ackReply cx src dst repr).2.toList.map fun p =>
      label cx.now (.transmit p.toSpec)) (s.ackReply cx src dst repr).1 := by
  obtain ⟨p, hp, hsend⟩ := step_ackReply (cx := cx) h hs hr hgone hm
  rw [hp]
  exact ⟨_, refines_iff.mpr { toLinked := h.ackReply hs hr, invariants := hi },
    .cons hst (.single hsend)⟩

/-- The relation does not read when the next challenge ACK may go. -/
theorem Linked.challengeTimer (h : Linked s t) (x : Instant) :
    Linked { s with challengeAckTimer := x } t := { h with }

/-- A challenge ACK goes, or it is too soon after the last and nothing does. -/
theorem simulates_challengeAckReply {l : Spec.Label} (h : Linked s t) (hs : s.synReceived = true)
    (hr : RoomOk s) (hgone : s.state = .synReceived → s.sndMax ≠ s.localSeqNo)
    (hm : t.receives (.ofRepr src dst repr) = true) (hst : Spec.Step kept t₀ l t)
    (hi : (s.challengeAckReply cx src dst repr).1.invariants.all (·.2) = true) :
    Simulates t₀ (l :: (s.challengeAckReply cx src dst repr).2.toList.map fun p =>
      label cx.now (.transmit p.toSpec)) (s.challengeAckReply cx src dst repr).1 := by
  by_cases hx : cx.now < s.challengeAckTimer
  · have he : s.challengeAckReply cx src dst repr = (s, none) := by
      simp only [challengeAckReply, hx, ↓reduceIte]
    rw [he] at hi ⊢
    exact .of_step { toLinked := h, invariants := hi } hst
  · obtain ⟨x, he⟩ : ∃ x, s.challengeAckReply cx src dst repr =
        ({ s with challengeAckTimer := x } : Socket).ackReply cx src dst repr :=
      ⟨cx.now + Duration.ofMillis 1000, by simp only [challengeAckReply, hx, ↓reduceIte]⟩
    rw [he] at hi ⊢
    have hs' : ({ s with challengeAckTimer := x } : Socket).synReceived = true := by
      simpa only [synReceived] using hs
    have hr' : RoomOk { s with challengeAckTimer := x } := hr.congr rfl rfl rfl rfl rfl
    exact simulates_ackReply (h.challengeTimer x) hs' hr' hgone hm hst hi

end Smollet.TCP.Socket
