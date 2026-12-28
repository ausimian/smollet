import Smollet.Spec.Arrive

/-!
# What the spec lets a TCB send

`Tcb.mem_emitAck` is for an ACK alone. These are for text, our FIN, and a
keep-alive.
-/

namespace Smollet.Spec

variable {rs : List Relaxation} {t : Tcb}

/-- Text, our FIN, or both. `off` is how far past SND.UNA it starts. -/
theorem Tcb.mem_emitAck_text {seg : Seg} {off w wnd : Nat}
    (hack : seg.ack = some t.rcvNxt) (hm : seg.mss = none) (hs : seg.wscale = none)
    (hsync : t.state.synchronized = true) (hsyn : t.synAcked = true)
    (hseq : seg.seq = t.sndUna.add off) (hoff : off ≤ SeqNum.dist t.sndUna t.sndNxt)
    (hsent : SeqNum.dist t.sndUna t.sndNxt < 2 ^ 31)
    (htext : seg.text = (t.sendQueue.drop off).take seg.text.length)
    (hlen : off + seg.text.length ≤ t.sendQueue.length)
    (hsome : seg.text.length ≠ 0 ∨ seg.fin = true)
    (hfin : seg.fin = true → t.state.finQueued = true ∧
      off + seg.text.length = t.sendQueue.length)
    (hmss : seg.text.length ≤ t.sndMss) (hwnd : t.sndWnd = some w)
    (hwin : off + (seg.text.length + if seg.fin then 1 else 0) ≤ SeqNum.dist t.sndUna t.sndNxt ∨
      off + (seg.text.length + if seg.fin then 1 else 0) ≤ w ∨
      w = 0 ∧ seg.text.length + (if seg.fin then 1 else 0) = 1 ∧
        off = SeqNum.dist t.sndUna t.sndNxt)
    (hadv : ¬seg.wnd.toNat <<< t.rcvShift + 2 ^ t.rcvShift ≤ t.rcvWnd)
    (hn : wnd = max t.rcvWnd (seg.wnd.toNat <<< t.rcvShift)) :
    { t with
      sndNxt := t.sndUna.add (max (SeqNum.dist t.sndUna t.sndNxt)
        (off + (seg.text.length + if seg.fin then 1 else 0)))
      rcvWnd := wnd } ∈ t.emitAck rs seg := by
  have hd : SeqNum.dist t.sndUna seg.seq = off := by
    rw [hseq, SeqNum.dist_add]; omega
  have hds : t.dataStart = t.sndUna := by simp [Tcb.dataStart, hsyn]
  -- It is no keep-alive.
  have hka : (seg.seq == t.sndNxt.sub 1 && t.sndUna == t.sndNxt) = false := by
    rw [Bool.and_eq_false_iff]
    by_cases hu : t.sndUna = t.sndNxt
    · left
      rw [beq_eq_false_iff_ne, ← hu, SeqNum.sub_one]
      intro he
      have h0 := SeqNum.dist_self t.sndUna
      rw [← hu, h0] at hoff
      rw [he, SeqNum.dist_self_add] at hd
      omega
    · right; simpa using hu
  have hk : (seg.seq == t.sndNxt.sub 1 && !seg.fin &&
      decide (seg.text.length ≤ 1) && t.sndUna == t.sndNxt) = false := by
    simp only [Bool.and_eq_false_iff] at hka ⊢
    rcases hka with h | h <;> simp [h]
  have hnxt : t.sndNxt = t.sndUna.add (SeqNum.dist t.sndUna t.sndNxt) := SeqNum.eq_add_dist _ _
  have hq : (decide (off ≤ SeqNum.dist t.sndUna t.sndNxt) &&
      (seg.text.length == 0 || decide (off + seg.text.length ≤ t.sendQueue.length)) &&
      seg.text == (t.sendQueue.drop off).take seg.text.length &&
      (seg.text.length != 0 || seg.fin || seg.seq == t.sndNxt)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne]
    exact ⟨⟨⟨hoff, .inr hlen⟩, beq_iff_eq.mpr htext⟩, .inl hsome⟩
  have hf : (!seg.fin || (t.state.finQueued &&
      off + seg.text.length == t.sendQueue.length)) = true := by
    cases hb : seg.fin
    · rfl
    · simp [hfin hb]
  have hwin' : (decide (off + (seg.text.length + if seg.fin then 1 else 0) ≤
        SeqNum.dist t.sndUna t.sndNxt) ||
      decide (SeqNum.dist t.sndUna t.sndUna + off +
        (seg.text.length + if seg.fin then 1 else 0) ≤ w) ||
      (some w == some 0 && (seg.text.length + if seg.fin then 1 else 0) == 1 &&
        off == SeqNum.dist t.sndUna t.sndNxt)) = true := by
    simp only [SeqNum.dist_self, Nat.zero_add, Bool.or_eq_true, decide_eq_true_eq,
      Bool.and_eq_true, beq_iff_eq, Option.some.injEq]
    rcases hwin with h | h | ⟨h1, h2, h3⟩
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr ⟨⟨h1, h2⟩, h3⟩
  subst hn
  simp only [Tcb.emitAck, hack, hm, hs, hds, hd, hwnd, hsync, bne_self_eq_false,
    Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Option.getD_some,
    Bool.true_and]
  generalize (seg.text.length + if seg.fin then 1 else 0) = l at hwin' ⊢
  simp only [hk, hq, hf, hwin', hmss, decide_true, Bool.and_self, Bool.or_true, Bool.not_false,
    Bool.true_and, ↓reduceIte, decide_eq_true_eq]
  split
  · rename_i hlt
    rw [Nat.max_eq_right (Nat.le_of_lt hlt)]
    simp only [Tcb.advertise, Tcb.rcvShift] at hadv ⊢
    simp [hadv]
  · rename_i hlt
    rw [Nat.max_eq_left (Nat.le_of_not_lt hlt), ← hnxt]
    simp [Tcb.advertise, hadv, hwnd]

/-- A keep-alive: at SND.NXT − 1, with an octet or without. -/
theorem Tcb.mem_emitAck_keepAlive {seg : Seg} {wnd : Nat}
    (hack : seg.ack = some t.rcvNxt) (hm : seg.mss = none) (hs : seg.wscale = none)
    (hsync : t.state.synchronized = true) (hfin : seg.fin = false)
    (hseq : seg.seq = t.sndNxt.sub 1) (hn : seg.text.length ≤ 1) (hu : t.sndUna = t.sndNxt)
    (hadv : ¬seg.wnd.toNat <<< t.rcvShift + 2 ^ t.rcvShift ≤ t.rcvWnd)
    (hw : wnd = max t.rcvWnd (seg.wnd.toNat <<< t.rcvShift)) :
    { t with rcvWnd := wnd } ∈ t.emitAck rs seg := by
  subst hw
  simp only [Tcb.emitAck, hack, hm, hs, hsync, hfin, hseq, hu, hn, bne_self_eq_false,
    Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    Bool.not_false, Bool.and_self, decide_true, Bool.true_or, Bool.not_true, Bool.false_and,
    Tcb.advertise, hadv, Option.toList_some, List.mem_singleton]

theorem Steps.append {t t₁ t₂ : Tcb} {ls ls' : List Label} (h : Steps rs t ls t₁)
    (h' : Steps rs t₁ ls' t₂) : Steps rs t (ls ++ ls') t₂ := by
  induction h with
  | nil => exact h'
  | cons hs _ ih => exact .cons hs (ih h')

end Smollet.Spec
