import Smollet.Storage.AssemblerWellFormed

/-!
# Which offsets an assembler holds

`Covers cs o` says that the contigs `cs` hold the byte at offset `o`, and
`reach cs` is where the last of that data ends. `addThenRemoveFront_covers`
says what `addThenRemoveFront` does to both. The refinement proofs
(`Smollet.TCP.Refinement.Text`) need it: the spec holds octets by their
offset, not as contigs.

`Covers` recurses as `addTo` does, with each offset counted from the end of
the contig before. `ranges_any` and `ranges_end` tie it to `ranges`.
-/

namespace Smollet.Storage.Assembler

/-- Whether the contigs hold the byte at offset `o`. -/
def Covers : List Contig → Nat → Prop
  | [], _ => False
  | c :: rest, o => c.hole ≤ o ∧ o < c.total ∨ c.total ≤ o ∧ Covers rest (o - c.total)

@[simp] theorem covers_nil (o : Nat) : ¬ Covers [] o := id

theorem covers_cons (c : Contig) (rest : List Contig) (o : Nat) :
    Covers (c :: rest) o ↔ c.hole ≤ o ∧ o < c.total ∨ c.total ≤ o ∧ Covers rest (o - c.total) :=
  Iff.rfl

/-- Nothing is held from `reach` on. -/
theorem lt_reach_of_covers {cs : List Contig} {o : Nat} (h : Covers cs o) : o < reach cs := by
  induction cs generalizing o with
  | nil => exact absurd h (covers_nil o)
  | cons c rest ih =>
    rw [reach_cons]
    rcases h with h | ⟨h, hc⟩
    · omega
    · have := ih hc
      omega

/-! ## The ranges -/

theorem ranges_go_any {cs : List Contig} {pos o : Nat} :
    (ranges.go pos cs).any (fun (a, b) => a ≤ o && o < b) = true ↔
      pos ≤ o ∧ Covers cs (o - pos) := by
  induction cs generalizing pos with
  | nil => simp [ranges.go]
  | cons c rest ih =>
    simp only [ranges.go, List.any_cons, Bool.or_eq_true, ih, covers_cons, Bool.and_eq_true,
      decide_eq_true_eq, Nat.sub_sub, Contig.total]
    constructor
    · rintro (h | ⟨h, hc⟩)
      · exact ⟨by omega, .inl (by omega)⟩
      · exact ⟨by omega, .inr ⟨by omega, hc⟩⟩
    · rintro ⟨h, h' | ⟨h', hc⟩⟩
      · exact .inl (by omega)
      · exact .inr ⟨by omega, hc⟩

/-- One of the ranges holds the offsets `Covers` does. -/
theorem ranges_any (a : Assembler) (o : Nat) :
    a.ranges.any (fun (s, e) => s ≤ o && o < e) = true ↔ Covers a.contigs o := by
  rw [ranges, ranges_go_any]
  simp

theorem ranges_go_end (cs : List Contig) (pos : Nat) :
    ((ranges.go pos cs).getLast?.map (·.2)).getD pos = pos + reach cs := by
  induction cs generalizing pos with
  | nil => simp [ranges.go]
  | cons c rest ih =>
    have := ih (pos + c.total)
    simp only [ranges.go, List.getLast?_cons, reach_cons]
    cases h : (ranges.go (pos + c.total) rest).getLast? with
    | none => simp [h] at this ⊢; omega
    | some r => simp [h] at this ⊢; omega

/-- The last range ends at `reach`. -/
theorem ranges_end (a : Assembler) :
    (a.ranges.getLast?.map (·.2)).getD 0 = reach a.contigs := by
  simpa [ranges] using ranges_go_end a.contigs 0

/-! ## Adding -/

/-- Growing a contig that `[offset, offset + size)` starts in, or just
after, adds the range. -/
theorem covers_extend_absorb {offset size : Nat} {c : Contig} {rest : List Contig}
    (hl : c.hole ≤ offset) (hr : offset ≤ c.total) (o : Nat) :
    Covers (extend offset size (absorb offset size c rest)) o ↔
      Covers (c :: rest) o ∨ offset ≤ o ∧ o < offset + size := by
  induction rest generalizing c with
  | nil =>
    rw [absorb]
    simp only [extend]
    split <;> simp only [covers_cons, covers_nil, and_false, or_false, Contig.total] at * <;> omega
  | cons d rest ih =>
    simp only [absorb]
    split
    · rename_i h
      rw [ih (by simpa using hl) (by simp only [Contig.total] at hr ⊢; omega)]
      simp only [covers_cons, Contig.total, Nat.sub_sub] at *
      rw [show c.hole + (c.data + (d.hole + d.data)) = c.hole + c.data + (d.hole + d.data) by omega]
      by_cases hc : Covers rest (o - (c.hole + c.data + (d.hole + d.data))) <;>
        simp only [hc, and_true, and_false, or_false] <;> omega
    · rename_i h
      simp only [extend]
      split
      · simp only [covers_cons, Contig.total, Nat.sub_sub] at *
        rw [show c.hole + (c.data + (offset + size - (c.hole + c.data))) +
          (d.hole - (offset + size - (c.hole + c.data)) + d.data) =
            c.hole + c.data + (d.hole + d.data) by omega]
        by_cases hc : Covers rest (o - (c.hole + c.data + (d.hole + d.data))) <;>
          simp only [hc, and_true, and_false, or_false] <;> omega
      · simp only [covers_cons, Contig.total] at *
        by_cases hc : Covers rest (o - (c.hole + c.data) - (d.hole + d.data)) <;>
          simp only [hc, and_true, and_false, or_false] <;> omega

/-- `extend` after `absorb` reaches the end of the contigs or of the data
added, whichever is further. -/
theorem reach_extend_absorb {offset size : Nat} {c : Contig} {rest : List Contig} :
    reach (extend offset size (absorb offset size c rest)) =
      max (c.total + reach rest) (offset + size) := by
  induction rest generalizing c with
  | nil =>
    rw [absorb]
    simp only [extend]
    split <;> simp only [reach_cons, reach_nil, Contig.total] at * <;> omega
  | cons d rest ih =>
    simp only [absorb]
    split
    · rw [ih]
      simp only [reach_cons, Contig.total]
      omega
    · simp only [extend]
      split <;> simp only [reach_cons, Contig.total] at * <;> omega

/-- `addTo` adds the range, and nothing else. -/
theorem addTo_covers {capacity offset size seen : Nat} {cs r : List Contig}
    (h : addTo capacity offset size seen cs = .ok r) :
    (∀ o, Covers r o ↔ Covers cs o ∨ offset ≤ o ∧ o < offset + size) ∧
      reach r = max (reach cs) (offset + size) := by
  induction cs generalizing offset seen r with
  | nil =>
    simp only [addTo] at h
    split at h
    · cases h
    · cases h
      exact ⟨fun o => by simp [covers_cons, Contig.total], by simp [Contig.total]⟩
  | cons c rest ih =>
    simp only [addTo] at h
    split at h
    · split at h
      · split at h
        · split at h
          · cases h
          · cases h
            refine ⟨fun o => ?_, by simp only [reach_cons, Contig.total] at *; omega⟩
            simp only [covers_cons, Contig.total, Nat.sub_sub] at *
            rw [show offset + size + (c.hole - (offset + size) + c.data) = c.hole + c.data by omega]
            by_cases hc : Covers rest (o - (c.hole + c.data)) <;>
              simp only [hc, and_true, and_false, or_false] <;> omega
        · cases h
          rename_i hle hlt hge
          have ht : (⟨offset, c.total - offset⟩ : Contig).total = c.total := by
            simp only [Contig.total] at *; omega
          refine ⟨fun o => ?_, by rw [reach_extend_absorb, ht, reach_cons]⟩
          rw [covers_extend_absorb (by simp) (by omega)]
          simp only [covers_cons, ht]
          by_cases hc : Covers rest (o - c.total) <;>
            simp only [hc, and_true, and_false, or_false] <;>
            simp only [Contig.total] at * <;> omega
      · cases h
        exact ⟨covers_extend_absorb (by omega) (by omega), by rw [reach_extend_absorb, reach_cons]⟩
    · cases hr : addTo capacity (offset - c.total) size (seen + 1) rest with
      | error e => simp [hr, Functor.map, Except.map] at h
      | ok r' =>
        simp only [hr, Functor.map, Except.map, Except.ok.injEq] at h
        subst h
        obtain ⟨h₁, h₂⟩ := ih hr
        refine ⟨fun o => ?_, by simp only [reach_cons]; omega⟩
        simp only [covers_cons, h₁]
        by_cases hc : Covers rest (o - c.total) <;>
          simp only [hc, and_true, and_false, or_false, true_or, false_or] <;>
          simp only [Contig.total] at * <;> omega

/-! ## Taking the front off -/

/-- `removeFront` takes off the bytes held from offset 0 on. The offsets of
the bytes left are then counted from where that run ended. -/
theorem removeFront_covers (a : Assembler) :
    (∀ o < a.removeFront.2, Covers a.contigs o) ∧
      (∀ o, Covers a.removeFront.1.contigs o ↔ Covers a.contigs (o + a.removeFront.2)) ∧
      reach a.removeFront.1.contigs + a.removeFront.2 = reach a.contigs := by
  simp only [removeFront]
  split
  · rename_i c rest hcs
    split
    · rename_i h0
      simp only [hcs, covers_cons, reach_cons, Contig.total, h0, Nat.zero_add]
      refine ⟨fun o ho => .inl ⟨by omega, ho⟩, fun o => ?_, by omega⟩
      rw [Nat.add_sub_cancel]
      constructor
      · exact fun h => .inr ⟨by omega, h⟩
      · rintro (h | h)
        · omega
        · exact h.2
    · simp [hcs]
  · simp

/-- What `addThenRemoveFront` does to the offsets held. `a` and the data
added hold every offset below `n`, the count it returns. What `a'` holds is
the rest of them, counted from `n`. -/
theorem addThenRemoveFront_covers {a a' : Assembler} {offset size n : Nat} (hs : 0 < size)
    (h : a.addThenRemoveFront offset size = .ok (a', n)) :
    (∀ o < n, Covers a.contigs o ∨ offset ≤ o ∧ o < offset + size) ∧
      (∀ o, Covers a'.contigs o ↔
        Covers a.contigs (o + n) ∨ offset ≤ o + n ∧ o + n < offset + size) ∧
      reach a'.contigs + n = max (reach a.contigs) (offset + size) := by
  have hadd (h : removeFront <$> a.add offset size = .ok (a', n)) :
      (∀ o < n, Covers a.contigs o ∨ offset ≤ o ∧ o < offset + size) ∧
        (∀ o, Covers a'.contigs o ↔
          Covers a.contigs (o + n) ∨ offset ≤ o + n ∧ o + n < offset + size) ∧
        reach a'.contigs + n = max (reach a.contigs) (offset + size) := by
    simp only [add, Nat.ne_of_gt hs, ↓reduceIte] at h
    cases hr : addTo a.capacity offset size 0 a.contigs with
    | error e => simp [hr, Functor.map, Except.map] at h
    | ok r =>
      simp only [hr, Functor.map, Except.map, Except.ok.injEq] at h
      obtain ⟨h₁, h₂⟩ := addTo_covers hr
      obtain ⟨h₃, h₄, h₅⟩ := removeFront_covers { a with contigs := r }
      rw [h] at h₃ h₄ h₅
      exact ⟨fun o ho => (h₁ o).mp (h₃ o ho), fun o => (h₄ o).trans (h₁ _), h₅.trans h₂⟩
  simp only [addThenRemoveFront] at h
  split at h
  · rename_i c rest hcs
    split at h
    · -- Text at offset 0 that ends inside the first hole is taken at once.
      rename_i hc
      obtain ⟨rfl, hc⟩ := hc
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨fun o ho => .inr (by omega), fun o => ?_, ?_⟩
      · simp only [hcs, covers_cons, Contig.total]
        rw [show o + size - (c.hole + c.data) = o - (c.hole - size + c.data) by omega]
        by_cases hr : Covers rest (o - (c.hole - size + c.data)) <;>
          simp only [hr, and_true, and_false, or_false] <;> omega
      · simp only [hcs, reach_cons, Contig.total]
        omega
    · exact hadd h
  · exact hadd h

/-! ## Text that is refused, and none at all -/

/-- Data at offset 0 is never refused, if there is room for one contig.
An assembler with a capacity of 0 has no such room, so it refuses that data
too. -/
theorem addThenRemoveFront_error {a : Assembler} {offset size : Nat} {e : TooManyHoles}
    (hcap : 0 < a.capacity) (h : a.addThenRemoveFront offset size = .error e) : offset ≠ 0 := by
  rintro rfl
  simp only [addThenRemoveFront, add] at h
  split at h
  · rename_i c rest hcs
    split at h
    · cases h
    · rename_i hc
      simp only [true_and] at hc
      simp only [hcs, addTo] at h
      repeat' split at h
      all_goals first | omega | cases h
  · rename_i hcs
    simp only [hcs, addTo] at h
    repeat' split at h
    all_goals first | omega | cases h

/-- Adding nothing to a well-formed assembler succeeds and removes nothing. -/
theorem addThenRemoveFront_zero {a : Assembler} (h : a.wellFormed) (offset : Nat) :
    a.addThenRemoveFront offset 0 = .ok (a, 0) := by
  have hc := ((wellFormed_iff a).mp h).2
  obtain ⟨cap, cs⟩ := a
  cases cs with
  | nil => rfl
  | cons c rest =>
    have := (hc c (by simp)).2
    simp only [addThenRemoveFront, add, ↓reduceIte, removeFront, Functor.map, Except.map, pure,
      Except.pure, Nat.ne_of_gt this, Nat.sub_zero]
    split <;> rfl

theorem capacity_addThenRemoveFront {a a' : Assembler} {offset size n : Nat}
    (h : a.addThenRemoveFront offset size = .ok (a', n)) : a'.capacity = a.capacity := by
  have hrem (b : Assembler) : b.removeFront.1.capacity = b.capacity := by
    simp only [removeFront]; repeat' split
    all_goals rfl
  have hadd (h : removeFront <$> a.add offset size = .ok (a', n)) : a'.capacity = a.capacity := by
    cases hb : a.add offset size with
    | error e => simp [hb, Functor.map, Except.map] at h
    | ok b =>
      simp only [hb, Functor.map, Except.map, Except.ok.injEq] at h
      have h₁ : a' = b.removeFront.1 := by rw [h]
      rw [h₁, hrem]
      simp only [add] at hb
      split at hb
      · cases hb; rfl
      · cases hr : addTo a.capacity offset size 0 a.contigs with
        | error e => simp [hr, Functor.map, Except.map] at hb
        | ok r =>
          simp only [hr, Functor.map, Except.map, Except.ok.injEq] at hb
          rw [← hb]
  simp only [addThenRemoveFront] at h
  split at h
  · split at h
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1]
    · exact hadd h
  · exact hadd h

end Smollet.Storage.Assembler
