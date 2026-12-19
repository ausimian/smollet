import Smollet.Storage.Assembler

/-!
# Assemblers stay well formed

`clear` and `addThenRemoveFront`, the operations the socket uses, keep an
assembler `wellFormed`. The step invariant `assemblerWellFormed` follows
from these.

`add` alone keeps less: data may arrive at offset 0, leaving the first
contig without a hole, and `removeFront` then takes that contig away. So the
lemmas about `addTo` keep every contig's data, the holes of all but the
first, and the first's hole only when the data added is past offset 0.
-/

namespace Smollet.Storage.Assembler

theorem wellFormed_iff (a : Assembler) :
    a.wellFormed ↔ a.contigs.length ≤ a.capacity ∧ ∀ c ∈ a.contigs, 0 < c.data ∧ 0 < c.hole := by
  simp [wellFormed]

/-! ## Absorbing and extending -/

/-- `absorb` keeps the hole, grows the data, and returns some of the
contigs it was given, the first of which, if any, `[offset, offset + size)`
does not reach. -/
theorem absorb_spec {offset size : Nat} {c c' : Contig} {rest rest' : List Contig}
    (h : absorb offset size c rest = (c', rest')) :
    c'.hole = c.hole ∧ c.data ≤ c'.data ∧ rest'.length ≤ rest.length ∧
      (∀ d ∈ rest', d ∈ rest) ∧ ∀ d ∈ rest'.head?, offset + size < c'.total + d.hole := by
  induction rest generalizing c with
  | nil =>
    simp only [absorb, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | cons d rest ih =>
    simp only [absorb] at h
    split at h
    · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := ih h
      refine ⟨h₁, ?_, ?_, fun x hx => List.mem_cons_of_mem _ (h₄ x hx), h₅⟩
      · simp only at h₂; omega
      · simp only [List.length_cons]; omega
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨rfl, Nat.le_refl _, Nat.le_refl _, fun _ hx => hx, ?_⟩
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq']
      omega

/-- `extend` after `absorb` gives a first contig with `c`'s hole and data,
followed by no more contigs than followed `c`, each with data and a hole. -/
theorem extend_absorb_spec {offset size : Nat} {c : Contig} {rest : List Contig}
    (hdata : 0 < c.data) (hrest : ∀ d ∈ rest, 0 < d.data ∧ 0 < d.hole) :
    ∃ c' rest', extend offset size (absorb offset size c rest) = c' :: rest' ∧
      c'.hole = c.hole ∧ 0 < c'.data ∧ rest'.length ≤ rest.length ∧
      ∀ d ∈ rest', 0 < d.data ∧ 0 < d.hole := by
  generalize hab : absorb offset size c rest = r
  obtain ⟨c₁, r₁⟩ := r
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := absorb_spec hab
  have hr₁ : ∀ d ∈ r₁, 0 < d.data ∧ 0 < d.hole := fun d hd => hrest d (h₄ d hd)
  simp only [extend]
  split
  · cases r₁ with
    | nil => exact ⟨_, [], rfl, h₁, by simp only; omega, Nat.zero_le _, by simp⟩
    | cons d r₂ =>
      refine ⟨_, _, rfl, h₁, by simp only; omega, h₃, ?_⟩
      have hd := hr₁ d (List.mem_cons_self ..)
      have hstop := h₅ d (by simp)
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp only [Contig.total] at hstop ⊢
        omega
      · exact hr₁ x (List.mem_cons_of_mem _ hx)
  · exact ⟨_, _, rfl, h₁, by omega, h₃, hr₁⟩

/-! ## Adding -/

/-- What `addTo` keeps: the contigs fit the capacity, each has data, each but
the first has a hole, and so does the first if it had one and the data added
is past offset 0. -/
theorem addTo_spec {capacity offset size seen : Nat} {cs r : List Contig} (hsize : 0 < size)
    (h : addTo capacity offset size seen cs = .ok r) (hlen : seen + cs.length ≤ capacity)
    (hdata : ∀ c ∈ cs, 0 < c.data) (htail : ∀ c ∈ cs.tail, 0 < c.hole) :
    seen + r.length ≤ capacity ∧ (∀ c ∈ r, 0 < c.data) ∧ (∀ c ∈ r.tail, 0 < c.hole) ∧
      (0 < offset → (∀ c ∈ cs.head?, 0 < c.hole) → ∀ c ∈ r.head?, 0 < c.hole) := by
  induction cs generalizing offset seen r with
  | nil =>
    simp only [addTo] at h
    split at h
    · cases h
    · cases h
      simp only [List.length_cons, List.length_nil, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq, List.tail_cons, List.head?_cons, Option.mem_def, Option.some.injEq,
        forall_eq']
      exact ⟨by omega, hsize, by simp, fun ho _ => ho⟩
  | cons c rest ih =>
    simp only [List.mem_cons, forall_eq_or_imp, List.tail_cons] at hdata htail
    have hrest : ∀ d ∈ rest, 0 < d.data ∧ 0 < d.hole := fun d hd => ⟨hdata.2 d hd, htail d hd⟩
    simp only [List.length_cons] at hlen
    simp only [addTo] at h
    split at h
    · split at h
      · split at h
        · split at h
          · cases h
          · cases h
            simp only [List.length_cons, List.mem_cons, forall_eq_or_imp, List.tail_cons,
              List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq']
            refine ⟨by omega, ⟨hsize, hdata.1, hdata.2⟩, ⟨by omega, htail⟩,
              fun ho _ => ho⟩
        · cases h
          have hc : 0 < (⟨offset, c.total - offset⟩ : Contig).data := by
            show 0 < c.hole + c.data - offset
            omega
          obtain ⟨c', rest', he, hh, hd, hl, hr⟩ := extend_absorb_spec (offset := offset)
            (size := size) hc hrest
          rw [he]
          simp only [List.length_cons, List.mem_cons, forall_eq_or_imp, List.tail_cons,
            List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq']
          exact ⟨by omega, ⟨hd, fun d hd => (hr d hd).1⟩, fun d hd => (hr d hd).2,
            fun ho _ => hh ▸ ho⟩
      · cases h
        obtain ⟨c', rest', he, hh, hd, hl, hr⟩ := extend_absorb_spec (offset := offset)
          (size := size) hdata.1 hrest
        rw [he]
        simp only [List.length_cons, List.mem_cons, forall_eq_or_imp, List.tail_cons,
          List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq', List.head?_cons] at *
        exact ⟨by omega, ⟨hd, fun d hd => (hr d hd).1⟩, fun d hd => (hr d hd).2,
          fun _ hc => hh ▸ hc⟩
    · cases hr : addTo capacity (offset - c.total) size (seen + 1) rest with
      | error e => simp [hr, Functor.map, Except.map] at h
      | ok r' =>
        simp only [hr, Functor.map, Except.map, Except.ok.injEq] at h
        subst h
        have hrest' : ∀ d ∈ rest.tail, 0 < d.hole := fun d hd =>
          htail d (List.mem_of_mem_tail hd)
        obtain ⟨h₁, h₂, h₃, h₄⟩ := ih hr (by omega) hdata.2 hrest'
        have hhead : ∀ d ∈ rest.head?, 0 < d.hole := fun d hd =>
          htail d (List.mem_of_mem_head? hd)
        have h₄ := h₄ (by omega) hhead
        simp only [List.length_cons, List.mem_cons, forall_eq_or_imp, List.tail_cons,
          List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq']
        refine ⟨by omega, ⟨hdata.1, h₂⟩, ?_, fun _ hc => hc⟩
        intro d hd
        cases r' with
        | nil => simp at hd
        | cons e r'' =>
          simp only [List.mem_cons] at hd
          rcases hd with rfl | hd
          · exact h₄ d (by simp)
          · exact h₃ d (by simpa using hd)

/-- `add` keeps the contigs within the capacity, each with data and each but
the first with a hole. -/
theorem add_spec {a a' : Assembler} {offset size : Nat} (h : a.add offset size = .ok a')
    (hlen : a.contigs.length ≤ a.capacity) (hdata : ∀ c ∈ a.contigs, 0 < c.data)
    (htail : ∀ c ∈ a.contigs.tail, 0 < c.hole) :
    a'.capacity = a.capacity ∧ a'.contigs.length ≤ a'.capacity ∧
      (∀ c ∈ a'.contigs, 0 < c.data) ∧ ∀ c ∈ a'.contigs.tail, 0 < c.hole := by
  simp only [add] at h
  split at h
  · cases h
    exact ⟨rfl, hlen, hdata, htail⟩
  · cases hr : addTo a.capacity offset size 0 a.contigs with
    | error e => simp [hr, Functor.map, Except.map] at h
    | ok r =>
      simp only [hr, Functor.map, Except.map, Except.ok.injEq] at h
      subst h
      obtain ⟨h₁, h₂, h₃, -⟩ := addTo_spec (by omega) hr (by omega) hdata htail
      exact ⟨rfl, by simpa using h₁, h₂, h₃⟩

/-- `removeFront` after `add` leaves a well-formed assembler. -/
theorem wellFormed_removeFront {a : Assembler} (hlen : a.contigs.length ≤ a.capacity)
    (hdata : ∀ c ∈ a.contigs, 0 < c.data) (htail : ∀ c ∈ a.contigs.tail, 0 < c.hole) :
    a.removeFront.1.wellFormed := by
  rw [wellFormed_iff]
  simp only [removeFront]
  split
  · rename_i c rest hcs
    simp only [hcs, List.length_cons, List.mem_cons, forall_eq_or_imp, List.tail_cons]
      at hlen hdata htail
    split
    · dsimp only
      exact ⟨by omega, fun d hd => ⟨hdata.2 d hd, htail d hd⟩⟩
    · rename_i hc
      simp only [hcs, List.length_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨hlen, ⟨hdata.1, by omega⟩, fun d hd => ⟨hdata.2 d hd, htail d hd⟩⟩
  · rename_i hcs
    simp [hcs]

/-! ## What the socket uses -/

@[simp] theorem wellFormed_clear (a : Assembler) : a.clear.wellFormed := by
  simp [wellFormed, clear]

@[simp] theorem wellFormed_new (capacity : Nat) : (new capacity).wellFormed := by
  simp [wellFormed, new]

/-- Data that leaves an empty assembler empty was all at offset 0, and is
all removed. -/
theorem addThenRemoveFront_empty {a a' : Assembler} {offset size n : Nat}
    (ha : a.contigs = []) (hs : 0 < size) (h : a.addThenRemoveFront offset size = .ok (a', n))
    (ha' : a'.contigs = []) : offset = 0 ∧ n = size := by
  simp only [addThenRemoveFront, ha, add, Nat.ne_of_gt hs, ite_false, addTo] at h
  split at h
  · simp [Functor.map, Except.map, throw, throwThe, MonadExceptOf.throw] at h
  · simp only [pure, Except.pure, Functor.map, Except.map, Except.ok.injEq, removeFront] at h
    split at h
    · simp_all
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp at ha'

/-- `addThenRemoveFront` keeps an assembler well formed. -/
theorem wellFormed_addThenRemoveFront {a a' : Assembler} {offset size n : Nat}
    (ha : a.wellFormed) (h : a.addThenRemoveFront offset size = .ok (a', n)) :
    a'.wellFormed := by
  rw [wellFormed_iff] at ha
  obtain ⟨hlen, hc⟩ := ha
  have hdata : ∀ c ∈ a.contigs, 0 < c.data := fun c h => (hc c h).1
  have htail : ∀ c ∈ a.contigs.tail, 0 < c.hole := fun c h => (hc c (List.mem_of_mem_tail h)).2
  have hadd : ∀ a'', a.add offset size = .ok a'' → a''.removeFront.1.wellFormed := by
    intro a'' hadd
    obtain ⟨-, h₂, h₃, h₄⟩ := add_spec hadd hlen hdata htail
    exact wellFormed_removeFront h₂ h₃ h₄
  have hmap : ∀ r : Except TooManyHoles Assembler,
      (∀ a'', r = .ok a'' → a''.removeFront.1.wellFormed) →
      removeFront <$> r = .ok (a', n) → a'.wellFormed := by
    intro r hr h
    cases r with
    | error e => cases h
    | ok a'' =>
      simp only [Functor.map, Except.map, Except.ok.injEq] at h
      have := hr a'' rfl
      rwa [h] at this
  simp only [addThenRemoveFront] at h
  split at h
  · rename_i c rest hcs
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      rw [wellFormed_iff]
      simp only [hcs, List.length_cons, List.mem_cons, forall_eq_or_imp] at hlen hc ⊢
      exact ⟨hlen, ⟨hc.1.1, by omega⟩, hc.2⟩
    · exact hmap _ hadd h
  · exact hmap _ hadd h

/-! ## How far the data reaches

The contigs' totals add up to the offset where the last data ends. Adding
data reaches no further than the data does, and `removeFront` takes off what
it removes. -/

/-- Where the last data held ends. -/
def reach (cs : List Contig) : Nat := (cs.map Contig.total).sum

@[simp] theorem reach_nil : reach [] = 0 := rfl

@[simp] theorem reach_cons (c : Contig) (cs : List Contig) :
    reach (c :: cs) = c.total + reach cs := by
  simp [reach]

/-- `absorb` moves totals into `c` without changing their sum. -/
theorem absorb_reach {offset size : Nat} {c c' : Contig} {rest rest' : List Contig}
    (h : absorb offset size c rest = (c', rest')) : c'.total + reach rest' = c.total + reach rest := by
  induction rest generalizing c with
  | nil =>
    simp only [absorb, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | cons d rest ih =>
    simp only [absorb] at h
    split at h
    · have := ih h
      simp only [Contig.total, reach_cons] at this ⊢
      omega
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl

/-- `extend` after `absorb` reaches no further than the data or the contigs
did. -/
theorem extend_reach {offset size : Nat} {c : Contig} {rest : List Contig}
    (h : ∀ d ∈ rest.head?, offset + size < c.total + d.hole) :
    reach (extend offset size (c, rest)) ≤ max (c.total + reach rest) (offset + size) := by
  simp only [extend]
  split
  · split
    · rename_i d rest' _
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq'] at h
      simp only [reach_cons, Contig.total] at h ⊢
      omega
    · simp only [reach_cons, reach_nil, Contig.total]
      omega
  · simp only [reach_cons]
    omega

theorem addTo_reach {capacity offset size seen : Nat} {cs r : List Contig}
    (h : addTo capacity offset size seen cs = .ok r) :
    reach r ≤ max (reach cs) (offset + size) := by
  induction cs generalizing offset seen r with
  | nil =>
    simp only [addTo] at h
    split at h
    · cases h
    · cases h
      simp [Contig.total]
  | cons c rest ih =>
    simp only [addTo] at h
    split at h
    · split at h
      · split at h
        · split at h
          · cases h
          · cases h
            simp only [reach_cons, Contig.total] at *
            omega
        · cases h
          rename_i hle hlt _
          generalize hab : absorb offset size ⟨offset, c.total - offset⟩ rest = ab
          obtain ⟨c', rest'⟩ := ab
          have hr := absorb_reach hab
          have hs := (absorb_spec hab).2.2.2.2
          have := extend_reach (c := c') (rest := rest') hs
          simp only [reach_cons, Contig.total] at hr this ⊢
          omega
      · cases h
        generalize hab : absorb offset size c rest = ab
        obtain ⟨c', rest'⟩ := ab
        have hr := absorb_reach hab
        have hs := (absorb_spec hab).2.2.2.2
        have := extend_reach (c := c') (rest := rest') hs
        simp only [reach_cons] at hr this ⊢
        omega
    · cases hr : addTo capacity (offset - c.total) size (seen + 1) rest with
      | error e => simp [hr, Functor.map, Except.map] at h
      | ok r' =>
        simp only [hr, Functor.map, Except.map, Except.ok.injEq] at h
        subst h
        have := ih hr
        simp only [reach_cons]
        omega

/-- What `addThenRemoveFront` leaves, with what it removes, reaches no
further than the data or the contigs did. -/
theorem addThenRemoveFront_reach {a a' : Assembler} {offset size n : Nat}
    (h : a.addThenRemoveFront offset size = .ok (a', n)) :
    reach a'.contigs + n ≤ max (reach a.contigs) (offset + size) := by
  have hrem : ∀ b : Assembler, reach b.removeFront.1.contigs + b.removeFront.2 =
      reach b.contigs := by
    intro b
    simp only [removeFront]
    split
    · rename_i c rest hcs
      split
      · rename_i h0
        simp only [hcs, reach_cons, Contig.total, h0]
        omega
      · simp
    · simp
  have hadd : ∀ b, a.add offset size = .ok b → reach b.contigs ≤ max (reach a.contigs)
      (offset + size) := by
    intro b hb
    simp only [add] at hb
    split at hb
    · cases hb
      omega
    · cases hr : addTo a.capacity offset size 0 a.contigs with
      | error e => simp [hr, Functor.map, Except.map] at hb
      | ok r =>
        simp only [hr, Functor.map, Except.map, Except.ok.injEq] at hb
        subst hb
        exact addTo_reach hr
  have hmap : ∀ r : Except TooManyHoles Assembler,
      (∀ b, r = .ok b → reach b.contigs ≤ max (reach a.contigs) (offset + size)) →
      removeFront <$> r = .ok (a', n) → reach a'.contigs + n ≤ max (reach a.contigs)
        (offset + size) := by
    intro r hr h
    cases r with
    | error e => cases h
    | ok b =>
      simp only [Functor.map, Except.map, Except.ok.injEq] at h
      have := hr b rfl
      have := hrem b
      rw [h] at this
      dsimp only at this
      omega
  simp only [addThenRemoveFront] at h
  split at h
  · rename_i c rest hcs
    split at h
    · rename_i hc
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [hcs, reach_cons, Contig.total]
      omega
    · exact hmap _ hadd h
  · exact hmap _ hadd h

end Smollet.Storage.Assembler
