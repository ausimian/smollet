/-!
# TCP sequence numbers

A sequence number is a 32-bit value compared modulo 2³², as in smoltcp's
`SeqNumber`: `a < b` when the wrapping difference `a - b`, read as a signed
32-bit integer, is negative.

This comparison is **not** a total order. It is not transitive over long
distances, and when two numbers are exactly 2³¹ apart each is less than the
other. For the same reason Rust's `a > b` is not `b < a`: at exactly 2³¹
apart, `a < b` and `b < a` both hold but `a > b` and `b > a` do not. So
`sgt` and `sge` are defined directly from smoltcp's `partial_cmp`, not by
flipping `slt` and `sle`; ports of smoltcp code must use the one matching the
Rust operator. `SeqNum` therefore has no `LT`/`LE`/`Ord` instances that tactics
would assume to be lawful. The named functions `slt`/`sle` are characterised
through `dist`, the forward distance, and the transitivity lemmas carry an
explicit "within 2³¹" hypothesis.
-/

namespace Smollet

/-- A TCP sequence number. -/
structure SeqNum where
  val : UInt32
  deriving DecidableEq, Repr, Inhabited, Hashable

namespace SeqNum

/-- Advance by `n`. smoltcp panics when `n > 2³¹ - 1`; callers keep within that. -/
@[inline] def add (s : SeqNum) (n : Nat) : SeqNum := ⟨s.val + UInt32.ofNat n⟩

/-- Step back by `n`. -/
@[inline] def sub (s : SeqNum) (n : Nat) : SeqNum := ⟨s.val - UInt32.ofNat n⟩

/-- The forward distance from `a` to `b`, in `[0, 2³²)`. -/
@[inline] def dist (a b : SeqNum) : Nat := (b.val - a.val).toNat

/-- smoltcp's `a - b` for sequence numbers: the forward distance from `b` to `a`.
smoltcp panics when that is "negative"; callers ensure `sle b a`. -/
@[inline] def diff (a b : SeqNum) : Nat := dist b a

/-- `a < b` in sequence space: the signed wrapping difference `a - b` is negative. -/
@[inline] def slt (a b : SeqNum) : Bool := 2 ^ 31 ≤ (a.val - b.val).toNat

/-- `a ≤ b` in sequence space. -/
@[inline] def sle (a b : SeqNum) : Bool := a == b || slt a b

/-- `a > b` in sequence space: the signed wrapping difference `a - b` is positive. -/
@[inline] def sgt (a b : SeqNum) : Bool :=
  let d := (a.val - b.val).toNat
  0 < d && d < 2 ^ 31

/-- `a ≥ b` in sequence space: the signed wrapping difference `a - b` is non-negative. -/
@[inline] def sge (a b : SeqNum) : Bool := (a.val - b.val).toNat < 2 ^ 31

/-- smoltcp's `SeqNumber::max`: `if self > rhs { self } else { rhs }`. -/
@[inline] def max (a b : SeqNum) : SeqNum := if sgt a b then a else b

/-- smoltcp's `SeqNumber::min`. -/
@[inline] def min (a b : SeqNum) : SeqNum := if slt a b then a else b

/-! ## Distance -/

theorem dist_lt (a b : SeqNum) : dist a b < 2 ^ 32 := (b.val - a.val).toNat_lt

theorem dist_self (a : SeqNum) : dist a a = 0 := by simp [dist]

theorem dist_eq_zero {a b : SeqNum} : dist a b = 0 ↔ a = b := by
  constructor
  · intro h
    cases a; cases b
    rename_i x y
    have := x.toNat_lt; have := y.toNat_lt
    simp only [dist, UInt32.toNat_sub] at h
    simp only [mk.injEq]
    apply UInt32.toNat_inj.mp
    omega
  · rintro rfl; exact dist_self a

theorem dist_add (a : SeqNum) {n : Nat} (h : n < 2 ^ 32) : dist a (a.add n) = n := by
  simp only [dist, add, UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_ofNat']
  have := a.val.toNat_lt
  omega

theorem add_add (a : SeqNum) (m n : Nat) : (a.add m).add n = a.add (m + n) := by
  cases a
  simp only [add, mk.injEq]
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_add, UInt32.toNat_ofNat']
  omega

theorem add_dist (a b : SeqNum) : a.add (dist a b) = b := by
  cases a; cases b
  simp only [add, dist, mk.injEq]
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_sub]
  rename_i x y
  have := x.toNat_lt; have := y.toNat_lt
  omega

/-- Distances compose when they don't wrap past 2³². -/
theorem dist_trans {a b c : SeqNum} (h : dist a b + dist b c < 2 ^ 32) :
    dist a c = dist a b + dist b c := by
  have := a.val.toNat_lt; have := b.val.toNat_lt; have := c.val.toNat_lt
  simp only [dist, UInt32.toNat_sub] at *
  omega

/-! ## Comparison -/

/-- `slt` in terms of forward distance. Note the closed upper bound: two numbers
exactly 2³¹ apart are each less than the other. -/
theorem slt_iff_dist (a b : SeqNum) : slt a b ↔ 0 < dist a b ∧ dist a b ≤ 2 ^ 31 := by
  have := a.val.toNat_lt; have := b.val.toNat_lt
  simp only [slt, dist, UInt32.toNat_sub, decide_eq_true_eq]
  omega

theorem sle_iff_dist (a b : SeqNum) : sle a b ↔ dist a b ≤ 2 ^ 31 := by
  simp only [sle, Bool.or_eq_true, beq_iff_eq, slt_iff_dist]
  constructor
  · rintro (rfl | ⟨_, h⟩)
    · simp [dist_self]
    · exact h
  · intro h
    by_cases h0 : dist a b = 0
    · exact Or.inl (dist_eq_zero.mp h0)
    · exact Or.inr ⟨by omega, h⟩

theorem slt_irrefl (a : SeqNum) : slt a a = false := by
  simp [slt]

theorem sle_refl (a : SeqNum) : sle a a = true := by
  simp [sle]

theorem slt_add (a : SeqNum) {n : Nat} (h₀ : 0 < n) (h : n ≤ 2 ^ 31) : slt a (a.add n) := by
  rw [slt_iff_dist, dist_add a (by omega)]
  exact ⟨h₀, h⟩

theorem sle_add (a : SeqNum) {n : Nat} (h : n ≤ 2 ^ 31) : sle a (a.add n) := by
  rw [sle_iff_dist, dist_add a (by omega)]
  exact h

/-- Transitivity, provided the combined span stays within 2³¹. -/
theorem slt_trans {a b c : SeqNum} (hab : slt a b) (hbc : slt b c)
    (h : dist a b + dist b c ≤ 2 ^ 31) : slt a c := by
  rw [slt_iff_dist] at *
  rw [dist_trans (b := b) (by omega)]
  omega

/-- Transitivity for `sle`. The span bound alone is enough: any `a`, `b`, `c`
whose two forward distances sum to at most 2³¹ satisfy `sle a c`. -/
theorem sle_trans {a b c : SeqNum} (h : dist a b + dist b c ≤ 2 ^ 31) : sle a c := by
  rw [sle_iff_dist, dist_trans (b := b) (by omega)]
  exact h

/-- `sgt` is the flipped `slt` except at the antipode, where neither number is
greater than the other. -/
theorem sgt_iff (a b : SeqNum) : sgt a b ↔ slt b a ∧ dist b a ≠ 2 ^ 31 := by
  have := a.val.toNat_lt; have := b.val.toNat_lt
  simp only [sgt, slt, dist, UInt32.toNat_sub, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- `sge` is the flipped `sle` except at the antipode. -/
theorem sge_iff (a b : SeqNum) : sge a b ↔ sle b a ∧ dist b a ≠ 2 ^ 31 := by
  rw [sle_iff_dist]
  have := a.val.toNat_lt; have := b.val.toNat_lt
  simp only [sge, dist, UInt32.toNat_sub, decide_eq_true_eq]
  omega

/-! ## Windows -/

/-- `x` lies in the half-open window `[start, start + len)`. -/
@[inline] def inWindow (x start : SeqNum) (len : Nat) : Bool := dist start x < len

theorem inWindow_add (start : SeqNum) {k len : Nat} (hk : k < len) (hlen : len ≤ 2 ^ 32) :
    inWindow (start.add k) start len := by
  simp only [inWindow, decide_eq_true_eq]
  rw [dist_add start (by omega)]
  exact hk

/-! ## Measured from one base

Comparing sequence numbers that are each some distance from a common base
comes down to arithmetic on those distances, which `omega` can do. -/

theorem dist_self_add (a : SeqNum) (y : Nat) : dist a (a.add y) = y % 2 ^ 32 := by
  have := a.val.toNat_lt
  simp only [dist, add, UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_ofNat']
  omega

theorem dist_add_self (a : SeqNum) (x : Nat) : dist (a.add x) a = (2 ^ 32 - x % 2 ^ 32) % 2 ^ 32 := by
  have := a.val.toNat_lt
  simp only [dist, add, UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_ofNat']
  omega

theorem dist_add_add (a : SeqNum) (x y : Nat) :
    dist (a.add x) (a.add y) = (y % 2 ^ 32 + 2 ^ 32 - x % 2 ^ 32) % 2 ^ 32 := by
  have := a.val.toNat_lt
  simp only [dist, add, UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_ofNat']
  omega

theorem sub_one (a : SeqNum) : a.sub 1 = a.add (2 ^ 32 - 1) := by
  cases a
  simp only [sub, add, mk.injEq]
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_ofNat']
  omega

theorem sub_eq (a : SeqNum) {n : Nat} (h : n ≤ 2 ^ 32) : a.sub n = a.add (2 ^ 32 - n) := by
  cases a
  simp only [sub, add, mk.injEq]
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_ofNat']
  omega

theorem add_zero (a : SeqNum) : a.add 0 = a := by
  cases a; simp [add]

theorem slt_eq (a b : SeqNum) : slt a b = decide (2 ^ 31 ≤ dist b a) := rfl

theorem sgt_eq (a b : SeqNum) : sgt a b = decide (0 < dist b a ∧ dist b a < 2 ^ 31) := by
  rw [Bool.decide_and]; rfl

theorem sge_eq (a b : SeqNum) : sge a b = decide (dist b a < 2 ^ 31) := rfl

theorem beq_eq (a b : SeqNum) : (a == b) = decide (dist a b = 0) := by
  by_cases h : a = b <;> simp [h, dist_eq_zero]

/-- Advancing the far end advances the distance, short of wrapping. -/
theorem dist_add_right (a b : SeqNum) {k : Nat} (h : dist a b + k < 2 ^ 32) :
    dist a (b.add k) = dist a b + k := by
  conv => lhs; rw [← add_dist a b]
  rw [add_add, dist_add a h]

/-- Every number is its base advanced by its distance from it. -/
theorem eq_add_dist (a b : SeqNum) : b = a.add (dist a b) := (add_dist a b).symm

end SeqNum

end Smollet
