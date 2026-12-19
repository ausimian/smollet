import Smollet.Bytes

/-!
# The Internet checksum (RFC 1071)

`sumWords` is the specification: the plain sum of a byte sequence read as
big-endian 16-bit words, with an odd trailing byte padded by a zero.
`fold16` folds the carries back into 16 bits (end-around carry), which
preserves the sum modulo 65535.

The executable `sumFrom` loops over a `ByteArray`; `sumFrom_eq` proves it
computes `sumWords`. The functions mirror smoltcp's `checksum::data` and
`checksum::combine`; neither complements its result.

The headline lemmas, `verify_fill` and `verify_fill_pseudo`, show that
writing the complemented checksum into a zeroed, word-aligned field makes the
receiver's check pass.
-/

namespace Smollet.Checksum

/-- Sum of a byte sequence read as big-endian 16-bit words. -/
def sumWords : List UInt8 → Nat
  | [] => 0
  | [a] => a.toNat * 256
  | a :: b :: rest => a.toNat * 256 + b.toNat + sumWords rest

@[simp] theorem sumWords_nil : sumWords [] = 0 := rfl

@[simp] theorem sumWords_cons_cons (a b : UInt8) (rest : List UInt8) :
    sumWords (a :: b :: rest) = a.toNat * 256 + b.toNat + sumWords rest := rfl

theorem sumWords_append {l₁ : List UInt8} (h : l₁.length % 2 = 0) (l₂ : List UInt8) :
    sumWords (l₁ ++ l₂) = sumWords l₁ + sumWords l₂ := by
  induction l₁ using sumWords.induct with
  | case1 => simp
  | case2 a => simp at h
  | case3 a b rest ih =>
    simp only [List.length_cons] at h
    simp only [List.cons_append, sumWords_cons_cons]
    rw [ih (by omega)]
    omega

@[simp] theorem sumWords_u16Bytes (x : UInt16) : sumWords (u16Bytes x) = x.toNat := by
  simp only [u16Bytes, sumWords_cons_cons, sumWords_nil, toNat_hi8, toNat_lo8]
  omega

/-! ## Folding carries -/

/-- Fold carries above bit 16 back into the low 16 bits until none remain. -/
def fold16 (n : Nat) : Nat :=
  if n < 65536 then n else fold16 (n / 65536 + n % 65536)
termination_by n
decreasing_by omega

theorem fold16_lt (n : Nat) : fold16 n < 65536 := by
  induction n using fold16.induct with
  | case1 n h => rw [fold16]; simp [h]
  | case2 n h ih => rw [fold16]; simp [h, ih]

theorem fold16_mod (n : Nat) : fold16 n % 65535 = n % 65535 := by
  induction n using fold16.induct with
  | case1 n h => rw [fold16]; simp [h]
  | case2 n h ih => rw [fold16]; simp [h, ih]; omega

theorem fold16_eq_zero (n : Nat) : fold16 n = 0 ↔ n = 0 := by
  induction n using fold16.induct with
  | case1 n h => rw [fold16]; simp [h]
  | case2 n h ih => rw [fold16]; simp [h, ih]; omega

/-- A folded sum as a 16-bit value. -/
@[inline] def ofSum (n : Nat) : UInt16 := UInt16.ofNat (fold16 n)

theorem toNat_ofSum (n : Nat) : (ofSum n).toNat = fold16 n := by
  have := fold16_lt n
  simp [ofSum, UInt16.toNat_ofNat']
  omega

/-! ## The executable sum -/

/-- Sum the words of `b` from byte `i` up to `stop`, onto `acc`. -/
def sumFrom (b : ByteArray) (stop : Nat) (i acc : Nat) : Nat :=
  if i + 1 < stop then
    sumFrom b stop (i + 2) (acc + (rd8 b i).toNat * 256 + (rd8 b (i + 1)).toNat)
  else if i < stop then acc + (rd8 b i).toNat * 256
  else acc
termination_by stop - i

theorem sumFrom_eq (b : ByteArray) (stop : Nat) (hstop : stop ≤ b.size) (i acc : Nat) :
    sumFrom b stop i acc = acc + sumWords ((b.bytes.take stop).drop i) := by
  induction i, acc using sumFrom.induct b stop with
  | case1 i acc h ih =>
    rw [sumFrom]; simp only [h, ↓reduceIte]; rw [ih]
    have hl : i + 1 < (b.bytes.take stop).length := by simp; omega
    have hl0 : i < (b.bytes.take stop).length := by omega
    rw [List.drop_eq_getElem_cons hl0, List.drop_eq_getElem_cons hl]
    simp only [sumWords_cons_cons, rd8_eq_getD, List.getElem_take, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)]
    simp only [Option.getD_some, Nat.add_assoc]
  | case2 i acc h₁ h₂ =>
    rw [sumFrom]; simp only [h₁, h₂, ↓reduceIte]
    have hlen : (b.bytes.take stop).length = stop := by simp; omega
    have hd : (b.bytes.take stop).drop i = [(b.bytes.take stop)[i]'(by omega)] := by
      apply List.ext_getElem
      · simp; omega
      · intro n h1 h2
        simp at h2
        subst h2
        simp
    rw [hd, sumWords, rd8_eq_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp; omega)]
    simp
  | case3 i acc h₁ h₂ =>
    rw [sumFrom]; simp only [h₁, h₂, ↓reduceIte]
    have : (b.bytes.take stop).drop i = [] := by
      simp only [List.drop_eq_nil_iff, List.length_take, ByteArray.length_bytes]; omega
    simp [this]

/-- RFC 1071 sum of the first `stop` bytes of `b`, without the final complement.
Mirrors smoltcp's `checksum::data`. -/
@[inline] def data (b : ByteArray) (stop : Nat := b.size) : UInt16 :=
  ofSum (sumFrom b (min stop b.size) 0 0)

theorem toNat_data (b : ByteArray) (stop : Nat) :
    (data b stop).toNat = fold16 (sumWords (b.bytes.take stop)) := by
  rw [data, toNat_ofSum, sumFrom_eq b _ (Nat.min_le_right _ _)]
  simp only [List.drop_zero, Nat.zero_add]
  congr 2
  rw [← List.take_eq_take_iff.mpr]
  simp

theorem sumFrom_full (b : ByteArray) : sumFrom b b.size 0 0 = sumWords b.bytes := by
  rw [sumFrom_eq b _ (Nat.le_refl _)]
  simp [List.take_of_length_le]

theorem data_eq (b : ByteArray) : data b = ofSum (sumWords b.bytes) := by
  simp [data, sumFrom_full]

/-- Combine partial checksums. Mirrors smoltcp's `checksum::combine`. -/
@[inline] def combine (parts : List UInt16) : UInt16 :=
  ofSum (parts.map UInt16.toNat).sum

/-! ## Correctness of filling and verifying -/

/-- Filling a zeroed, word-aligned checksum field with the complement of the
sum makes the sum fold to `0xFFFF`. This is the IPv4 header case. -/
theorem verify_fill (pre post : List UInt8) (hpre : pre.length % 2 = 0) :
    let c : UInt16 := ~~~ ofSum (sumWords (pre ++ [0, 0] ++ post))
    fold16 (sumWords (pre ++ u16Bytes c ++ post)) = 65535 := by
  intro c
  have hevenc : (pre ++ u16Bytes c).length % 2 = 0 := by simp [u16Bytes]; omega
  have hevenz : (pre ++ [(0 : UInt8), 0]).length % 2 = 0 := by simp; omega
  rw [sumWords_append hevenc, sumWords_append hpre, sumWords_u16Bytes]
  have hz := sumWords_append hevenz post
  rw [sumWords_append hpre] at hz
  have h0 : (0 : UInt8).toNat = 0 := rfl
  simp only [sumWords_cons_cons, sumWords_nil, h0, Nat.zero_mul, Nat.add_zero] at hz
  have hc : c.toNat = 65535 - fold16 (sumWords (pre ++ [0, 0] ++ post)) := by
    simp only [c, UInt16.toNat_not, toNat_ofSum]; rfl
  rw [hz] at hc
  clear_value c
  generalize hW : sumWords pre + sumWords post = W at hc
  have h1 := fold16_mod W
  have h2 := fold16_lt W
  have h3 := fold16_mod (sumWords pre + c.toNat + sumWords post)
  have h4 := fold16_lt (sumWords pre + c.toNat + sumWords post)
  have h5 := (fold16_eq_zero (sumWords pre + c.toNat + sumWords post)).mp
  have h6 := (fold16_eq_zero W).mpr
  omega

/-- The same, with a pseudo-header sum combined in. This is the TCP case. -/
theorem verify_fill_pseudo (p : UInt16) (pre post : List UInt8) (hpre : pre.length % 2 = 0) :
    let c : UInt16 := ~~~ combine [p, ofSum (sumWords (pre ++ [0, 0] ++ post))]
    combine [p, ofSum (sumWords (pre ++ u16Bytes c ++ post))] = 0xFFFF := by
  intro c
  apply UInt16.toNat_inj.mp
  have hevenc : (pre ++ u16Bytes c).length % 2 = 0 := by simp [u16Bytes]; omega
  have hevenz : (pre ++ [(0 : UInt8), 0]).length % 2 = 0 := by simp; omega
  have hz := sumWords_append hevenz post
  rw [sumWords_append hpre] at hz
  have h0 : (0 : UInt8).toNat = 0 := rfl
  simp only [sumWords_cons_cons, sumWords_nil, h0, Nat.zero_mul, Nat.add_zero] at hz
  simp only [combine, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toNat_ofSum]
  rw [sumWords_append hevenc, sumWords_append hpre, sumWords_u16Bytes]
  have hc : c.toNat = 65535 - fold16 (p.toNat + (fold16 (sumWords (pre ++ [0, 0] ++ post)) + 0)) := by
    simp only [c, UInt16.toNat_not, combine, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, toNat_ofSum]; rfl
  rw [hz] at hc
  simp only [Nat.add_zero] at hc ⊢
  have := p.toNat_lt
  clear_value c
  generalize hW : sumWords pre + sumWords post = W at hc
  have h1 := fold16_mod W
  have h2 := fold16_lt W
  have h3 := fold16_mod (p.toNat + fold16 W)
  have h4 := fold16_lt (p.toNat + fold16 W)
  generalize hW1 : sumWords pre + c.toNat + sumWords post = W1
  have h5 := fold16_mod W1
  have h6 := fold16_lt W1
  have h7 := fold16_mod (p.toNat + fold16 W1)
  have h8 := fold16_lt (p.toNat + fold16 W1)
  have h9 := (fold16_eq_zero (p.toNat + fold16 W1)).mp
  have h10 := (fold16_eq_zero W1).mp
  have h11 := (fold16_eq_zero (p.toNat + fold16 W)).mpr
  have h12 := (fold16_eq_zero W).mpr
  simp
  omega

end Smollet.Checksum
