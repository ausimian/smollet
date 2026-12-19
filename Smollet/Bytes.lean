/-!
# Byte-level helpers

Big-endian encoding and decoding of 16- and 32-bit integers, and a bounds-safe
reader over `ByteArray`.

The proofs work over `List UInt8`. `ByteArray.bytes` is the view used to state
them, and `rd8_eq_getD` connects the reader to that view. Encoders are
defined arithmetically (`/ 256`, `% 256`) rather than with shifts, so their
round-trip lemmas follow from `omega` alone.
-/

namespace Smollet

/-- The contents of a byte array, as a list. This is the view proofs use. -/
def _root_.ByteArray.bytes (b : ByteArray) : List UInt8 := b.data.toList

@[simp] theorem _root_.ByteArray.bytes_append (a b : ByteArray) :
    (a ++ b).bytes = a.bytes ++ b.bytes := by
  simp [ByteArray.bytes, ByteArray.data_append]

@[simp] theorem _root_.ByteArray.length_bytes (b : ByteArray) : b.bytes.length = b.size := by
  simp [ByteArray.bytes, ByteArray.size_data]

@[simp] theorem _root_.ByteArray.bytes_mk (l : List UInt8) :
    (ByteArray.mk l.toArray).bytes = l := by
  simp [ByteArray.bytes]

theorem _root_.ByteArray.eq_of_bytes {a b : ByteArray} (h : a.bytes = b.bytes) : a = b := by
  apply ByteArray.ext
  simpa [ByteArray.bytes] using congrArg List.toArray h

theorem _root_.ByteArray.bytes_extract (b : ByteArray) (s e : Nat) :
    (b.extract s e).bytes = (b.bytes.take e).drop s := by
  simp [ByteArray.bytes, ByteArray.data_extract, List.extract, List.drop_take]

/-- Build a byte array from a list of bytes. -/
@[inline] def ofBytes (l : List UInt8) : ByteArray := ByteArray.mk l.toArray

@[simp] theorem bytes_ofBytes (l : List UInt8) : (ofBytes l).bytes = l := by
  simp [ofBytes]

@[simp] theorem size_ofBytes (l : List UInt8) : (ofBytes l).size = l.length := by
  rw [← ByteArray.length_bytes, bytes_ofBytes]

/-- Read the byte at `i`, or `0` past the end. -/
@[inline] def rd8 (b : ByteArray) (i : Nat) : UInt8 :=
  if h : i < b.size then b[i] else 0

theorem rd8_eq_getD (b : ByteArray) (i : Nat) : rd8 b i = b.bytes.getD i 0 := by
  unfold rd8 ByteArray.bytes
  split
  · simp [ByteArray.getElem_eq_getElem_data, List.getD_eq_getElem?_getD, *]
  · simp only [List.getD_eq_getElem?_getD, Array.getElem?_toList]
    rw [Array.getElem?_eq_none (by simp [ByteArray.size_data]; omega)]
    rfl

/-! ## 16-bit big-endian -/

/-- Combine two bytes, most significant first. -/
@[inline] def be16 (hi lo : UInt8) : UInt16 := UInt16.ofNat (hi.toNat * 256 + lo.toNat)

/-- The most significant byte of a 16-bit value. -/
@[inline] def hi8 (x : UInt16) : UInt8 := UInt8.ofNat (x.toNat / 256)

/-- The least significant byte of a 16-bit value. -/
@[inline] def lo8 (x : UInt16) : UInt8 := UInt8.ofNat (x.toNat % 256)

/-- The big-endian encoding of a 16-bit value. -/
@[inline] def u16Bytes (x : UInt16) : List UInt8 := [hi8 x, lo8 x]

theorem toNat_be16 (hi lo : UInt8) : (be16 hi lo).toNat = hi.toNat * 256 + lo.toNat := by
  have := hi.toNat_lt; have := lo.toNat_lt
  simp [be16]
  omega

@[simp] theorem be16_hi8_lo8 (x : UInt16) : be16 (hi8 x) (lo8 x) = x := by
  apply UInt16.toNat_inj.mp
  have := x.toNat_lt
  simp [be16, hi8, lo8, UInt16.toNat_ofNat', UInt8.toNat_ofNat']
  omega

theorem toNat_hi8 (x : UInt16) : (hi8 x).toNat = x.toNat / 256 := by
  have := x.toNat_lt
  simp [hi8, UInt8.toNat_ofNat']
  omega

theorem toNat_lo8 (x : UInt16) : (lo8 x).toNat = x.toNat % 256 := by
  simp [lo8, UInt8.toNat_ofNat']

/-- Read a big-endian 16-bit value at `i`. -/
@[inline] def rd16 (b : ByteArray) (i : Nat) : UInt16 := be16 (rd8 b i) (rd8 b (i + 1))

/-! ## 32-bit big-endian -/

/-- Combine four bytes, most significant first. -/
@[inline] def be32 (b0 b1 b2 b3 : UInt8) : UInt32 :=
  UInt32.ofNat (((b0.toNat * 256 + b1.toNat) * 256 + b2.toNat) * 256 + b3.toNat)

/-- Byte `k` of a 32-bit value, counting from the most significant (k = 0). -/
@[inline] def byte32 (x : UInt32) (k : Nat) : UInt8 :=
  UInt8.ofNat (x.toNat / 256 ^ (3 - k) % 256)

/-- The big-endian encoding of a 32-bit value. -/
@[inline] def u32Bytes (x : UInt32) : List UInt8 :=
  [byte32 x 0, byte32 x 1, byte32 x 2, byte32 x 3]

@[simp] theorem be32_bytes (x : UInt32) :
    be32 (byte32 x 0) (byte32 x 1) (byte32 x 2) (byte32 x 3) = x := by
  apply UInt32.toNat_inj.mp
  have := x.toNat_lt
  simp [be32, byte32, UInt32.toNat_ofNat', UInt8.toNat_ofNat']
  omega

/-- Read a big-endian 32-bit value at `i`. -/
@[inline] def rd32 (b : ByteArray) (i : Nat) : UInt32 :=
  be32 (rd8 b i) (rd8 b (i + 1)) (rd8 b (i + 2)) (rd8 b (i + 3))

end Smollet
