import Smollet.Wire.TCP

/-!
# TCP round trip

`TcpRepr.parse_emit`: parsing an emitted segment recovers the representation,
for any representation satisfying `TcpRepr.WellFormed`, carried between
addresses of either family.
-/

namespace Smollet.Wire

open Std.Net (IPAddr)
open Checksum

/-! ## Options, one at a time -/

private theorem two_le (n : Nat) : ¬ (n + 1 + 1 < 2) := by omega

theorem parseOptions_mss (v : UInt16) (rest : List UInt8) (acc : OptionSummary) :
    parseOptions (2 :: 4 :: hi8 v :: lo8 v :: rest) acc =
      parseOptions rest { acc with maxSegSize := some v } := by
  rw [parseOptions_cons acc (opt := .maxSegmentSize v) (rest := rest)]
  · rfl
  · simp [parseOption, decodeOption, two_le]; rfl

theorem parseOptions_ws (v : UInt8) (hv : v ≤ 14) (rest : List UInt8) (acc : OptionSummary) :
    parseOptions (3 :: 3 :: v :: rest) acc =
      parseOptions rest { acc with windowScale := some v } := by
  rw [parseOptions_cons acc (opt := .windowScale v) (rest := rest)]
  · simp only [OptionSummary.step]
    simp only [show ¬ (v > 14) from Std.not_lt.mpr hv, ↓reduceIte]
  · simp [parseOption, decodeOption, two_le]; rfl

theorem parseOptions_sackPermitted (rest : List UInt8) (acc : OptionSummary) :
    parseOptions (4 :: 2 :: rest) acc =
      parseOptions rest { acc with sackPermitted := true } := by
  rw [parseOptions_cons acc (opt := .sackPermitted) (rest := rest)]
  · rfl
  · simp [parseOption, decodeOption]; rfl

theorem parseOptions_timestamp (a b : UInt32) (rest : List UInt8) (acc : OptionSummary) :
    parseOptions (8 :: 10 :: byte32 a 0 :: byte32 a 1 :: byte32 a 2 :: byte32 a 3 ::
        byte32 b 0 :: byte32 b 1 :: byte32 b 2 :: byte32 b 3 :: rest) acc =
      parseOptions rest { acc with timestamp := some ⟨a, b⟩ } := by
  rw [parseOptions_cons acc (opt := .timestamp a b) (rest := rest)]
  · rfl
  · simp [parseOption, decodeOption]
    simp only [show ¬ (rest.length + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 < 8) by omega, ↓reduceIte]
    rfl

@[simp] theorem length_sackBytes (rs : List (UInt32 × UInt32)) :
    (TcpRepr.sackBytes rs).length = 8 * rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp [TcpRepr.sackBytes, u32Bytes] at *
    omega

theorem sackBlocks_sackBytes (rs : List (UInt32 × UInt32)) (k : Nat) (h : rs.length ≤ k) :
    sackBlocks k (TcpRepr.sackBytes rs) = rs := by
  induction rs generalizing k with
  | nil => cases k <;> rfl
  | cons r rs ih =>
    cases k with
    | zero => simp at h
    | succ k =>
      have := ih k (by simp at h; omega)
      simp only [TcpRepr.sackBytes, List.flatMap_cons, u32Bytes] at this ⊢
      simp only [List.cons_append, List.nil_append] at this ⊢
      simp [sackBlocks, this]

theorem parseOptions_sack (rs : List (UInt32 × UInt32)) (h₁ : 1 ≤ rs.length) (h₃ : rs.length ≤ 3)
    (rest : List UInt8) (acc : OptionSummary) :
    parseOptions (5 :: UInt8.ofNat (8 * rs.length + 2) :: (TcpRepr.sackBytes rs ++ rest)) acc =
      parseOptions rest { acc with sackRanges := rs } := by
  have hn : (UInt8.ofNat (8 * rs.length + 2)).toNat = 8 * rs.length + 2 := by
    simp [UInt8.toNat_ofNat']; omega
  rw [parseOptions_cons acc (opt := .sackRange rs) (rest := rest)]
  · rfl
  · simp only [parseOption, decodeOption, hn]
    have e3 : 8 * rs.length + 2 - 2 = (TcpRepr.sackBytes rs).length := by simp
    simp only [e3, List.take_left, List.drop_left]
    simp [sackBlocks_sackBytes rs 3 h₃]
    have e4 : ¬ (8 * rs.length + 2 < 2 ∨ 8 * rs.length + rest.length < 8 * rs.length) := by omega
    have e5 : ¬ (8 * rs.length + 2 < 10) := by omega
    simp only [e4, e5, ↓reduceIte]
    rfl

theorem parseOptions_pad (k : Nat) (acc : OptionSummary) :
    parseOptions (List.replicate k 0) acc = .ok acc := by
  cases k with
  | zero => exact parseOptions_nil acc
  | succ k =>
    rw [List.replicate_succ, parseOptions_cons acc (opt := .endOfList) (rest := List.replicate k 0)]
    · rfl
    · simp [parseOption]; rfl

/-! ## A whole option area -/

namespace TcpRepr

/-- The conditions under which `emit` is faithful.

- Ports are non-zero: `parse` rejects port 0, as smoltcp does.
- A window scale is at most 14: `parse` clamps larger values.
- At most three SACK blocks, and only on ACK segments without SACK-permitted:
  otherwise `emit` leaves them out.
- The header fits its 4-bit data-offset field.

The segment length need not fit the 16-bit pseudo-header field: both sides
truncate it the same way. (The IP layer bounds it anyway.) -/
structure WellFormed (r : TcpRepr) : Prop where
  srcPort_ne : r.srcPort ≠ 0
  dstPort_ne : r.dstPort ≠ 0
  windowScale_le : ∀ v, r.windowScale = some v → v ≤ 14
  sackRanges_length : r.sackRanges.length ≤ 3
  sackRanges_emitted : r.sackRanges ≠ [] → r.ackNumber.isSome ∧ r.sackPermitted = false
  headerLen_le : r.headerLen ≤ 60

/-- The options `parse` should recover from `r`. -/
def summary (r : TcpRepr) : OptionSummary :=
  { maxSegSize := r.maxSegSize, windowScale := r.windowScale, sackPermitted := r.sackPermitted
    sackRanges := r.sackRanges, timestamp := r.timestamp }

theorem parseOptions_paddedOptions (r : TcpRepr)
    (hws : ∀ v, r.windowScale = some v → v ≤ 14) (h3 : r.sackRanges.length ≤ 3)
    (hsack : r.sackRanges ≠ [] → r.ackNumber.isSome ∧ r.sackPermitted = false) :
    parseOptions r.paddedOptions {} = .ok r.summary := by
  rcases r with ⟨sp, dp, ctl, sq, ack, win, ws, mss, sperm, ranges, ts, pl⟩
  simp only at hws h3 hsack
  simp only [paddedOptions, optionBytes, summary, List.append_assoc]
  by_cases hr : ranges = []
  · subst hr
    cases mss <;> cases ws <;> cases ts <;> cases sperm <;> cases ack <;>
      simp_all [u16Bytes, u32Bytes, parseOptions_mss, parseOptions_ws, parseOptions_sackPermitted,
        parseOptions_timestamp, parseOptions_pad]
  · obtain ⟨hack, hsp⟩ := hsack hr
    subst hsp
    have h1 : 1 ≤ ranges.length := by
      cases ranges
      · exact absurd rfl hr
      · simp
    have hne : ranges.isEmpty = false := by simpa using hr
    cases ack with
    | none => simp at hack
    | some a =>
      simp only [hne, Option.isSome_some, Bool.false_eq_true, ↓reduceIte, true_and,
        List.cons_append, List.nil_append, not_false_eq_true]
      cases ws with
      | none =>
        cases mss <;> cases ts <;>
          simp only [List.cons_append, List.nil_append, u16Bytes, u32Bytes,
            parseOptions_mss, parseOptions_sack ranges h1 h3, parseOptions_timestamp,
            parseOptions_pad]
      | some v =>
        have hv := hws v rfl
        cases mss <;> cases ts <;>
          simp only [List.cons_append, List.nil_append, u16Bytes, u32Bytes,
            parseOptions_mss, parseOptions_ws v hv, parseOptions_sack ranges h1 h3,
            parseOptions_timestamp, parseOptions_pad]

/-! ## Lengths -/

theorem roundUp4_mod (n : Nat) : roundUp4 n % 4 = 0 := by
  unfold roundUp4; split <;> omega

theorem le_roundUp4 (n : Nat) : n ≤ roundUp4 n := by
  unfold roundUp4; split <;> omega

theorem headerLen_mod (r : TcpRepr) : r.headerLen % 4 = 0 := roundUp4_mod _

theorem le_headerLen (r : TcpRepr) : 20 ≤ r.headerLen := by
  refine Nat.le_trans ?_ (le_roundUp4 _)
  simp only [unpaddedHeaderLen]; omega

theorem length_optionBytes_le (r : TcpRepr) : 20 + r.optionBytes.length ≤ r.headerLen := by
  refine Nat.le_trans ?_ (le_roundUp4 _)
  rcases r with ⟨sp, dp, ctl, sq, ack, win, ws, mss, sperm, ranges, ts, pl⟩
  simp only [optionBytes, unpaddedHeaderLen, List.length_append]
  cases mss <;> cases ws <;> cases ts <;> cases sperm <;> cases ack <;> cases ranges <;>
    simp [u16Bytes, u32Bytes] <;> omega

theorem length_paddedOptions (r : TcpRepr) : r.paddedOptions.length = r.headerLen - 20 := by
  have := length_optionBytes_le r
  simp [paddedOptions]; omega

theorem length_headerBytes (r : TcpRepr) (src dst : IPAddr) :
    (r.headerBytes src dst).length = r.headerLen := by
  have := length_paddedOptions r
  have := le_headerLen r
  simp [headerBytes, preChecksum, postChecksum, u16Bytes, u32Bytes]; omega

/-! ## The round trip -/

theorem headerBytes_eq (r : TcpRepr) (src dst : IPAddr) :
    r.headerBytes src dst =
      [hi8 r.srcPort, lo8 r.srcPort, hi8 r.dstPort, lo8 r.dstPort,
        byte32 r.seqNumber.val 0, byte32 r.seqNumber.val 1, byte32 r.seqNumber.val 2,
        byte32 r.seqNumber.val 3,
        byte32 (r.ackNumber.getD ⟨0⟩).val 0, byte32 (r.ackNumber.getD ⟨0⟩).val 1,
        byte32 (r.ackNumber.getD ⟨0⟩).val 2, byte32 (r.ackNumber.getD ⟨0⟩).val 3,
        hi8 r.flagsWord, lo8 r.flagsWord, hi8 r.windowLen, lo8 r.windowLen,
        hi8 (r.checksum src dst), lo8 (r.checksum src dst), 0, 0] ++ r.paddedOptions := by
  simp [headerBytes, preChecksum, postChecksum, u16Bytes, u32Bytes]

theorem toNat_flagsWord (r : TcpRepr) (h : r.headerLen ≤ 60) :
    r.flagsWord.toNat =
      r.headerLen / 4 * 4096 + r.control.bits + (if r.ackNumber.isSome then 16 else 0) := by
  have : r.control.bits ≤ 8 := by cases r.control <;> simp [Control.bits]
  have : (if r.ackNumber.isSome then 16 else 0) ≤ 16 := by split <;> omega
  simp only [flagsWord, UInt16.toNat_ofNat']
  omega

private theorem bit0_of (k b c : Nat) : (k * 4096 + b + c) % 2 = (b + c) % 2 := by omega
private theorem bit1_of (k b c : Nat) : (k * 4096 + b + c) / 2 % 2 = (b + c) / 2 % 2 := by omega
private theorem bit2_of (k b c : Nat) : (k * 4096 + b + c) / 4 % 2 = (b + c) / 4 % 2 := by omega
private theorem bit3_of (k b c : Nat) : (k * 4096 + b + c) / 8 % 2 = (b + c) / 8 % 2 := by omega
private theorem bit4_of (k b c : Nat) : (k * 4096 + b + c) / 16 % 2 = (b + c) / 16 % 2 := by omega

theorem parse_emit (r : TcpRepr) (src dst : IPAddr) (hwf : r.WellFormed) :
    parse src dst (r.emit src dst) = .ok r := by
  obtain ⟨hsp, hdp, hws, h3, hsack, h60⟩ := hwf
  have hmod := headerLen_mod r
  have h20 := le_headerLen r
  have hbytes : (r.emit src dst).bytes = r.headerBytes src dst ++ r.payload.bytes := by
    simp [emit]
  have hsize : (r.emit src dst).size = r.headerLen + r.payload.size := by
    simp [emit, length_headerBytes]
  have rd : ∀ i, i < 20 → rd8 (r.emit src dst) i = (r.headerBytes src dst).getD i 0 := by
    intro i hi
    rw [rd8_eq_getD, hbytes, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp [length_headerBytes]; omega)]
  have rd16_eq : ∀ i, i + 1 < 20 → rd16 (r.emit src dst) i =
      be16 ((r.headerBytes src dst).getD i 0) ((r.headerBytes src dst).getD (i + 1) 0) := by
    intro i hi
    simp only [rd16, rd i (by omega), rd (i + 1) hi]
  have rd32_eq : ∀ i, i + 3 < 20 → rd32 (r.emit src dst) i =
      be32 ((r.headerBytes src dst).getD i 0) ((r.headerBytes src dst).getD (i + 1) 0)
        ((r.headerBytes src dst).getD (i + 2) 0) ((r.headerBytes src dst).getD (i + 3) 0) := by
    intro i hi
    simp only [rd32, rd i (by omega), rd (i + 1) (by omega), rd (i + 2) (by omega), rd (i + 3) hi]
  have hflags : (rd16 (r.emit src dst) 12).toNat =
      r.headerLen / 4 * 4096 + r.control.bits + (if r.ackNumber.isSome then 16 else 0) := by
    rw [rd16_eq 12 (by omega), headerBytes_eq]
    simp [toNat_flagsWord r h60]
  have hsrc : rd16 (r.emit src dst) 0 = r.srcPort := by
    rw [rd16_eq 0 (by omega), headerBytes_eq]; simp
  have hdst : rd16 (r.emit src dst) 2 = r.dstPort := by
    rw [rd16_eq 2 (by omega), headerBytes_eq]; simp
  have hwin : rd16 (r.emit src dst) 14 = r.windowLen := by
    rw [rd16_eq 14 (by omega), headerBytes_eq]; simp
  have hseq : rd32 (r.emit src dst) 4 = r.seqNumber.val := by
    rw [rd32_eq 4 (by omega), headerBytes_eq]; simp
  have hackn : rd32 (r.emit src dst) 8 = (r.ackNumber.getD ⟨0⟩).val := by
    rw [rd32_eq 8 (by omega), headerBytes_eq]; simp
  have hhl : (r.headerLen / 4 * 4096 + r.control.bits +
      (if r.ackNumber.isSome then 16 else 0)) / 4096 * 4 = r.headerLen := by
    have : r.control.bits ≤ 8 := by cases r.control <;> simp [Control.bits]
    split <;> omega
  have hcs : combine [pseudoHeader src dst .tcp (r.emit src dst).size, data (r.emit src dst)]
      = 0xFFFF := by
    rw [data_eq, hsize, hbytes]
    have heven : (r.preChecksum ++ [0, 0] ++ r.postChecksum).length % 2 = 0 := by
      have := length_headerBytes r src dst
      simp only [headerBytes, List.length_append, u16Bytes, List.length_cons, List.length_nil]
        at this ⊢
      omega
    have hc : r.checksum src dst = ~~~ combine [pseudoHeader src dst .tcp (r.headerLen + r.payload.size),
        ofSum (sumWords (r.preChecksum ++ [0, 0] ++ (r.postChecksum ++ r.payload.bytes)))] := by
      rw [checksum, sumFrom_full, ← sumWords_append heven, List.append_assoc]
    have hpre : r.preChecksum.length % 2 = 0 := by
      simp [preChecksum, u16Bytes, u32Bytes]
    have := verify_fill_pseudo (pseudoHeader src dst .tcp (r.headerLen + r.payload.size))
      r.preChecksum (r.postChecksum ++ r.payload.bytes) hpre
    simp only at this
    rw [← hc] at this
    simpa [headerBytes, List.append_assoc] using this
  have hopts : ((r.emit src dst).extract 20 r.headerLen).bytes = r.paddedOptions := by
    rw [ByteArray.bytes_extract, hbytes,
      List.take_append_of_le_length (by simp [length_headerBytes]),
      List.take_of_length_le (by simp [length_headerBytes]), headerBytes_eq]
    simp
  have hpay : (r.emit src dst).extract r.headerLen (r.emit src dst).size = r.payload := by
    apply ByteArray.eq_of_bytes
    rw [ByteArray.bytes_extract, hbytes, List.take_of_length_le (by simp [length_headerBytes]; omega),
      List.drop_append_of_le_length (by simp [length_headerBytes]),
      List.drop_of_length_le (by simp [length_headerBytes]), List.nil_append]
  have hpo := parseOptions_paddedOptions r hws h3 hsack
  simp only [hsize] at hcs hpay
  simp only [parse, hsize, hflags, hhl, hsrc, hdst, hcs, hopts, hpo, hwin, hseq, hackn, hpay,
    bit0_of, bit1_of, bit2_of, bit3_of, bit4_of, show ¬ (r.headerLen + r.payload.size < 20) by omega,
    show ¬ (r.headerLen + r.payload.size < r.headerLen) by omega,
    show ¬ (r.headerLen < 20) by omega, hsp, hdp, or_self, ↓reduceIte, ne_eq, not_true_eq_false]
  rcases r with ⟨sp, dp, ctl, sq, ack, win, ws, mss, sperm, ranges, ts, pl⟩
  cases ctl <;> cases ack <;> simp [Control.bits, summary] <;> rfl

end TcpRepr

end Smollet.Wire
