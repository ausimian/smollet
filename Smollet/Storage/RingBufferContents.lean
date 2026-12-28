import Smollet.Bytes
import Smollet.Storage.RingBufferWellFormed

/-!
# What a ring buffer holds

The queued bytes (`RingBuffer.contents`) as a list, and what enqueuing and
dequeuing do to it: enqueuing appends, dequeuing takes from the front, and
the free space past the queue is left as it was. Text that arrives out of
order is written into that free space, and queued once nothing before it is
missing. The refinement proofs (`Smollet.TCP.Refinement`) need these lemmas; the
step invariants are about lengths alone.

Every lemma goes through storage read as a list, byte by byte: queued byte
`i` is at `getIdx i` (`getElem?_contents`).
-/

namespace Smollet.Storage

/-- `ByteArray.toList`, which loops over indices, lists the array's bytes. -/
theorem _root_.ByteArray.toList_eq_bytes (b : ByteArray) : b.toList = b.bytes := by
  have loop (i : Nat) (r : List UInt8) :
      ByteArray.toList.loop b i r = r.reverse ++ b.bytes.drop i := by
    fun_induction ByteArray.toList.loop b i r with
    | case1 i r h ih =>
      have h' : i < b.bytes.length := by simpa using h
      rw [ih, List.drop_eq_getElem_cons h']
      have hd : i < b.data.size := h
      simp only [ByteArray.bytes, ByteArray.get!, List.reverse_cons, List.append_assoc,
        List.singleton_append, getElem!_pos b.data i hd, Array.getElem_toList]
    | case2 i r h =>
      rw [List.drop_eq_nil_of_le (by simpa using h), List.append_nil]
  exact loop 0 []

theorem _root_.ByteArray.bytes_copySlice {src dest : ByteArray} {srcOff destOff len : Nat}
    {exact : Bool} (_ : destOff + len ≤ dest.size) (hs : srcOff + len ≤ src.size) :
    (src.copySlice srcOff dest destOff len exact).bytes =
      dest.bytes.take destOff ++ (src.bytes.drop srcOff).take len ++ dest.bytes.drop (destOff + len) := by
  have hm : min len (src.data.size - srcOff) = len := by
    have : src.data.size = src.size := rfl
    omega
  simp only [ByteArray.copySlice, ByteArray.bytes, Array.toList_append, Array.toList_extract,
    List.extract_eq_take_drop, Nat.sub_zero, List.drop_zero, Nat.add_sub_cancel_left, hm]
  congr 1
  rw [List.take_of_length_le (by simp)]

namespace RingBuffer

/-- Storage index `idx` past `readAt`, without the remainder. -/
theorem getIdx_eq {b : RingBuffer} (h : b.wellFormed) {idx : Nat} (hi : idx ≤ b.capacity)
    (h0 : b.capacity ≠ 0) :
    b.getIdx idx = if b.readAt + idx < b.capacity then b.readAt + idx
      else b.readAt + idx - b.capacity := by
  have := ((wellFormed_iff b).mp h).2.2 h0
  simp only [getIdx, show b.capacity > 0 by omega, ↓reduceIte]
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem bytes_getAllocated (b : RingBuffer) (offset size : Nat) :
    (b.getAllocated offset size).bytes = if offset > b.len then [] else
      (b.storage.bytes.drop (b.getIdx offset)).take
        (min (min size (b.len - offset)) (b.capacity - b.getIdx offset)) := by
  simp only [getAllocated]
  split
  · rfl
  · rw [ByteArray.bytes_extract, List.drop_take, Nat.add_sub_cancel_left]

/-- Queued byte `i` is at storage index `getIdx i`. -/
theorem getElem?_contents {b : RingBuffer} (h : b.wellFormed) (i : Nat) :
    b.contents.bytes[i]? = if i < b.len then b.storage.bytes[b.getIdx i]? else none := by
  have hlen := len_le_capacity h
  have hcap : b.storage.bytes.length = b.capacity := by simp [capacity]
  by_cases h0 : b.capacity = 0
  · have : b.len = 0 := by omega
    simp [contents, readAllocated, getAllocated, this]
  have hr := ((wellFormed_iff b).mp h).2.2 h0
  have hz : b.getIdx 0 = b.readAt := by rw [getIdx_eq h (by omega) h0]; simp [hr]
  have s1 : (b.getAllocated 0 b.len).size = min b.len (b.capacity - b.readAt) := by
    rw [← ByteArray.length_bytes, bytes_getAllocated]
    simp only [gt_iff_lt, Nat.not_lt_zero, ↓reduceIte, hz, List.length_take, List.length_drop, hcap]
    omega
  simp only [contents, readAllocated, ByteArray.bytes_append, List.getElem?_append,
    ByteArray.length_bytes, s1, Nat.zero_add]
  simp only [bytes_getAllocated, hz, gt_iff_lt, Nat.not_lt_zero, ↓reduceIte]
  by_cases hi : i < b.len
  · rw [getIdx_eq h (idx := i) (by omega) h0]
    simp only [hi, ↓reduceIte]
    by_cases hw : b.readAt + i < b.capacity
    · simp only [show i < min b.len (b.capacity - b.readAt) by omega, hw, ↓reduceIte,
        List.getElem?_take, List.getElem?_drop, ite_eq_left (show i < min (min b.len (b.len - 0))
          (b.capacity - b.readAt) by omega)]
    · have hm : min b.len (b.capacity - b.readAt) = b.capacity - b.readAt := by omega
      have hg : b.getIdx (b.capacity - b.readAt) = 0 := by
        rw [getIdx_eq h (by omega) h0]; split <;> omega
      simp only [hm, hw, ↓reduceIte, show ¬ i < b.capacity - b.readAt by omega,
        show ¬ b.len < b.capacity - b.readAt by omega, hg, List.drop_zero, List.getElem?_take]
      rw [ite_eq_left (by omega)]
      congr 1; omega
  · simp only [hi, ↓reduceIte, show ¬ i < min b.len (b.capacity - b.readAt) by omega]
    split
    · simp
    · rw [List.getElem?_eq_none]
      simp only [List.length_take, List.length_drop, hcap]
      omega

/-- Reading queued bytes gives them as a list, in one piece or two. -/
theorem bytes_readAllocated {b : RingBuffer} (h : b.wellFormed) {off n : Nat}
    (hn : off + n ≤ b.len) : (b.readAllocated off n).bytes = (b.contents.bytes.drop off).take n := by
  have hlen := len_le_capacity h
  have hcap : b.storage.bytes.length = b.capacity := by simp [capacity]
  by_cases h0 : b.capacity = 0
  · have h1 : n = 0 := by omega
    have h2 : off = 0 := by omega
    have h3 : b.len = 0 := by omega
    simp [h1, h2, readAllocated, getAllocated, h3, ByteArray.bytes]
  have hr := ((wellFormed_iff b).mp h).2.2 h0
  have hor : ∀ i, i ≤ b.capacity → b.readAt + i < b.capacity ∧ b.getIdx i = b.readAt + i ∨
      b.capacity ≤ b.readAt + i ∧ b.getIdx i = b.readAt + i - b.capacity := by
    intro i hi
    rw [getIdx_eq h hi h0]
    split <;> omega
  have hidx := hor off (by omega)
  have s1 : (b.getAllocated off n).size = min n (b.capacity - b.getIdx off) := by
    rw [← ByteArray.length_bytes, bytes_getAllocated, ite_eq_right (by omega)]
    simp only [List.length_take, List.length_drop, hcap]
    omega
  refine List.ext_getElem? fun i => ?_
  simp only [readAllocated, ByteArray.bytes_append, List.getElem?_append, ByteArray.length_bytes,
    s1, List.getElem?_take, List.getElem?_drop, getElem?_contents h]
  simp only [bytes_getAllocated, show ¬off > b.len by omega, ↓reduceIte]
  by_cases hi : i < n
  · have hii := hor (off + i) (by omega)
    simp only [hi, ↓reduceIte, show off + i < b.len by omega]
    by_cases hw : i < b.capacity - b.getIdx off
    · rw [ite_eq_left (by omega), List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop]
      congr 1
      omega
    · have hm : min n (b.capacity - b.getIdx off) = b.capacity - b.getIdx off := by omega
      have hg : b.getIdx (off + (b.capacity - b.getIdx off)) = 0 := by
        have := hor (off + (b.capacity - b.getIdx off)) (by omega)
        omega
      rw [ite_eq_right (by omega), hm, ite_eq_right (by omega), hg, List.drop_zero,
        List.getElem?_take, ite_eq_left (by omega)]
      congr 1
      omega
  · simp only [hi, ↓reduceIte, show ¬i < min n (b.capacity - b.getIdx off) by omega]
    split
    · simp
    · rw [List.getElem?_eq_none]
      simp only [List.length_take, List.length_drop, hcap]
      omega

theorem length_contents {b : RingBuffer} (h : b.wellFormed) : b.contents.bytes.length = b.len := by
  have hlen := len_le_capacity h
  have key (i : Nat) : i < b.contents.bytes.length ↔ i < b.len := by
    rw [← Decidable.not_iff_not, Nat.not_lt, Nat.not_lt, ← List.getElem?_eq_none_iff,
      getElem?_contents h]
    split
    · rename_i hi
      have := b.getIdx_lt i (by omega)
      rw [List.getElem?_eq_none_iff, ByteArray.length_bytes]
      simp only [capacity] at this
      omega
    · simp only [true_iff]; omega
  have h1 := key b.len
  have h2 := key b.contents.bytes.length
  omega

@[simp] theorem len_clear (b : RingBuffer) : b.clear.len = 0 := rfl

@[simp] theorem contents_clear (b : RingBuffer) : b.clear.contents.bytes = [] := by
  rw [← List.length_eq_zero_iff, length_contents (wellFormed_clear b)]
  rfl

theorem contents_eq_nil {b : RingBuffer} (h : b.wellFormed) :
    b.contents.bytes = [] ↔ b.len = 0 := by
  rw [← List.length_eq_zero_iff, length_contents h]

/-! ## Dequeuing -/

/-- After dequeuing, storage indices count from further on. -/
theorem getIdx_dequeueMany (b : RingBuffer) (n i : Nat) :
    (b.dequeueMany n).1.getIdx i = b.getIdx (min n b.offered.size + i) := by
  have hc := capacity_dequeueMany b n
  simp only [getIdx, hc]
  split
  · rename_i h0
    simp only [dequeueMany, getIdx, h0, ↓reduceIte, Nat.mod_add_mod, Nat.add_assoc]
  · rfl

theorem size_offered (b : RingBuffer) : b.offered.size = min b.len (b.capacity - b.readAt) := by
  simp only [offered, ByteArray.size_extract, capacity]
  omega

/-- Dequeuing takes bytes from the front of the queue. -/
theorem contents_dequeueMany {b : RingBuffer} (h : b.wellFormed) (n : Nat) :
    b.contents.bytes = (b.dequeueMany n).2.bytes ++ (b.dequeueMany n).1.contents.bytes := by
  have hlen := len_le_capacity h
  have hso := size_offered b
  have hs : (b.dequeueMany n).2.size = min n b.offered.size := by
    simp only [dequeueMany, ByteArray.size_extract]; omega
  have hl : (b.dequeueMany n).1.len = b.len - min n b.offered.size := rfl
  apply List.ext_getElem?
  intro i
  rw [getElem?_contents h, List.getElem?_append, ByteArray.length_bytes, hs,
    getElem?_contents (wellFormed_dequeueMany h n), getIdx_dequeueMany, hl]
  split <;> split
  · rename_i hi hn
    have h0 : b.capacity ≠ 0 := by omega
    have hr := ((wellFormed_iff b).mp h).2.2 h0
    have hi' : i < min b.len (b.capacity - b.readAt) := by omega
    rw [getIdx_eq h (by omega) h0, ite_eq_left (by omega)]
    simp only [dequeueMany, offered, ByteArray.bytes_extract, List.getElem?_take, List.getElem?_drop]
    rw [ite_eq_left (by rw [Nat.zero_add]; exact hn), ite_eq_left (by omega), Nat.zero_add]
  · rename_i hi hn
    rw [ite_eq_left (by omega), show min n b.offered.size + (i - min n b.offered.size) = i by omega]
    rfl
  · omega
  · rw [ite_eq_right (by omega)]

theorem contents_dequeueSlice {b : RingBuffer} (h : b.wellFormed) (n : Nat) :
    b.contents.bytes = (b.dequeueSlice n).2.bytes ++ (b.dequeueSlice n).1.contents.bytes := by
  simp only [dequeueSlice, ByteArray.bytes_append, List.append_assoc]
  rw [← contents_dequeueMany (wellFormed_dequeueMany h n), ← contents_dequeueMany h]

/-- Freeing bytes from the front of the queue leaves the rest. -/
theorem contents_dequeueAllocated {b : RingBuffer} (h : b.wellFormed) (n : Nat) :
    (b.dequeueAllocated n).contents.bytes = b.contents.bytes.drop n := by
  have hlen := len_le_capacity h
  have hl := len_dequeueAllocated b n
  apply List.ext_getElem?
  intro i
  rw [getElem?_contents (wellFormed_dequeueAllocated h n), List.getElem?_drop, getElem?_contents h,
    hl]
  by_cases hi : i < b.len - n
  · have h0 : b.capacity ≠ 0 := by omega
    have hr := ((wellFormed_iff b).mp h).2.2 h0
    rw [ite_eq_left hi, ite_eq_left (by omega)]
    have hg : (b.dequeueAllocated n).getIdx i = b.getIdx (n + i) := by
      rw [getIdx_eq (wellFormed_dequeueAllocated h n) (by rw [capacity_dequeueAllocated]; omega)
        (by rw [capacity_dequeueAllocated]; exact h0), getIdx_eq h (by omega) h0]
      simp only [dequeueAllocated, show min n b.len = n by omega,
        getIdx_eq h (show n ≤ b.capacity by omega) h0]
      simp only [capacity] at *
      by_cases h1 : b.readAt + n < b.storage.size <;>
        by_cases h2 : b.readAt + (n + i) < b.storage.size <;>
        simp only [h1, h2, ↓reduceIte] <;> split <;> omega
    rw [hg]
    rfl
  · rw [ite_eq_right hi, ite_eq_right (by omega)]

/-- Dequeuing leaves the free space past the queue as it was. -/
theorem getUnallocated_dequeueMany {b : RingBuffer} (h : b.wellFormed) (n : Nat) {o : Nat}
    (ho : o < b.window) : (b.dequeueMany n).1.getUnallocated o 1 = b.getUnallocated o 1 := by
  have hlen := len_le_capacity h
  have hl : (b.dequeueMany n).1.len = b.len - min n b.offered.size := rfl
  have hc := capacity_dequeueMany b n
  have hso := size_offered b
  have hw : (b.dequeueMany n).1.window = b.window + min n b.offered.size := by
    simp only [window, hc, hl]; omega
  simp only [window] at ho
  have hi := b.getIdx_lt (b.len + o) (by omega)
  simp only [getUnallocated, unallocatedRange, getIdx_dequeueMany, hl, hc, hw,
    show min n b.offered.size + (b.len - min n b.offered.size + o) = b.len + o by omega]
  simp only [window, show ¬ o > b.capacity - b.len + min n b.offered.size by omega,
    show ¬ o > b.capacity - b.len by omega, ↓reduceIte,
    show min (min 1 (b.capacity - b.len + min n b.offered.size - o))
      (b.capacity - b.getIdx (b.len + o)) = 1 by omega,
    show min (min 1 (b.capacity - b.len - o)) (b.capacity - b.getIdx (b.len + o)) = 1 by omega]
  rfl

theorem getUnallocated_dequeueSlice {b : RingBuffer} (h : b.wellFormed) (n : Nat) {o : Nat}
    (ho : o < b.window) : (b.dequeueSlice n).1.getUnallocated o 1 = b.getUnallocated o 1 := by
  have := len_dequeueMany b n
  simp only [dequeueSlice]
  rw [getUnallocated_dequeueMany (wellFormed_dequeueMany h n) _ (by
    simp only [window, capacity_dequeueMany] at ho ⊢; omega), getUnallocated_dequeueMany h n ho]

/-! ## Enqueuing -/

/-- Enqueuing appends the bytes that fit. -/
theorem contents_enqueueMany {b : RingBuffer} (h : b.wellFormed) (data : ByteArray) :
    (b.enqueueMany data).1.contents.bytes =
      b.contents.bytes ++ data.bytes.take (b.enqueueMany data).2 := by
  -- An empty buffer first moves `readAt` to 0, which changes no byte queued.
  suffices key : ∀ b : RingBuffer, b.wellFormed →
      ∀ n ≤ b.contiguousWindow, n ≤ data.size →
      ({ b with storage := data.copySlice 0 b.storage (b.getIdx b.len) n, len := b.len + n } :
        RingBuffer).contents.bytes = b.contents.bytes ++ data.bytes.take n by
    by_cases h0 : b.len = 0
    · have hw : ({ b with readAt := 0 } : RingBuffer).wellFormed := by
        rw [wellFormed_iff] at h ⊢
        exact ⟨h.1, fun _ => rfl, fun hc => Nat.pos_of_ne_zero hc⟩
      have := key _ hw _ (Nat.min_le_left _ data.size) (Nat.min_le_right _ _)
      have he := (contents_eq_nil hw).mpr h0
      simp only [enqueueMany, h0, ↓reduceIte] at this he ⊢
      rw [this, (contents_eq_nil h).mpr h0, he]
    · simp only [enqueueMany, h0, ↓reduceIte]
      exact key b h _ (Nat.min_le_left _ _) (Nat.min_le_right _ _)
  clear h b
  intro b h n hn hd
  have hlen := len_le_capacity h
  have hend := b.getIdx_add_contiguousWindow
  have hcw : b.contiguousWindow ≤ b.capacity - b.len := by simp only [contiguousWindow, window]; omega
  have hsz : (data.copySlice 0 b.storage (b.getIdx b.len) n).size = b.storage.size :=
    size_copy (by simp only [capacity] at hend; omega)
  generalize hb' :
    ({ b with storage := data.copySlice 0 b.storage (b.getIdx b.len) n, len := b.len + n } :
      RingBuffer) = b'
  have hcap : b'.capacity = b.capacity := by subst hb'; exact hsz
  have hlen' : b'.len = b.len + n := by subst hb'; rfl
  have hidx (i : Nat) : b'.getIdx i = b.getIdx i := by
    simp only [getIdx, hcap]; subst hb'; rfl
  have hw' : b'.wellFormed := by
    rw [wellFormed_iff] at h ⊢
    rw [hcap, hlen']
    subst hb'
    exact ⟨by omega, h.2⟩
  have hst : b'.storage.bytes = b.storage.bytes.take (b.getIdx b.len) ++ data.bytes.take n ++
      b.storage.bytes.drop (b.getIdx b.len + n) := by
    subst hb'
    simpa using ByteArray.bytes_copySlice (src := data) (srcOff := 0)
      (by simp only [capacity] at hend; omega) (by omega)
  have hL : b.storage.bytes.length = b.capacity := by simp [capacity]
  have hD : data.bytes.length = data.size := by simp
  apply List.ext_getElem?
  intro i
  rw [getElem?_contents hw', List.getElem?_append, length_contents h, getElem?_contents h, hidx,
    hlen']
  by_cases h0 : b.capacity = 0
  · obtain rfl : n = 0 := by omega
    simp only [show ¬ i < b.len + 0 by omega, show ¬ i < b.len by omega, ↓reduceIte,
      List.take_zero, List.getElem?_nil]
  have hr := ((wellFormed_iff b).mp h).2.2 h0
  have hwr := getIdx_eq h hlen h0
  by_cases hi : i < b.len
  · simp only [hi, show i < b.len + n by omega, ↓reduceIte, hst]
    have hir := getIdx_eq h (show i ≤ b.capacity by omega) h0
    rw [List.append_assoc, List.getElem?_append]
    simp only [List.length_take, hL, List.getElem?_append, List.getElem?_take, List.getElem?_drop, hD]
    split at hwr <;> split at hir
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    · omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      congr 1; omega
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  · by_cases hin : i < b.len + n
    · simp only [hi, hin, ↓reduceIte, hst]
      have hir := getIdx_eq h (show i ≤ b.capacity by omega) h0
      have e : b.getIdx i = b.getIdx b.len + (i - b.len) := by
        split at hwr <;> split at hir <;> omega
      rw [List.append_assoc, List.getElem?_append]
      simp only [List.length_take, hL, List.getElem?_append, List.getElem?_take, hD]
      rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
      congr 1; omega
    · simp only [hi, hin, ↓reduceIte, List.getElem?_take]
      rw [ite_eq_right (by omega)]

theorem enqueueMany_le (b : RingBuffer) (data : ByteArray) : (b.enqueueMany data).2 ≤ data.size := by
  simp only [enqueueMany]
  split <;> exact Nat.min_le_right _ _

theorem enqueueSlice_le (b : RingBuffer) (data : ByteArray) : (b.enqueueSlice data).2 ≤ data.size := by
  have h₁ := b.enqueueMany_le data
  have h₂ := (b.enqueueMany data).1.enqueueMany_le (data.extract (b.enqueueMany data).2 data.size)
  simp only [enqueueSlice, ByteArray.size_extract] at h₂ ⊢
  omega

theorem contents_enqueueSlice {b : RingBuffer} (h : b.wellFormed) (data : ByteArray) :
    (b.enqueueSlice data).1.contents.bytes =
      b.contents.bytes ++ data.bytes.take (b.enqueueSlice data).2 := by
  simp only [enqueueSlice]
  rw [contents_enqueueMany (wellFormed_enqueueMany h _), contents_enqueueMany h, List.append_assoc,
    List.take_add, ByteArray.bytes_extract, List.take_of_length_le (i := data.size) (by simp)]

/-! ## The free space

`writeUnallocated` writes past the queue without queuing, and
`enqueueUnallocated` then queues from the front of what was written. -/

/-- Free byte `o` is at storage index `getIdx (len + o)`. -/
theorem head?_getUnallocated {b : RingBuffer} {o : Nat} (ho : o < b.window) :
    (b.getUnallocated o 1).toList.head? = b.storage.bytes[b.getIdx (b.len + o)]? := by
  simp only [window] at ho
  have hi := b.getIdx_lt (b.len + o) (by omega)
  simp only [ByteArray.toList_eq_bytes, getUnallocated, unallocatedRange, window,
    show ¬ o > b.capacity - b.len by omega, ↓reduceIte,
    show min (min 1 (b.capacity - b.len - o)) (b.capacity - b.getIdx (b.len + o)) = 1 by omega,
    ByteArray.bytes_extract]
  rw [List.head?_drop, List.getElem?_take, ite_eq_left (by omega)]

/-- Copying one contiguous piece of data into storage, from index `start`
past `readAt`, writes those bytes and leaves the others. -/
theorem getElem?_copySlice {b : RingBuffer} (h : b.wellFormed) {data : ByteArray}
    {off start n k : Nat} (hn : start + n ≤ b.capacity) (he : b.getIdx start + n ≤ b.capacity)
    (hd : off + n ≤ data.size) (hk : k < b.capacity) :
    (data.copySlice off b.storage (b.getIdx start) n).bytes[b.getIdx k]? =
      if start ≤ k ∧ k < start + n then data.bytes[off + (k - start)]?
      else b.storage.bytes[b.getIdx k]? := by
  have h0 : b.capacity ≠ 0 := by omega
  have hr := ((wellFormed_iff b).mp h).2.2 h0
  have hs := getIdx_eq h (show start ≤ b.capacity by omega) h0
  have hki := getIdx_eq h (show k ≤ b.capacity by omega) h0
  have hL : b.storage.bytes.length = b.capacity := by simp [capacity]
  have hD : data.bytes.length = data.size := by simp
  rw [ByteArray.bytes_copySlice (by simpa only [capacity] using he) hd]
  generalize b.getIdx start = x at *
  generalize b.getIdx k = y at *
  simp only [List.getElem?_append, List.length_append, List.length_take, List.length_drop, hL, hD,
    List.getElem?_take, List.getElem?_drop]
  by_cases hc : start ≤ k ∧ k < start + n
  · have hy : y = x + (k - start) := by split at hs <;> split at hki <;> omega
    rw [ite_eq_left hc, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 1; omega
  · have hy : y < x ∨ x + n ≤ y := by split at hs <;> split at hki <;> omega
    rw [ite_eq_right hc]
    rcases hy with hy | hy
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    · rw [ite_eq_right (by omega)]
      congr 1; omega

theorem getIdx_writeUnallocated (b : RingBuffer) (offset : Nat) (data : ByteArray) (i : Nat) :
    (b.writeUnallocated offset data).1.getIdx i = b.getIdx i := by
  simp only [getIdx, capacity_writeUnallocated]
  rfl

theorem window_writeUnallocated (b : RingBuffer) (offset : Nat) (data : ByteArray) :
    (b.writeUnallocated offset data).1.window = b.window := by
  simp only [window, capacity_writeUnallocated, len_writeUnallocated]

/-- What storage holds after `writeUnallocated`, if all of the data fits. The
free space may wrap at the end of storage, and the data is then written in two
pieces. -/
theorem getElem?_writeUnallocated {b : RingBuffer} (h : b.wellFormed) {offset k : Nat}
    {data : ByteArray} (hfit : offset + data.size ≤ b.window) (hk : k < b.capacity) :
    (b.writeUnallocated offset data).1.storage.bytes[b.getIdx k]? =
      if b.len + offset ≤ k ∧ k < b.len + offset + data.size then
        data.bytes[k - (b.len + offset)]?
      else b.storage.bytes[b.getIdx k]? := by
  have hlen := len_le_capacity h
  have h0 : b.capacity ≠ 0 := by omega
  have hr := ((wellFormed_iff b).mp h).2.2 h0
  have hw : b.window = b.capacity - b.len := rfl
  have hx := b.getIdx_lt (b.len + offset) h0
  -- The first piece runs to the end of the data or of storage.
  have hr₁ : b.unallocatedRange offset data.size =
      (b.getIdx (b.len + offset), min data.size (b.capacity - b.getIdx (b.len + offset))) := by
    simp only [unallocatedRange, show ¬ offset > b.window by omega, ↓reduceIte]
    congr 1; omega
  generalize hn₁ : min data.size (b.capacity - b.getIdx (b.len + offset)) = n₁ at hr₁
  generalize hb₁ : ({ b with
    storage := data.copySlice 0 b.storage (b.getIdx (b.len + offset)) n₁ } : RingBuffer) = b₁
  have hc₁ : b₁.capacity = b.capacity := by
    subst hb₁; exact size_copy (by simp only [capacity] at hn₁ hx; omega)
  have hl₁ : b₁.len = b.len := by subst hb₁; rfl
  have hg₁ (i : Nat) : b₁.getIdx i = b.getIdx i := by
    simp only [getIdx, hc₁]; subst hb₁; rfl
  have hw₁ : b₁.wellFormed := by
    rw [wellFormed_iff] at h ⊢
    rw [hc₁]; subst hb₁; exact h
  have hs₁ := getElem?_copySlice h (data := data) (off := 0) (start := b.len + offset) (n := n₁)
    (by omega) (by omega) (by omega) hk
  -- The second starts at the front of storage, if there is one.
  have hr₂ : b₁.unallocatedRange (offset + n₁) (data.size - n₁) =
      (b.getIdx (b.len + offset + n₁), data.size - n₁) := by
    have hwin : b₁.window = b.window := by simp only [window, hc₁, hl₁]
    simp only [unallocatedRange, hwin, hg₁, hl₁, hc₁, show ¬ offset + n₁ > b.window by omega,
      ↓reduceIte, ← Nat.add_assoc]
    congr 1
    by_cases hz : data.size = n₁
    · omega
    · have h₁ := getIdx_eq h (show b.len + offset ≤ b.capacity by omega) h0
      have h₂ := getIdx_eq h (show b.len + offset + n₁ ≤ b.capacity by omega) h0
      split at h₁ <;> split at h₂ <;> omega
  have hs₂ := getElem?_copySlice hw₁ (data := data) (off := n₁) (start := b.len + offset + n₁)
    (n := data.size - n₁) (by omega)
    (by
      have := b₁.unallocatedRange_le (offset + n₁) (data.size - n₁)
      rw [hr₂] at this
      rwa [hg₁])
    (by omega) (hc₁ ▸ hk)
  have hst : (b.writeUnallocated offset data).1.storage =
      data.copySlice n₁ b₁.storage (b₁.getIdx (b.len + offset + n₁)) (data.size - n₁) := by
    simp only [writeUnallocated, hr₁, hb₁, hr₂, hg₁]
    rw [← hb₁]
  rw [hst, ← hg₁ k, hs₂, hg₁]
  have hst₁ : b₁.storage = data.copySlice 0 b.storage (b.getIdx (b.len + offset)) n₁ := by
    subst hb₁; rfl
  rw [hst₁, hs₁]
  by_cases hc : b.len + offset + n₁ ≤ k ∧ k < b.len + offset + data.size
  · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    congr 1; omega
  · rw [ite_eq_right (by omega)]
    by_cases hc' : b.len + offset ≤ k ∧ k < b.len + offset + n₁
    · rw [ite_eq_left hc', ite_eq_left (by omega), Nat.zero_add]
    · rw [ite_eq_right hc', ite_eq_right (by omega)]

/-- `writeUnallocated` queues nothing. -/
theorem contents_writeUnallocated {b : RingBuffer} (h : b.wellFormed) {offset : Nat}
    {data : ByteArray} (hfit : offset + data.size ≤ b.window) :
    (b.writeUnallocated offset data).1.contents.bytes = b.contents.bytes := by
  have hlen := len_le_capacity h
  apply List.ext_getElem?
  intro i
  rw [getElem?_contents (wellFormed_writeUnallocated h _ _), getElem?_contents h,
    len_writeUnallocated, getIdx_writeUnallocated]
  split
  · rw [getElem?_writeUnallocated h hfit (by omega), ite_eq_right (by omega)]
  · rfl

/-- `writeUnallocated` puts the data at its offset in the free space, and
leaves the rest of it. -/
theorem getUnallocated_writeUnallocated {b : RingBuffer} (h : b.wellFormed) {offset o : Nat}
    {data : ByteArray} (hfit : offset + data.size ≤ b.window) (ho : o < b.window) :
    ((b.writeUnallocated offset data).1.getUnallocated o 1).toList.head? =
      if offset ≤ o ∧ o < offset + data.size then data.bytes[o - offset]?
      else (b.getUnallocated o 1).toList.head? := by
  have ho' := ho
  simp only [window] at ho'
  rw [head?_getUnallocated (by rwa [window_writeUnallocated]), head?_getUnallocated ho,
    len_writeUnallocated, getIdx_writeUnallocated, getElem?_writeUnallocated h hfit (by omega)]
  by_cases hc : offset ≤ o ∧ o < offset + data.size
  · rw [ite_eq_left (by omega), ite_eq_left hc]
    congr 1; omega
  · rw [ite_eq_right (by omega), ite_eq_right hc]

/-- `enqueueUnallocated` queues the first bytes of the free space. -/
theorem contents_enqueueUnallocated {b : RingBuffer} (h : b.wellFormed) {n : Nat}
    (hn : n ≤ b.window) :
    ∃ bs : List UInt8, (b.enqueueUnallocated n).contents.bytes = b.contents.bytes ++ bs ∧
      bs.length = n ∧ ∀ o < n, bs[o]? = (b.getUnallocated o 1).toList.head? := by
  have h' := wellFormed_enqueueUnallocated h n
  have hl : (b.enqueueUnallocated n).len = b.len + n := by rw [len_enqueueUnallocated]; omega
  have hget (i : Nat) : (b.enqueueUnallocated n).contents.bytes[i]? =
      if i < b.len + n then b.storage.bytes[b.getIdx i]? else none := by
    rw [getElem?_contents h', hl]; rfl
  refine ⟨(b.enqueueUnallocated n).contents.bytes.drop b.len, ?_, ?_, fun o ho => ?_⟩
  · apply List.ext_getElem?
    intro i
    rw [List.getElem?_append, length_contents h, getElem?_contents h, hget]
    by_cases hi : i < b.len
    · rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left (by omega)]
    · rw [ite_eq_right hi, List.getElem?_drop, hget, show b.len + (i - b.len) = i by omega]
  · rw [List.length_drop, length_contents h', hl]; omega
  · rw [List.getElem?_drop, hget, ite_eq_left (by omega), head?_getUnallocated (by omega)]

/-- Once `n` free bytes are queued, the free space starts `n` further on. -/
theorem getUnallocated_enqueueUnallocated {b : RingBuffer} {n o : Nat}
    (ho : o + n < b.window) :
    ((b.enqueueUnallocated n).getUnallocated o 1).toList.head? =
      (b.getUnallocated (o + n) 1).toList.head? := by
  have hl : (b.enqueueUnallocated n).len = b.len + n := by rw [len_enqueueUnallocated]; omega
  have hw : (b.enqueueUnallocated n).window = b.window - n := by
    simp only [window, capacity_enqueueUnallocated, hl]; omega
  rw [head?_getUnallocated (by omega), head?_getUnallocated ho, hl,
    show b.len + n + o = b.len + (o + n) by omega]
  rfl

end RingBuffer

end Smollet.Storage
