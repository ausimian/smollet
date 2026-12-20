import Smollet.Storage.RingBuffer

/-!
# Ring buffers stay well formed

Every operation the socket uses keeps a ring buffer's capacity, and keeps it
`wellFormed`: the queued bytes fit the storage and the read position is in
it. The step invariant `buffersWellFormed` follows from these.
-/

namespace Smollet.Storage

/-- Copying a slice into a byte array leaves its size alone when the slice
ends inside it. -/
theorem _root_.ByteArray.size_copySlice {src dest : ByteArray} {srcOff destOff len : Nat}
    {exact : Bool} (h : destOff + min len (src.size - srcOff) ≤ dest.size) :
    (src.copySlice srcOff dest destOff len exact).size = dest.size := by
  simp only [ByteArray.copySlice, ByteArray.size, Array.size_append, Array.size_extract]
  simp only [ByteArray.size] at h
  omega

namespace RingBuffer

theorem wellFormed_iff (b : RingBuffer) :
    b.wellFormed ↔ b.length ≤ b.capacity ∧ (b.capacity = 0 → b.readAt = 0) ∧
      (b.capacity ≠ 0 → b.readAt < b.capacity) := by
  simp only [wellFormed, Bool.and_eq_true, decide_eq_true_eq]
  split <;> simp_all

theorem getIdx_le (b : RingBuffer) (idx : Nat) : b.getIdx idx ≤ b.capacity := by
  simp only [getIdx]
  split
  · exact Nat.le_of_lt (Nat.mod_lt _ (by assumption))
  · exact Nat.zero_le _

theorem getIdx_lt (b : RingBuffer) (idx : Nat) (h : b.capacity ≠ 0) :
    b.getIdx idx < b.capacity := by
  simp only [getIdx, show b.capacity > 0 by omega, ↓reduceIte]
  exact Nat.mod_lt _ (by omega)

/-! ## Capacity -/

@[simp] theorem capacity_clear (b : RingBuffer) : b.clear.capacity = b.capacity := rfl

@[simp] theorem capacity_new (n : Nat) : (new n).capacity = n := by
  simp [new, capacity, ByteArray.size]

/-- Copying at most `n` bytes into storage at `s` keeps its size, when
`[s, s + n)` is inside it. -/
theorem size_copy {data dest : ByteArray} {off s n : Nat} (h : s + n ≤ dest.size) :
    (data.copySlice off dest s n).size = dest.size := by
  rw [ByteArray.size_copySlice]
  omega

theorem getIdx_add_contiguousWindow (b : RingBuffer) :
    b.getIdx b.length + b.contiguousWindow ≤ b.capacity := by
  have := b.getIdx_le b.length
  simp only [contiguousWindow]
  omega

@[simp] theorem capacity_enqueueMany (b : RingBuffer) (data : ByteArray) :
    (b.enqueueMany data).1.capacity = b.capacity := by
  -- Whether or not `readAt` moves to 0 first, the copy lands in the
  -- contiguous free space.
  have key (b' : RingBuffer) (n : Nat) (hn : n ≤ b'.contiguousWindow) :
      (data.copySlice 0 b'.storage (b'.getIdx b'.length) n).size = b'.storage.size := by
    have := b'.getIdx_add_contiguousWindow
    exact size_copy (by simp only [capacity] at this; omega)
  by_cases h0 : b.length = 0
  · have := key { b with readAt := 0 } (min ({ b with readAt := 0 } : RingBuffer).contiguousWindow
      data.size) (Nat.min_le_left _ _)
    simpa [enqueueMany, capacity, h0] using this
  · have := key b (min b.contiguousWindow data.size) (Nat.min_le_left _ _)
    simpa [enqueueMany, capacity, h0] using this

@[simp] theorem capacity_enqueueSlice (b : RingBuffer) (data : ByteArray) :
    (b.enqueueSlice data).1.capacity = b.capacity := by
  simp [enqueueSlice]

@[simp] theorem capacity_dequeueMany (b : RingBuffer) (n : Nat) :
    (b.dequeueMany n).1.capacity = b.capacity := rfl

@[simp] theorem capacity_dequeueSlice (b : RingBuffer) (n : Nat) :
    (b.dequeueSlice n).1.capacity = b.capacity := rfl

@[simp] theorem capacity_dequeueAllocated (b : RingBuffer) (n : Nat) :
    (b.dequeueAllocated n).capacity = b.capacity := rfl

@[simp] theorem capacity_enqueueUnallocated (b : RingBuffer) (n : Nat) :
    (b.enqueueUnallocated n).capacity = b.capacity := rfl

theorem unallocatedRange_le (b : RingBuffer) (offset size : Nat) :
    (b.unallocatedRange offset size).1 + (b.unallocatedRange offset size).2 ≤ b.capacity := by
  have := b.getIdx_le (b.length + offset)
  simp only [unallocatedRange]
  split <;> simp only <;> omega

@[simp] theorem capacity_writeUnallocated (b : RingBuffer) (offset : Nat) (data : ByteArray) :
    (b.writeUnallocated offset data).1.capacity = b.capacity := by
  -- The second piece's range is taken from the buffer with the first
  -- written, which has the same capacity.
  have h₁ := b.unallocatedRange_le offset data.size
  generalize hr₁ : b.unallocatedRange offset data.size = r₁ at h₁
  have hs₁ : (data.copySlice 0 b.storage r₁.1 r₁.2).size = b.storage.size :=
    size_copy (by simp only [capacity] at h₁; omega)
  generalize hb₁ :
    ({ b with storage := data.copySlice 0 b.storage r₁.1 r₁.2 } : RingBuffer) = b₁
  have hc : b₁.capacity = b.capacity := by subst hb₁; exact hs₁
  have h₂ := b₁.unallocatedRange_le (offset + r₁.2) (data.size - r₁.2)
  simp only [writeUnallocated, hr₁, hb₁]
  simp only [capacity] at hc h₂ ⊢
  rw [← hb₁] at h₂ hc ⊢
  rw [size_copy] <;> simp_all

/-! ## Well-formedness -/

@[simp] theorem wellFormed_new (n : Nat) : (new n).wellFormed := by
  simp [wellFormed, new, capacity, ByteArray.size]
  omega

@[simp] theorem wellFormed_clear (b : RingBuffer) : b.clear.wellFormed := by
  simp only [wellFormed_iff, capacity_clear]
  simp [clear]
  omega

theorem wellFormed_enqueueMany {b : RingBuffer} (h : b.wellFormed) (data : ByteArray) :
    (b.enqueueMany data).1.wellFormed := by
  have hw (b' : RingBuffer) : b'.contiguousWindow ≤ b'.capacity - b'.length := by
    simp only [contiguousWindow, window, len]
    omega
  rw [wellFormed_iff] at h ⊢
  rw [capacity_enqueueMany]
  by_cases h0 : b.length = 0
  · have := hw { b with readAt := 0 }
    simp only [enqueueMany, h0, ↓reduceIte] at this ⊢
    simp only [capacity] at *
    refine ⟨?_, ?_, ?_⟩ <;> intros <;> first | trivial | omega
  · have := hw b
    simp only [enqueueMany, h0, ↓reduceIte]
    simp only [capacity] at *
    refine ⟨?_, ?_, ?_⟩ <;> intros <;> first | trivial | omega

theorem wellFormed_enqueueSlice {b : RingBuffer} (h : b.wellFormed) (data : ByteArray) :
    (b.enqueueSlice data).1.wellFormed := by
  simp only [enqueueSlice]
  exact wellFormed_enqueueMany (wellFormed_enqueueMany h _) _

theorem wellFormed_dequeueMany {b : RingBuffer} (h : b.wellFormed) (n : Nat) :
    (b.dequeueMany n).1.wellFormed := by
  rw [wellFormed_iff] at h ⊢
  rw [capacity_dequeueMany]
  simp only [dequeueMany, getIdx]
  refine ⟨by omega, fun h0 => ?_, fun h0 => ?_⟩
  · simp [h0]
  · simp only [show b.capacity > 0 by omega, ↓reduceIte]
    exact Nat.mod_lt _ (Nat.pos_of_ne_zero h0)

theorem wellFormed_dequeueSlice {b : RingBuffer} (h : b.wellFormed) (n : Nat) :
    (b.dequeueSlice n).1.wellFormed := by
  simp only [dequeueSlice]
  exact wellFormed_dequeueMany (wellFormed_dequeueMany h _) _

theorem wellFormed_dequeueAllocated {b : RingBuffer} (h : b.wellFormed) (n : Nat) :
    (b.dequeueAllocated n).wellFormed := by
  rw [wellFormed_iff] at h ⊢
  rw [capacity_dequeueAllocated]
  simp only [dequeueAllocated]
  refine ⟨by omega, fun h0 => ?_, fun h0 => b.getIdx_lt _ h0⟩
  simp [getIdx, h0]

theorem wellFormed_writeUnallocated {b : RingBuffer} (h : b.wellFormed) (offset : Nat)
    (data : ByteArray) : (b.writeUnallocated offset data).1.wellFormed := by
  rw [wellFormed_iff] at h ⊢
  rw [capacity_writeUnallocated]
  simpa [writeUnallocated] using h

theorem wellFormed_enqueueUnallocated {b : RingBuffer} (h : b.wellFormed) (n : Nat) :
    (b.enqueueUnallocated n).wellFormed := by
  rw [wellFormed_iff] at h ⊢
  rw [capacity_enqueueUnallocated]
  simp only [enqueueUnallocated, window, len]
  omega

/-! ## Lengths -/

theorem len_le_capacity {b : RingBuffer} (h : b.wellFormed) : b.len ≤ b.capacity :=
  ((wellFormed_iff b).mp h).1

theorem len_enqueueMany (b : RingBuffer) (data : ByteArray) :
    (b.enqueueMany data).1.len = b.len + (b.enqueueMany data).2 := by
  simp only [enqueueMany, len]
  split <;> rfl

theorem len_enqueueSlice (b : RingBuffer) (data : ByteArray) :
    b.len ≤ (b.enqueueSlice data).1.len := by
  simp only [enqueueSlice, len_enqueueMany]
  omega

theorem len_dequeueMany (b : RingBuffer) (n : Nat) :
    (b.dequeueMany n).1.len + (b.dequeueMany n).2.size = b.len := by
  simp only [dequeueMany, offered, len, ByteArray.size_extract]
  omega

theorem len_dequeueSlice (b : RingBuffer) (n : Nat) :
    (b.dequeueSlice n).1.len + (b.dequeueSlice n).2.size = b.len := by
  have h₁ := len_dequeueMany b n
  have h₂ := len_dequeueMany (b.dequeueMany n).1 (n - (b.dequeueMany n).2.size)
  simp only [dequeueSlice, ByteArray.size_append]
  omega

theorem len_dequeueAllocated (b : RingBuffer) (n : Nat) :
    (b.dequeueAllocated n).len = b.len - n := by
  simp only [dequeueAllocated, len]
  omega

theorem len_writeUnallocated (b : RingBuffer) (offset : Nat) (data : ByteArray) :
    (b.writeUnallocated offset data).1.len = b.len := rfl

theorem len_enqueueUnallocated (b : RingBuffer) (n : Nat) :
    (b.enqueueUnallocated n).len = b.len + min n b.window := rfl

theorem size_getAllocated (b : RingBuffer) (offset size : Nat) :
    (b.getAllocated offset size).size ≤ min size (b.len - offset) := by
  simp only [getAllocated, len]
  split
  · simp
  · simp only [ByteArray.size_extract]
    omega

/-- The bytes `getAllocated` returns are those `readAllocated` reads for as
many: the first contiguous piece is all of them. -/
theorem readAllocated_getAllocated (b : RingBuffer) (offset size : Nat) :
    b.readAllocated offset (b.getAllocated offset size).size = b.getAllocated offset size := by
  have hidx := b.getIdx_le offset
  unfold readAllocated
  generalize hd : b.getAllocated offset size = d
  have hk : b.getAllocated offset d.size = d := by
    subst hd
    simp only [getAllocated, capacity] at hidx ⊢
    split
    · simp
    · simp only [ByteArray.size_extract]
      congr 2
      omega
  have he : b.getAllocated (offset + d.size) 0 = .empty := by
    simp only [getAllocated]
    split
    · rfl
    · apply ByteArray.ext
      simp
  simp only [hk, Nat.sub_self, he, ByteArray.append_empty]

end RingBuffer

end Smollet.Storage
