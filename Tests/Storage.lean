import Smollet
import Tests.Harness

/-!
# Storage

smoltcp 0.14.0's unit tests for `storage::RingBuffer` and `storage::Assembler`.

The ring buffer tests are adapted. smoltcp's tests write through the
mutable slices its methods return. Here a dequeue that the Rust test follows
with a write (`*ring.dequeue_one().unwrap() = b'.'`) is `dequeueOver`, which
writes the same bytes over the freed storage, so the storage the tests
compare comes out the same. Tests of the element-at-a-time methods
(`enqueue_one`, `dequeue_one` and their `_with` forms), which the socket
does not use, are not ported.
-/

namespace Smollet.Tests.Storage

open Smollet.Storage

def bs (s : String) : ByteArray := s.toUTF8

def str (b : ByteArray) : String := String.ofList (b.toList.map fun x => Char.ofNat x.toNat)

/-- A ring of `s.length` bytes of storage holding `s`, nothing queued. -/
def ring (s : String) : RingBuffer := { RingBuffer.new s.length with storage := bs s }

/-- Dequeue `s.length` bytes and write `s` over the storage they occupied,
as the Rust tests do through the slice `dequeue_many` returns. -/
def dequeueOver (b : RingBuffer) (s : String) : RingBuffer × String :=
  let start := b.readAt
  let (b, d) := b.dequeueMany s.length
  ({ b with storage := (bs s).copySlice 0 b.storage start d.size }, str d)

/-- `dequeueOver` one byte at a time, as `dequeue_one` loops do. -/
def dequeueOneOver (b : RingBuffer) (n : Nat) : RingBuffer :=
  (List.range n).foldl (fun b _ => (dequeueOver b ".").1) b

/-! ## Ring buffer -/

def ringBuffer : TestM Unit := do
  -- test_buffer_length_changes
  let r := RingBuffer.new 2
  check "length_changes: empty" (r.isEmpty && !r.isFull && r.len == 0 && r.capacity == 2 && r.window == 2)
  let r := { r with length := 1 }
  check "length_changes: one" (!r.isEmpty && !r.isFull && r.len == 1 && r.window == 1)
  let r := { r with length := 2 }
  check "length_changes: full" (!r.isEmpty && r.isFull && r.len == 2 && r.window == 0)

  -- test_buffer_enqueue_many_with
  let r := ring "............"
  check "enqueue_many_with: offers all" (r.contiguousWindow == 12)
  let (r, n) := r.enqueueMany (bs "ab")
  checkEq "enqueue_many_with: ab" (n, r.len, str r.storage) (2, 2, "ab..........")
  check "enqueue_many_with: offers the rest" (r.contiguousWindow == 10)
  -- The Rust test writes four bytes but enqueues two.
  let r := { r with storage := (bs "cdXX").copySlice 0 r.storage 2 4 }
  let (r, _) := r.enqueueMany (bs "cd")
  checkEq "enqueue_many_with: cd" (r.len, str r.storage) (4, "abcdXX......")
  let (r, _) := r.enqueueMany (bs "efgh")
  checkEq "enqueue_many_with: efgh" (r.len, str r.storage) (8, "abcdefgh....")
  let r := dequeueOneOver r 4
  checkEq "enqueue_many_with: dequeue 4" (r.len, str r.storage) (4, "....efgh....")
  check "enqueue_many_with: offers to the end" (r.contiguousWindow == 4)
  let (r, _) := r.enqueueMany (bs "ijkl")
  checkEq "enqueue_many_with: ijkl" (r.len, str r.storage) (8, "....efghijkl")
  check "enqueue_many_with: offers the wrapped space" (r.contiguousWindow == 4)
  let (r, _) := r.enqueueMany (bs "abcd")
  checkEq "enqueue_many_with: wraps" (r.len, str r.storage) (12, "abcdefghijkl")
  let r := dequeueOneOver r 4
  checkEq "enqueue_many_with: dequeue 4 more" (r.len, str r.storage) (8, "abcd....ijkl")

  -- test_buffer_enqueue_many
  let (r, _) := (ring "............").enqueueMany (bs "abcdefgh")
  checkEq "enqueue_many: 8" (r.len, str r.storage) (8, "abcdefgh....")
  let (r, n) := r.enqueueMany (bs "ijklmnop")
  checkEq "enqueue_many: stops at the end" (n, r.len, str r.storage) (4, 12, "abcdefghijkl")

  -- test_buffer_enqueue_slice
  let (r, n) := (ring "............").enqueueSlice (bs "abcdefgh")
  checkEq "enqueue_slice: 8" (n, r.len, str r.storage) (8, 8, "abcdefgh....")
  let r := dequeueOneOver r 4
  checkEq "enqueue_slice: dequeue 4" (r.len, str r.storage) (4, "....efgh....")
  let (r, n) := r.enqueueSlice (bs "ijklabcd")
  checkEq "enqueue_slice: wraps" (n, r.len, str r.storage) (8, 12, "abcdefghijkl")

  -- test_buffer_dequeue_many_with
  let (r, _) := (ring "............").enqueueSlice (bs "abcdefghijkl")
  checkEq "dequeue_many_with: offers all" (str r.offered) "abcdefghijkl"
  let (r, d) := dequeueOver r "...."
  checkEq "dequeue_many_with: 4" (d, r.len, str r.storage) ("abcd", 8, "....efghijkl")
  checkEq "dequeue_many_with: offers the rest" (str r.offered) "efghijkl"
  let (r, _) := dequeueOver r "...."
  checkEq "dequeue_many_with: 4 more" (r.len, str r.storage) (4, "........ijkl")
  let (r, n) := r.enqueueSlice (bs "abcd")
  checkEq "dequeue_many_with: refill" (n, r.len) (4, 8)
  checkEq "dequeue_many_with: offers to the end" (str r.offered) "ijkl"
  let (r, _) := dequeueOver r "...."
  checkEq "dequeue_many_with: offers the wrapped data" (str r.offered) "abcd"
  let (r, _) := dequeueOver r "...."
  checkEq "dequeue_many_with: empty" (r.len, str r.storage) (0, "............")

  -- test_buffer_dequeue_many
  let (r, _) := (ring "............").enqueueSlice (bs "abcdefghijkl")
  let (r, d) := dequeueOver r "........"
  checkEq "dequeue_many: 8" (d, r.len, str r.storage) ("abcdefgh", 4, "........ijkl")
  let (r, d) := r.dequeueMany 8
  checkEq "dequeue_many: stops at the end" (str d, r.len) ("ijkl", 0)

  -- test_buffer_dequeue_slice
  let (r, _) := (ring "............").enqueueSlice (bs "abcdefghijkl")
  let (r, d) := r.dequeueSlice 8
  checkEq "dequeue_slice: 8" (str d, r.len) ("abcdefgh", 4)
  let (r, n) := r.enqueueSlice (bs "abcd")
  checkEq "dequeue_slice: refill" n 4
  let (r, d) := r.dequeueSlice 8
  checkEq "dequeue_slice: wraps" (str d, r.len) ("ijklabcd", 0)

  -- test_buffer_get_unallocated
  let r := ring "............"
  checkEq "get_unallocated: past the window" (str (r.getUnallocated 16 4)) ""
  let (r, _) := r.writeUnallocated 0 (bs "abcd")
  checkEq "get_unallocated: written" (str r.storage) "abcd........"
  let (r, n) := r.enqueueMany (r.getUnallocated 0 4)
  checkEq "get_unallocated: enqueued" (n, r.len) (4, 4)
  let (r, _) := r.writeUnallocated 4 (bs "ijkl")
  checkEq "get_unallocated: at an offset" (str r.storage) "abcd....ijkl"
  let (r, _) := r.enqueueMany (bs "EFGHIJKL")
  let (r, _) := dequeueOver r "abcd"
  checkEq "get_unallocated: refilled" (r.len, str r.storage) (8, "abcdEFGHIJKL")
  checkEq "get_unallocated: wrapped" (str (r.getUnallocated 0 8)) "abcd"
  let (r, _) := r.writeUnallocated 0 (bs "ABCD")
  checkEq "get_unallocated: written wrapped" (str r.storage) "ABCDEFGHIJKL"

  -- test_buffer_write_unallocated
  let (r, _) := (ring "............").enqueueMany (bs "abcdef")
  let (r, _) := dequeueOver r "ABCDEF"
  let (r, n) := r.writeUnallocated 0 (bs "ghi")
  checkEq "write_unallocated: ghi" (n, str (r.getUnallocated 0 3)) (3, "ghi")
  let (r, n) := r.writeUnallocated 3 (bs "jklmno")
  checkEq "write_unallocated: wraps" (n, str (r.getUnallocated 3 3)) (6, "jkl")
  let (r, n) := r.writeUnallocated 9 (bs "pqrstu")
  checkEq "write_unallocated: window-limited" (n, str (r.getUnallocated 9 3)) (3, "pqr")

  -- test_buffer_get_allocated
  let r := ring "............"
  checkEq "get_allocated: past the data" (str (r.getAllocated 16 4)) ""
  checkEq "get_allocated: empty" (str (r.getAllocated 0 4)) ""
  let (r, n) := r.enqueueSlice (bs "abcd")
  checkEq "get_allocated: abcd" (n, str (r.getAllocated 0 8)) (4, "abcd")
  let (r, n) := r.enqueueSlice (bs "efghijkl")
  let (r, _) := dequeueOver r "...."
  checkEq "get_allocated: at an offset" (n, str (r.getAllocated 4 8)) (8, "ijkl")
  let (r, n) := r.enqueueSlice (bs "abcd")
  checkEq "get_allocated: stops at the end" (n, str (r.getAllocated 4 8)) (4, "ijkl")

  -- test_buffer_read_allocated
  let (r, _) := (ring "............").enqueueMany (bs "abcdefghijkl")
  checkEq "read_allocated: 6" (str (r.readAllocated 0 6)) "abcdef"
  let (r, _) := dequeueOver r "ABCDEF"
  let (r, _) := r.enqueueMany (bs "mno")
  checkEq "read_allocated: wraps" (str (r.readAllocated 3 6)) "jklmno"
  checkEq "read_allocated: short" (str (r.readAllocated 6 6)) "mno"

  -- test_buffer_with_no_capacity
  let r := RingBuffer.new 0
  check "no_capacity: unallocated" (r.getUnallocated 0 0).isEmpty
  check "no_capacity: allocated" (r.getAllocated 0 0).isEmpty
  let r := r.dequeueAllocated 0
  let (r, n) := r.enqueueMany ByteArray.empty
  checkEq "no_capacity: enqueue" (n, r.readAt, r.len) (0, 0, 0)
  check "no_capacity: full" r.isFull
  checkEq "no_capacity: contiguous window" r.contiguousWindow 0

  -- test_buffer_write_wholly
  let (r, _) := (ring "........").enqueueMany (bs "ab")
  let (r, _) := r.enqueueMany (bs "cd")
  let (r, d) := r.dequeueMany 4
  checkEq "write_wholly: dequeued" (str d, r.len, r.readAt) ("abcd", 0, 4)
  let (r, n) := r.enqueueMany (bs "ABCDEFGH")
  checkEq "write_wholly: an empty buffer starts again at 0" (n, r.readAt) (8, 0)

  -- Replay constructors.
  let r := RingBuffer.ofParts 8 6 (bs "abcd")
  checkEq "ofParts: wraps" (r.readAt, r.len, str r.contents) (6, 4, "abcd")
  checkEq "ofParts: offers to the end" (str r.offered) "ab"

/-! ## Assembler -/

/-- An assembler of capacity 4, smoltcp's default build, holding `contigs`
as `(hole, data)` pairs: smoltcp's `contigs!`. -/
def contigs (l : List (Nat × Nat)) : Assembler :=
  { capacity := 4, contigs := l.map fun (h, d) => ⟨h, d⟩ }

def new : Assembler := Assembler.new 4

def addOk (a : Assembler) (offset size : Nat) : Option Assembler :=
  match a.add offset size with
  | .ok a => some a
  | .error _ => none

/-- Add each `(offset, size)` in turn, `none` if any fails. -/
def adds (a : Assembler) (l : List (Nat × Nat)) : Option Assembler :=
  l.foldlM (fun a (o, s) => addOk a o s) a

def isTooManyHoles {α : Type} : Except TooManyHoles α → Bool
  | .error _ => true
  | .ok _ => false

/-- A deterministic stand-in for `rand::thread_rng` in `test_random`:
a 64-bit linear congruential generator (Knuth's MMIX constants). -/
def lcg (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

/-- A number in `[lo, hi)` from the generator's high bits. -/
def randRange (s : UInt64) (lo hi : Nat) : Nat := lo + (s >>> 33).toNat % (hi - lo)

/-- The contigs a bitmap describes, as `test_random`'s model computes them. -/
def bitmapContigs (map : Array Bool) : List (Nat × Nat) := Id.run do
  let mut out := #[]
  let mut hole := 0
  let mut data := 0
  for b in map do
    if b then data := data + 1
    else
      if data != 0 then
        out := out.push (hole, data)
        hole := 0
        data := 0
      hole := hole + 1
  return out.toList

/-- smoltcp's `test_random`: random adds checked against a bitmap, with a
fixed seed. -/
def randomAgainstBitmap : Bool := Id.run do
  let maxIndex := 256
  let mut seed : UInt64 := 0x736d6f6c6c6574
  for maxSize in [2, 5, 10, 100] do
    for _ in [0:300] do
      let mut assr := new
      let mut map := Array.replicate maxIndex false
      for _ in [0:60] do
        seed := lcg seed
        let offset := randRange seed 0 (maxIndex - maxSize - 1)
        seed := lcg seed
        let size := randRange seed 1 (maxSize + 1)
        let res := assr.add offset size
        let map2 := (List.range size).foldl (fun m i => m.set! (offset + i) true) map
        let wanted := bitmapContigs map2
        match res with
        | .error _ => if wanted.length ≤ 4 then return false
        | .ok a =>
          if wanted.length > 4 then return false
          if a != contigs wanted then return false
          assr := a
          map := map2
  return true

def assembler : TestM Unit := do
  checkEq "new" new (contigs [])
  checkEq "empty_add_full" (addOk new 0 16) (some (contigs [(0, 16)]))
  checkEq "empty_add_front" (addOk new 0 4) (some (contigs [(0, 4)]))
  checkEq "empty_add_back" (addOk new 12 4) (some (contigs [(12, 4)]))
  checkEq "empty_add_mid" (addOk new 4 8) (some (contigs [(4, 8)]))
  checkEq "partial_add_front" (addOk (contigs [(4, 8)]) 0 4) (some (contigs [(0, 12)]))
  checkEq "partial_add_back" (addOk (contigs [(4, 8)]) 12 4) (some (contigs [(4, 12)]))
  checkEq "partial_add_front_overlap" (addOk (contigs [(4, 8)]) 0 8) (some (contigs [(0, 12)]))
  checkEq "partial_add_front_overlap_split" (addOk (contigs [(4, 8)]) 2 6)
    (some (contigs [(2, 10)]))
  checkEq "partial_add_back_overlap" (addOk (contigs [(4, 8)]) 8 8) (some (contigs [(4, 12)]))
  checkEq "partial_add_back_overlap_split" (addOk (contigs [(4, 8)]) 10 4)
    (some (contigs [(4, 10)]))
  checkEq "partial_add_both_overlap" (addOk (contigs [(4, 8)]) 0 16) (some (contigs [(0, 16)]))
  checkEq "partial_add_both_overlap_split" (addOk (contigs [(4, 8)]) 2 12)
    (some (contigs [(2, 12)]))
  let full := adds new [(10, 3), (20, 3), (30, 3), (40, 3)]
  check "rejected_add_keeps_state" (full.any fun a => isTooManyHoles (a.add 1 3))
  checkEq "empty_remove_front" (contigs []).removeFront (contigs [], 0)
  checkEq "trailing_hole_remove_front" (contigs [(0, 4)]).removeFront (contigs [], 4)
  checkEq "trailing_data_remove_front" (contigs [(0, 4), (4, 4)]).removeFront
    (contigs [(4, 4)], 4)
  checkEq "boundary_case_remove_front" (contigs [(0, 2), (1, 1), (1, 1), (1, 1)]).removeFront
    (contigs [(1, 1), (1, 1), (1, 1)], 2)
  checkEq "shrink_next_hole" (adds new [(100, 10), (50, 10), (40, 30)])
    (some (contigs [(40, 30), (30, 10)]))
  checkEq "join_two" (adds new [(10, 10), (50, 10), (15, 40)]) (some (contigs [(10, 50)]))
  checkEq "join_two_reversed" (adds new [(50, 10), (10, 10), (15, 40)])
    (some (contigs [(10, 50)]))
  checkEq "join_two_overlong" (adds new [(50, 10), (10, 10), (15, 60)])
    (some (contigs [(10, 65)]))
  checkEq "iter_empty" new.ranges []
  checkEq "iter_full" ((addOk new 0 16).map (·.ranges)) (some [(0, 16)])
  checkEq "iter_one_front" ((addOk new 0 4).map (·.ranges)) (some [(0, 4)])
  checkEq "iter_one_back" ((addOk new 12 4).map (·.ranges)) (some [(12, 16)])
  checkEq "iter_one_mid" ((addOk new 4 8).map (·.ranges)) (some [(4, 12)])
  checkEq "iter_one_trailing_gap" (contigs [(4, 8)]).ranges [(4, 12)]
  checkEq "iter_two_split" (contigs [(2, 6), (4, 1)]).ranges [(2, 8), (12, 13)]
  checkEq "iter_three_split" (contigs [(2, 6), (2, 1), (2, 2)]).ranges
    [(2, 8), (10, 11), (13, 15)]
  check "issue_694" (adds new [(0, 1), (2, 1), (1, 1)]).isSome
  let fifty := addOk new 50 10
  checkEq "add_then_remove_front"
    (fifty.bind fun a => (a.addThenRemoveFront 10 10).toOption)
    (some (contigs [(10, 10), (30, 10)], 0))
  checkEq "add_then_remove_front_at_front"
    (fifty.bind fun a => (a.addThenRemoveFront 0 10).toOption) (some (contigs [(40, 10)], 10))
  checkEq "add_then_remove_front_at_front_touch"
    (fifty.bind fun a => (a.addThenRemoveFront 0 50).toOption) (some (contigs [], 60))
  check "add_then_remove_front_at_front_full"
    (full.any fun a => isTooManyHoles (a.addThenRemoveFront 1 3))
  checkEq "add_then_remove_front_at_front_full_offset_0"
    (full.bind fun a => (a.addThenRemoveFront 0 3).toOption |>.map (·.2)) (some 3)
  check "random" randomAgainstBitmap
  -- Replay constructors.
  checkEq "ofRanges inverts ranges" (Assembler.ofRanges 4 [(2, 8), (10, 11), (13, 15)])
    (contigs [(2, 6), (2, 1), (2, 2)])

end Smollet.Tests.Storage
