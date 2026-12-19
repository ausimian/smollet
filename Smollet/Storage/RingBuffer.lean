import Smollet.Bytes

/-!
# Ring buffer

smoltcp 0.14.0's `storage::RingBuffer`, specialised to bytes, as the TCP
socket uses it for its send and receive buffers (`SocketBuffer`). Storage is a
`ByteArray` written and read in slices, never byte by byte.

Only the operations the socket uses are ported. smoltcp's closure-taking
methods become pairs of plain functions: `enqueue_many_with` with a copying
closure is `enqueueMany`, and `dequeue_many_with` is `offered` (the slice
the closure is given) followed by `dequeueMany` (how many bytes it took).

Where the data starts in storage, `readAt`, is observable: smoltcp sends and
offers contiguous slices, so where the ring wraps decides segment sizes. Its
quirks are kept:

- `readAt` returns to 0 only in `clear` and at the start of `enqueueMany`
  when the buffer is empty, even if nothing is then enqueued. Dequeuing the
  last byte, and the `*Unallocated` operations, leave it where it is.
- With capacity 0 every index is 0, as smoltcp's `get_idx` guards.

Where smoltcp asserts (`enqueue_unallocated`, `dequeue_allocated`, and the
sizes a closure may return), these functions clamp instead, so a buffer's
length never exceeds its capacity. The socket never relies on the clamp.
-/

namespace Smollet.Storage

/-- A ring buffer of bytes. `storage.size` is the capacity; the `length`
bytes queued start at `readAt` and wrap at the end of storage. -/
structure RingBuffer where
  storage : ByteArray
  readAt : Nat
  length : Nat
  deriving Inhabited

namespace RingBuffer

/-- An empty buffer of `capacity` zero bytes. -/
def new (capacity : Nat) : RingBuffer :=
  { storage := ⟨Array.replicate capacity 0⟩, readAt := 0, length := 0 }

def capacity (b : RingBuffer) : Nat := b.storage.size

def len (b : RingBuffer) : Nat := b.length

def clear (b : RingBuffer) : RingBuffer := { b with readAt := 0, length := 0 }

/-- The queued bytes fit the storage and the read position is in it, or 0
when there is no storage. Every operation keeps this
(`Smollet.Storage.RingBuffer.wellFormed_enqueueMany` and the rest). -/
def wellFormed (b : RingBuffer) : Bool :=
  b.length ≤ b.capacity && (if b.capacity = 0 then b.readAt == 0 else b.readAt < b.capacity)

/-- Free space. -/
def window (b : RingBuffer) : Nat := b.capacity - b.len

def isEmpty (b : RingBuffer) : Bool := b.len == 0

def isFull (b : RingBuffer) : Bool := b.window == 0

/-- The storage index `idx` bytes past `readAt`, as smoltcp's `get_idx`. -/
def getIdx (b : RingBuffer) (idx : Nat) : Nat :=
  if b.capacity > 0 then (b.readAt + idx) % b.capacity else 0

/-- Free space up to the end of storage. -/
def contiguousWindow (b : RingBuffer) : Nat :=
  min b.window (b.capacity - b.getIdx b.length)

/-! ## Enqueuing and dequeuing -/

/-- Enqueue as much of `data` as fits contiguously, returning how much.
smoltcp's `enqueue_many_with` with a closure that copies. An empty buffer
first moves `readAt` to 0. -/
def enqueueMany (b : RingBuffer) (data : ByteArray) : RingBuffer × Nat :=
  let b := if b.length = 0 then { b with readAt := 0 } else b
  let writeAt := b.getIdx b.length
  let n := min b.contiguousWindow data.size
  ({ b with storage := data.copySlice 0 b.storage writeAt n, length := b.length + n }, n)

/-- Enqueue as much of `data` as fits, in up to two contiguous pieces,
returning how much. smoltcp's `enqueue_slice`. -/
def enqueueSlice (b : RingBuffer) (data : ByteArray) : RingBuffer × Nat :=
  let (b, n₁) := b.enqueueMany data
  let (b, n₂) := b.enqueueMany (data.extract n₁ data.size)
  (b, n₁ + n₂)

/-- The queued bytes up to the end of storage: what `dequeue_many_with`
offers its closure. -/
def offered (b : RingBuffer) : ByteArray :=
  b.storage.extract b.readAt (b.readAt + min b.length (b.capacity - b.readAt))

/-- Dequeue up to `n` bytes from the contiguous run `offered` returns,
returning them. smoltcp's `dequeue_many_with` with a closure that takes
`n` bytes. -/
def dequeueMany (b : RingBuffer) (n : Nat) : RingBuffer × ByteArray :=
  let avail := b.offered
  let n := min n avail.size
  let readAt := if b.capacity > 0 then (b.readAt + n) % b.capacity else 0
  ({ b with readAt, length := b.length - n }, avail.extract 0 n)

/-- Dequeue up to `n` bytes, in up to two contiguous pieces.
smoltcp's `dequeue_slice`. -/
def dequeueSlice (b : RingBuffer) (n : Nat) : RingBuffer × ByteArray :=
  let (b, d₁) := b.dequeueMany n
  let (b, d₂) := b.dequeueMany (n - d₁.size)
  (b, d₁ ++ d₂)

/-! ## Random access -/

/-- Up to `size` queued bytes starting `offset` bytes in, stopping at the end
of storage. smoltcp's `get_allocated`. -/
def getAllocated (b : RingBuffer) (offset size : Nat) : ByteArray :=
  if offset > b.length then ByteArray.empty
  else
    let startAt := b.getIdx offset
    let size := min (min size (b.length - offset)) (b.capacity - startAt)
    b.storage.extract startAt (startAt + size)

/-- Up to `size` queued bytes starting `offset` bytes in, in up to two
contiguous pieces. smoltcp's `read_allocated`. -/
def readAllocated (b : RingBuffer) (offset size : Nat) : ByteArray :=
  let d₁ := b.getAllocated offset size
  d₁ ++ b.getAllocated (offset + d₁.size) (size - d₁.size)

/-- Drop `count` queued bytes from the front. smoltcp's `dequeue_allocated`,
which asserts `count ≤ len`; this clamps. -/
def dequeueAllocated (b : RingBuffer) (count : Nat) : RingBuffer :=
  let count := min count b.length
  { b with length := b.length - count, readAt := b.getIdx count }

/-- Where free space `offset` bytes past the queued data starts in storage,
and how many of the next `size` bytes of it are contiguous.
smoltcp's `get_unallocated`, as a range. -/
def unallocatedRange (b : RingBuffer) (offset size : Nat) : Nat × Nat :=
  let startAt := b.getIdx (b.length + offset)
  if offset > b.window then (startAt, 0)
  else (startAt, min (min size (b.window - offset)) (b.capacity - startAt))

/-- The bytes in storage at `unallocatedRange`, for tests. -/
def getUnallocated (b : RingBuffer) (offset size : Nat) : ByteArray :=
  let (start, n) := b.unallocatedRange offset size
  b.storage.extract start (start + n)

/-- Write as much of `data` as fits into the free space `offset` bytes past
the queued data, without queuing it, in up to two contiguous pieces, and
return how much. smoltcp's `write_unallocated`. -/
def writeUnallocated (b : RingBuffer) (offset : Nat) (data : ByteArray) : RingBuffer × Nat :=
  let (s₁, n₁) := b.unallocatedRange offset data.size
  let b := { b with storage := data.copySlice 0 b.storage s₁ n₁ }
  let (s₂, n₂) := b.unallocatedRange (offset + n₁) (data.size - n₁)
  ({ b with storage := data.copySlice n₁ b.storage s₂ n₂ }, n₁ + n₂)

/-- Queue `count` bytes already written by `writeUnallocated`.
smoltcp's `enqueue_unallocated`, which asserts `count ≤ window`; this clamps. -/
def enqueueUnallocated (b : RingBuffer) (count : Nat) : RingBuffer :=
  { b with length := b.length + min count b.window }

/-! ## Replay -/

/-- Every queued byte, in order. -/
def contents (b : RingBuffer) : ByteArray := b.readAllocated 0 b.length

/-- A buffer of `capacity` bytes holding `data` from storage index `readAt`,
wrapping, with zeros elsewhere: how test vectors describe a buffer.
`readAt` is reduced into range and `data` truncated to fit. -/
def ofParts (capacity readAt : Nat) (data : ByteArray) : RingBuffer :=
  let b := { new capacity with readAt := if capacity > 0 then readAt % capacity else 0 }
  let (b, n) := b.writeUnallocated 0 data
  b.enqueueUnallocated n

end RingBuffer

end Smollet.Storage
