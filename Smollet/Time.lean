/-!
# Time

smoltcp 0.14.0's `time::Instant` and `time::Duration`, in microseconds.

smoltcp's `Instant` is a signed 64-bit count; here it is unsigned (ADR 0001),
because the engine's clock starts at 0 and never goes below it. Additions
wrap at 2⁶⁴ where smoltcp's would overflow; callers keep within range.
-/

namespace Smollet

/-- A point in time, in microseconds. -/
structure Instant where
  micros : UInt64
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- A length of time, in microseconds. -/
structure Duration where
  micros : UInt64
  deriving DecidableEq, Repr, Inhabited, Hashable

namespace Instant

def ofMillis (ms : Nat) : Instant := ⟨UInt64.ofNat (ms * 1000)⟩

def totalMillis (t : Instant) : UInt64 := t.micros / 1000

instance : LT Instant := ⟨fun a b => a.micros < b.micros⟩
instance : LE Instant := ⟨fun a b => a.micros ≤ b.micros⟩
instance (a b : Instant) : Decidable (a < b) := inferInstanceAs (Decidable (a.micros < b.micros))
instance (a b : Instant) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.micros ≤ b.micros))

instance : HAdd Instant Duration Instant := ⟨fun t d => ⟨t.micros + d.micros⟩⟩

/-- The time between two instants, whichever is later: smoltcp's
`Instant - Instant` is the absolute difference. -/
def absDiff (a b : Instant) : Duration :=
  if b ≤ a then ⟨a.micros - b.micros⟩ else ⟨b.micros - a.micros⟩

end Instant

namespace Duration

def zero : Duration := ⟨0⟩

def ofMillis (ms : Nat) : Duration := ⟨UInt64.ofNat (ms * 1000)⟩

def totalMillis (d : Duration) : UInt64 := d.micros / 1000

instance : LT Duration := ⟨fun a b => a.micros < b.micros⟩
instance : LE Duration := ⟨fun a b => a.micros ≤ b.micros⟩
instance (a b : Duration) : Decidable (a < b) := inferInstanceAs (Decidable (a.micros < b.micros))
instance (a b : Duration) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.micros ≤ b.micros))

instance : HMul Duration Nat Duration := ⟨fun d n => ⟨d.micros * UInt64.ofNat n⟩⟩

def min (a b : Duration) : Duration := if a ≤ b then a else b

end Duration

end Smollet
