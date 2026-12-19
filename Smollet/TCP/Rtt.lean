import Smollet.Seq
import Smollet.Time

/-!
# Round-trip time estimation

smoltcp 0.14.0's `RttEstimator` (RFC 6298), from `socket/tcp.rs`. Times are
milliseconds held in 32 bits, as smoltcp keeps them, and the arithmetic
wraps as Rust's release builds do; the tests never come near overflowing.
-/

namespace Smollet.TCP

/-- RFC 6298 (2.1): RTO before any measurement. -/
def rtteInitialRto : UInt32 := 1000
/-- The least margin added to the smoothed RTT, when its variance is small. -/
def rtteMinMargin : UInt32 := 5
/-- RFC 6298's K. -/
def rtteK : UInt32 := 4
/-- RFC 6298 (2.4): RTO is at least 1 s. -/
def rtteMinRto : UInt32 := 1000
/-- RFC 6298 (2.5): RTO is at most 60 s. -/
def rtteMaxRto : UInt32 := 60000

/-- smoltcp's `RttEstimator`. -/
structure RttEstimator where
  /-- Whether a measurement has been made since the estimator was last reset. -/
  haveMeasurement : Bool := false
  /-- Smoothed RTT, ms. Meaningless until the first measurement. -/
  srtt : UInt32 := 0
  /-- RTT variance, ms. Meaningless until the first measurement. -/
  rttvar : UInt32 := 0
  /-- Retransmission timeout, ms. -/
  rto : UInt32 := rtteInitialRto
  /-- The segment being timed: when it was sent, and its sequence number. -/
  timestamp : Option (Instant × SeqNum) := none
  /-- The highest sequence number sent. -/
  maxSeqSent : Option SeqNum := none
  /-- Timeouts since the last measurement. -/
  rtoCount : UInt8 := 0
  deriving DecidableEq, Repr, Inhabited

namespace RttEstimator

def retransmissionTimeout (r : RttEstimator) : Duration := ⟨r.rto.toUInt64 * 1000⟩

/-- Rust's `u32::div_ceil`, which does not overflow. -/
def divCeil (a b : UInt32) : UInt32 := a / b + (if a % b = 0 then 0 else 1)

/-- `(a as i32 - b as i32).unsigned_abs()`, wrapping. -/
def absDiff (a b : UInt32) : UInt32 :=
  let d := a - b
  if d.toNat ≥ 2 ^ 31 then 0 - d else d

/-- Take an RTT measurement of `rtt` ms (RFC 6298 (2.2), (2.3)). -/
def sample (r : RttEstimator) (rtt : UInt32) : RttEstimator :=
  let r :=
    if r.haveMeasurement then
      { r with
        rttvar := divCeil (r.rttvar * 3 + absDiff r.srtt rtt) 4
        srtt := divCeil (r.srtt * 7 + rtt) 8 }
    else { r with haveMeasurement := true, srtt := rtt, rttvar := rtt / 2 }
  let margin := max rtteMinMargin (r.rttvar * rtteK)
  let rto := r.srtt + margin
  { r with rto := if rto < rtteMinRto then rtteMinRto else if rto > rtteMaxRto then rtteMaxRto else rto
           rtoCount := 0 }

/-- A segment starting at `seq` was sent at `now`. Times it if it is new data
and no other segment is being timed. -/
def onSend (r : RttEstimator) (now : Instant) (seq : SeqNum) : RttEstimator :=
  if r.maxSeqSent.elim true fun m => seq.sgt m then
    { r with
      maxSeqSent := some seq
      timestamp := r.timestamp <|> some (now, seq) }
  else r

/-- An ACK up to `seq` arrived at `now`. Takes a measurement if it covers the
segment being timed. -/
def onAck (r : RttEstimator) (now : Instant) (seq : SeqNum) : RttEstimator :=
  match r.timestamp with
  | some (sentAt, sentSeq) =>
    if seq.sge sentSeq then
      { r.sample (now.absDiff sentAt).totalMillis.toUInt32 with timestamp := none }
    else r
  | none => r

/-- The retransmission timer fired: back off (RFC 6298 (5.5)), and after three
timeouts in a row forget the measurements. -/
def onRto (r : RttEstimator) : RttEstimator :=
  let r := { r with rto := min (r.rto * 2) rtteMaxRto, rtoCount := r.rtoCount + 1 }
  if r.rtoCount ≥ 3 then { r with rtoCount := 0, haveMeasurement := false } else r

/-- Something was retransmitted: stop timing, as the ACK would be ambiguous. -/
def onRetransmit (r : RttEstimator) : RttEstimator := { r with timestamp := none }

end RttEstimator

end Smollet.TCP
