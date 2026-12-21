import Smollet.TCP.Rtt

/-!
# The socket timer

smoltcp 0.14.0's `Timer` and `PollAt`, from `socket/tcp.rs` and `socket/mod.rs`.
A socket has one timer, in one of five modes.
-/

namespace Smollet.TCP

/-- The maximum segment lifetime. RFC 9293 §3.4.2: "For this specification
the MSL is taken to be 2 minutes." -/
def msl : Duration := .ofMillis 120000

/-- How long a socket waits in TIME-WAIT: 2×MSL, as RFC 9293 §3.6.1 asks
(MUST-13). smoltcp's `CLOSE_DELAY` is 10 s (#89). -/
def closeDelay : Duration := msl * 2

/-- When a socket next needs polling. smoltcp derives its order from the
variant order: `now` before any `time`, any `time` before `ingress`, and
times by their instants. -/
inductive PollAt where
  /-- Immediately. -/
  | now
  /-- At the given instant. -/
  | time (when : Instant)
  /-- Only when something arrives or the user acts. -/
  | ingress
  deriving DecidableEq, Repr, Inhabited

namespace PollAt

/-- smoltcp's derived `Ord`, as `≤`. -/
def le : PollAt → PollAt → Bool
  | .now, _ => true
  | _, .now => false
  | .time a, .time b => a.micros ≤ b.micros
  | .time _, .ingress => true
  | .ingress, .time _ => false
  | .ingress, .ingress => true

/-- The earlier of two. -/
def min (a b : PollAt) : PollAt := if a.le b then a else b

/-- Whether `p` comes after `now`, so that nothing is due at `now`. -/
def after (p : PollAt) (now : Instant) : Bool :=
  match p with
  | .now => false
  | .time t => now < t
  | .ingress => true

end PollAt

/-- smoltcp's `Timer`. -/
inductive Timer where
  /-- Nothing to retransmit. Sends a keep-alive at `keepAliveAt`, if set. -/
  | idle (keepAliveAt : Option Instant)
  | retransmit (expiresAt : Instant)
  /-- Three duplicate ACKs arrived: retransmit now. -/
  | fastRetransmit
  /-- The peer's window is zero: probe it at `expiresAt`, then back off. -/
  | zeroWindowProbe (expiresAt : Instant) (delay : Duration)
  /-- In TIME-WAIT: close at `expiresAt`. -/
  | close (expiresAt : Instant)
  deriving DecidableEq, Repr, Inhabited

namespace Timer

def new : Timer := .idle none

def shouldKeepAlive (t : Timer) (now : Instant) : Bool :=
  match t with
  | .idle (some when) => when ≤ now
  | _ => false

def shouldRetransmit (t : Timer) (now : Instant) : Bool :=
  match t with
  | .retransmit when => when ≤ now
  | .fastRetransmit => true
  | _ => false

def shouldClose (t : Timer) (now : Instant) : Bool :=
  match t with
  | .close when => when ≤ now
  | _ => false

def shouldZeroWindowProbe (t : Timer) (now : Instant) : Bool :=
  match t with
  | .zeroWindowProbe when _ => when ≤ now
  | _ => false

def pollAt : Timer → PollAt
  | .idle (some when) => .time when
  | .idle none => .ingress
  | .zeroWindowProbe when _ => .time when
  | .retransmit when => .time when
  | .fastRetransmit => .now
  | .close when => .time when

def setForIdle (now : Instant) (interval : Option Duration) : Timer :=
  .idle (interval.map (now + ·))

/-- Ask for a keep-alive as soon as possible, if idle with none scheduled.
smoltcp schedules it at instant 0, which is always past. -/
def setKeepAlive : Timer → Timer
  | .idle none => .idle (some ⟨0⟩)
  | t => t

/-- Reschedule a pending keep-alive `interval` from `now`, or cancel it. -/
def rewindKeepAlive (now : Instant) (interval : Option Duration) : Timer → Timer
  | .idle _ => .idle (interval.map (now + ·))
  | t => t

/-- Retransmit `delay` from `now`, unless closing. -/
def setForRetransmit (now : Instant) (delay : Duration) : Timer → Timer
  | .close when => .close when
  | _ => .retransmit (now + delay)

def setForFastRetransmit : Timer := .fastRetransmit

def setForClose (now : Instant) : Timer := .close (now + closeDelay)

def setForZeroWindowProbe (now : Instant) (delay : Duration) : Timer :=
  .zeroWindowProbe (now + delay) delay

/-- Probe again, doubling the delay up to the largest RTO. -/
def rewindZeroWindowProbe (now : Instant) : Timer → Timer
  | .zeroWindowProbe _ delay =>
    let delay := Duration.min (delay * 2) (.ofMillis rtteMaxRto.toNat)
    .zeroWindowProbe (now + delay) delay
  | t => t

def isIdle (t : Timer) : Bool := t matches .idle _
def isZeroWindowProbe (t : Timer) : Bool := t matches .zeroWindowProbe ..
def isRetransmit (t : Timer) : Bool := t matches .retransmit _ | .fastRetransmit

end Timer

end Smollet.TCP
