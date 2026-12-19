/-!
# Congestion control

smoltcp 0.14.0's congestion controllers, from `socket/tcp/congestion*.rs`:
none, and Reno (RFC 5681 slow start, congestion avoidance and fast
recovery). smoltcp's `Controller` trait and `AnyController` enum become one
sum type, `Congestion`, whose operations do nothing for `none`. CUBIC is not
part of smoltcp's build here (ADR 0006).

Sizes are `Nat`. smoltcp's are `usize`, and `usizeMax` stands for
`usize::MAX`, Reno's initial `ssthresh` and the window of no control.
`saturating_add` saturates at `usizeMax`; nothing else here can exceed it.
smoltcp passes every hook the time, and `on_ack` the bytes in flight and the
RTT estimator too. Reno uses none of these, so they are left out here; the
bytes in flight stay where Reno uses them (`onLoss`, `onRto`). The trait's
`pre_transmit` and `post_transmit` hooks are left out too: neither no control
nor Reno overrides their default, which does nothing.
-/

namespace Smollet.TCP

/-- `usize::MAX` on a 64-bit target. -/
def usizeMax : Nat := 2 ^ 64 - 1

/-- Rust's `usize::saturating_add`. -/
def satAdd (a b : Nat) : Nat := min (a + b) usizeMax

/-- Reno's initial MSS, until the socket sets it. -/
def renoDefaultMss : Nat := 1024

/-- smoltcp's `Reno`. -/
structure Reno where
  cwnd : Nat := renoDefaultMss * 2
  mss : Nat := renoDefaultMss
  ssthresh : Nat := usizeMax
  rwnd : Nat := 64 * renoDefaultMss
  inFastRecovery : Bool := false
  /-- Set on RTO, cleared when new data is ACKed. While set, further RTOs
  retransmit the same segment and do not reduce `ssthresh` again (RFC 5681
  §3.1). -/
  inRtoRecovery : Bool := false
  deriving DecidableEq, Repr, Inhabited

namespace Reno

/-- `len` bytes of new data were ACKed. ACKs of nothing (window updates, data
from the peer) change nothing. The first ACK of new data in fast recovery
leaves it, deflating the window; otherwise the window grows by up to one MSS
in slow start and about one MSS per RTT in congestion avoidance.

`mss * mss / cwnd` divides by zero in smoltcp if `cwnd` is 0; here it is 0,
then raised to 1. -/
def onAck (r : Reno) (len : Nat) : Reno :=
  if len = 0 then r
  else
    let r := { r with inRtoRecovery := false }
    if r.inFastRecovery then { r with inFastRecovery := false, cwnd := r.ssthresh }
    else
      let inc := if r.cwnd < r.ssthresh then min len r.mss else max (r.mss * r.mss / r.cwnd) 1
      { r with cwnd := max (min (satAdd r.cwnd inc) r.rwnd) r.mss }

/-- A duplicate ACK of `len` bytes: inflate the window in fast recovery. -/
def onDupAck (r : Reno) (len : Nat) : Reno :=
  if r.inFastRecovery then { r with cwnd := max (min (satAdd r.cwnd len) r.rwnd) r.mss }
  else r

/-- Three duplicate ACKs: enter fast recovery, halving the window, once. -/
def onLoss (r : Reno) (inFlight : Nat) : Reno :=
  if r.inFastRecovery then r
  else
    let ssthresh := max (inFlight / 2) (2 * r.mss)
    { r with ssthresh, cwnd := satAdd (min ssthresh r.rwnd) (3 * r.mss), inFastRecovery := true }

/-- A retransmission timeout: back to one MSS and slow start. -/
def onRto (r : Reno) (inFlight : Nat) : Reno :=
  let r := if r.inRtoRecovery then r
    else { r with ssthresh := max (inFlight / 2) (2 * r.mss), inRtoRecovery := true }
  { r with cwnd := r.mss, inFastRecovery := false }

def setMss (r : Reno) (mss : Nat) : Reno := { r with mss }

/-- The peer's window: Reno's only ever grows. -/
def setRemoteWindow (r : Reno) (window : Nat) : Reno :=
  if r.rwnd < window then { r with rwnd := window } else r

end Reno

/-- smoltcp's `AnyController`. -/
inductive Congestion where
  /-- smoltcp's `NoControl`: an unlimited window. -/
  | none
  | reno (r : Reno)
  deriving DecidableEq, Repr, Inhabited

namespace Congestion

/-- How many bytes may be in flight. -/
def window : Congestion → Nat
  | .none => usizeMax
  | .reno r => r.cwnd

def onAck (c : Congestion) (len : Nat) : Congestion :=
  match c with
  | .none => .none
  | .reno r => .reno (r.onAck len)

def onDupAck (c : Congestion) (len : Nat) : Congestion :=
  match c with
  | .none => .none
  | .reno r => .reno (r.onDupAck len)

def onLoss (c : Congestion) (inFlight : Nat) : Congestion :=
  match c with
  | .none => .none
  | .reno r => .reno (r.onLoss inFlight)

def onRto (c : Congestion) (inFlight : Nat) : Congestion :=
  match c with
  | .none => .none
  | .reno r => .reno (r.onRto inFlight)

def setMss (c : Congestion) (mss : Nat) : Congestion :=
  match c with
  | .none => .none
  | .reno r => .reno (r.setMss mss)

def setRemoteWindow (c : Congestion) (window : Nat) : Congestion :=
  match c with
  | .none => .none
  | .reno r => .reno (r.setRemoteWindow window)

end Congestion

end Smollet.TCP
