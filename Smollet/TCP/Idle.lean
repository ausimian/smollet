import Smollet.TCP.Frame

/-!
# A socket with nothing to send

`prepare` at an instant either builds a segment or leaves the socket with
nothing to send at that instant: asked again at the same instant, it builds
none and leaves the socket as it was (`prepare_idle`). The interface's
egress relies on this to revisit, after its first pass, only the sockets
that sent a segment (#62).

When `prepare` builds no segment, the socket it returns either has no peer,
and so never sends, or is the socket with its timers run, still open
(`prepare_none`). Running the timers again at the same instant then
changes nothing (`runTimers_runTimers`), so `prepare` decides as before.

Before the instant `pollAt` gives, `prepare` builds no segment and leaves
the socket as it was (`prepare_before_pollAt`), provided its local address
is still the interface's: `prepare` forgets a connection whose address has
gone, and `pollAt` does not look. The interface's egress relies on this to
ask only the sockets that are due (#62), and the shell to sleep until the
earliest of them.
-/

set_option experimental.vcgen true

namespace Smollet

theorem Instant.lt_iff {a b : Instant} : a < b ↔ a.micros.toNat < b.micros.toNat :=
  UInt64.lt_iff_toNat_lt

theorem Instant.le_iff {a b : Instant} : a ≤ b ↔ a.micros.toNat ≤ b.micros.toNat :=
  UInt64.le_iff_toNat_le

namespace TCP

/-- The earlier of two instants is after `now` when both are. -/
theorem PollAt.after_min {a b : PollAt} {now : Instant} :
    (a.min b).after now = (a.after now && b.after now) := by
  cases a <;> cases b <;> simp [PollAt.min, PollAt.le, PollAt.after]
  rename_i x y
  by_cases h : x.micros ≤ y.micros <;> simp only [h, ite_true, ite_false] <;>
    rw [UInt64.le_iff_toNat_le] at h <;> by_cases h1 : now < x <;> by_cases h2 : now < y <;>
    simp_all [Instant.lt_iff] <;> omega

/-! The timer's tests answer false before its `pollAt`. -/

namespace Timer
variable {t : Timer} {now : Instant}

theorem shouldRetransmit_of_after (h : t.pollAt.after now = true) : t.shouldRetransmit now = false := by
  cases t <;> simp_all [pollAt, PollAt.after, shouldRetransmit, Instant.lt_iff, Instant.le_iff]
theorem shouldKeepAlive_of_after (h : t.pollAt.after now = true) : t.shouldKeepAlive now = false := by
  cases t <;> simp_all [pollAt, PollAt.after, shouldKeepAlive, Instant.lt_iff, Instant.le_iff] <;>
    split <;> simp_all
theorem shouldZeroWindowProbe_of_after (h : t.pollAt.after now = true) :
    t.shouldZeroWindowProbe now = false := by
  cases t <;> simp_all [pollAt, PollAt.after, shouldZeroWindowProbe, Instant.lt_iff, Instant.le_iff]
theorem shouldClose_of_after (h : t.pollAt.after now = true) : t.shouldClose now = false := by
  cases t <;> simp_all [pollAt, PollAt.after, shouldClose, Instant.lt_iff, Instant.le_iff]
end Timer

namespace Socket

open Std.WP

/-- A socket without a peer sends nothing and is left alone. -/
theorem prepare_of_tuple_none {s : Socket} {cx : Context} (h : s.tuple = none) :
    s.prepare cx = (s, none) := by
  simp [prepare, h, Id.run, pure]

/-- `runTimers` leaves alone a socket with a timeout clock running, not
timed out and with no retransmission due. -/
theorem runTimers_of_quiet {s : Socket} {now : Instant} (hts : s.remoteLastTs.isSome)
    (hto : s.timedOut now = false) (hrt : s.timer.shouldRetransmit now = false) :
    s.runTimers now = s := by
  unfold runTimers
  cases h : s.remoteLastTs with
  | none => simp [h] at hts
  | some _ => simp [Id.run, pure, h, hto, hrt]

/-- What `runTimers` leaves open is quiet. -/
theorem runTimers_quiet {s : Socket} {now : Instant} (h : (s.runTimers now).state ≠ .closed) :
    (s.runTimers now).remoteLastTs.isSome ∧ (s.runTimers now).timedOut now = false ∧
      (s.runTimers now).timer.shouldRetransmit now = false := by
  revert h
  unfold runTimers
  simp only [Id.run, pure]
  repeat' split
  all_goals simp_all [timedOut, Timer.shouldRetransmit, Timer.setForIdle, Timer.setForZeroWindowProbe,
    Option.isSome_iff_ne_none]

/-- Running the timers twice at one instant is running them once, unless the
first run closed the socket: then a retransmission may still be due. -/
theorem runTimers_runTimers {s : Socket} {now : Instant} (h : (s.runTimers now).state ≠ .closed) :
    (s.runTimers now).runTimers now = s.runTimers now :=
  let ⟨a, b, c⟩ := runTimers_quiet h
  runTimers_of_quiet a b c

/-- With a peer and its address still the interface's, `prepare` decides
the same on the socket after its timers as before them, unless the timers
closed it. -/
theorem prepare_runTimers {s : Socket} {cx : Context} {t : Tuple} (ht : s.tuple = some t)
    (ha : cx.hasIpAddr t.localEp.addr = true) (h : (s.runTimers cx.now).state ≠ .closed) :
    (s.runTimers cx.now).prepare cx = s.prepare cx := by
  unfold prepare
  simp only [runTimers_tuple, ht, ha, runTimers_runTimers h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- When `prepare` builds no segment, the socket it leaves has no peer, or
is the socket after its timers, still open, with a peer whose address is
still the interface's. -/
theorem prepare_none {s : Socket} {cx : Context} :
    (s.prepare cx).2 = none →
      (s.prepare cx).1.tuple = none ∨
        (∃ t, s.tuple = some t ∧ cx.hasIpAddr t.localEp.addr = true) ∧
          (s.prepare cx).1 = s.runTimers cx.now ∧ (s.runTimers cx.now).state ≠ .closed := by
  generalize hr : s.prepare cx = r
  apply Id.of_run_eq_wp hr
  vcgen [prepare]
  all_goals first
    | (left; simp only [Socket.reset]; done)
    | (rename_i h; simp only [reduceCtorEq] at h)
    | (left; rename_i o hno ht; cases o with
        | none => exact ht
        | some t => exact (hno t rfl).elim)
    | (right; rename_i t ht ha hsend _
       refine ⟨⟨t, ht, by simpa using ha⟩, fun hc => ?_⟩
       simp +zetaDelta only [hc, beq_self_eq_true, Bool.or_true, Bool.true_or, Bool.not_true,
         Bool.false_eq_true] at hsend
       done)
    | (right; rename_i t ht ha _ hl
       refine ⟨⟨t, ht, by simpa using ha⟩, fun hc => ?_⟩
       simp +zetaDelta only [hc, reduceCtorEq] at hl
       done)

/-- A socket `prepare` sends nothing from sends nothing when asked again at
the same instant, and is left as it was. -/
theorem prepare_idle {s : Socket} {cx : Context} (h : (s.prepare cx).2 = none) :
    (s.prepare cx).1.prepare cx = ((s.prepare cx).1, none) := by
  rcases prepare_none h with ht | ⟨⟨t, ht, ha⟩, he, hc⟩
  · exact prepare_of_tuple_none ht
  · rw [he, prepare_runTimers ht ha hc]
    exact Prod.ext he h

/-- `pollAt` reads nothing of the context but the MTU: not the time, the
addresses or the initial sequence number. -/
theorem pollAt_of_ipMtu {s : Socket} {cx cx' : Context} (h : cx.ipMtu = cx'.ipMtu) :
    s.pollAt cx = s.pollAt cx' := by
  have : s.seqToTransmit cx = s.seqToTransmit cx' := by simp [seqToTransmit, effectiveMss, h]
  simp [pollAt, this]

/-- Before the instant `pollAt` gives, `prepare` builds no segment and
leaves the socket as it was, if the socket's local address is still the
interface's. -/
theorem prepare_before_pollAt {s : Socket} {cx : Context}
    (ha : ∀ t, s.tuple = some t → cx.hasIpAddr t.localEp.addr = true)
    (h : (s.pollAt cx).after cx.now = true) : s.prepare cx = (s, none) := by
  cases ht : s.tuple with
  | none => exact prepare_of_tuple_none ht
  | some t =>
    have hip := ha t ht
    unfold pollAt at h
    simp only [ht, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · simp [PollAt.after] at h
    split at h
    · simp [PollAt.after] at h
    split at h
    · simp [PollAt.after] at h
    split at h
    · simp [PollAt.after] at h
    rename_i hts hcl hseq hwin
    simp only [PollAt.after_min, Bool.and_eq_true] at h
    obtain ⟨⟨htimer, hto⟩, hack⟩ := h
    have hdel : (s.ackToTransmit && s.delayedAckExpired cx.now) = false := by
      cases hk : s.ackToTransmit
      · rfl
      · simp only [hk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hack
        simp only [Bool.true_and, delayedAckExpired]
        split at hack <;> simp_all [PollAt.after, Instant.lt_iff, Instant.le_iff]
    have htimedOut : s.timedOut cx.now = false := by
      unfold timedOut
      split at hto <;> simp_all [PollAt.after, Instant.lt_iff, Instant.le_iff]
    have hrun : s.runTimers cx.now = s :=
      runTimers_of_quiet (by simpa [Option.isNone_iff_eq_none, Option.isSome_iff_ne_none] using hts)
        htimedOut (Timer.shouldRetransmit_of_after htimer)
    have hclosed : (s.state == .closed) = false := by simpa using hcl
    have hseq' : s.seqToTransmit cx = false := by simpa using hseq
    have hwin' : s.windowToUpdate = false := by simpa using hwin
    unfold prepare
    simp only [ht, hip, hrun, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Id.run, pure,
      hseq', hwin', hdel, hclosed,
      Timer.shouldKeepAlive_of_after htimer, Timer.shouldZeroWindowProbe_of_after htimer,
      Timer.shouldClose_of_after htimer, Bool.or_false, Bool.not_false]

end Socket

end TCP

end Smollet
