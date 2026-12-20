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
-/

set_option experimental.vcgen true

namespace Smollet.TCP.Socket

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
  all_goals simp_all [timedOut, Timer.shouldRetransmit, Timer.setForIdle, Option.isSome_iff_ne_none]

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

end Smollet.TCP.Socket
