import Smollet.TCP.Refinement.Calls

/-!
# The timers refine the spec

`refines_prepare` is the simulation for `LStep.prepare`: `prepare` runs the
timers and builds a segment, which here is not sent. `dispatch` starts the same
way, so its proof starts from what is proved here.

`prepare` does one of four things, and `timerLabels` gives the label each shows:

- It leaves the socket alone, if there is no connection.
- It forgets the connection, if our address has gone (`timeout .user`).
- It forgets the connection, if TIME-WAIT is over (`timeout .timeWait`).
- It leaves the socket `runTimers` gives. That one is closed if the user timeout
  has expired (`timeout .user`). Otherwise at most a retransmission has been set
  up, which the spec knows nothing of, so there is no label.
-/

set_option experimental.vcgen true

namespace Smollet.TCP.Socket

open Smollet.Storage Std.WP
open Smollet.Spec (kept Steps Tcb)

variable {s : Socket} {t : Tcb} {cx : Context} {now : Instant}

/-! ## What `runTimers` changes -/

/-- `runTimers` changes these fields alone. A close timer is left running, and
sending resumes where it was or from SND.UNA. -/
theorem runTimers_eq (s : Socket) (now : Instant) :
    ∃ st tm ls ts cg rt pf, s.runTimers now = { s with
        state := st, timer := tm, remoteLastSeq := ls, remoteLastTs := ts, congestion := cg,
        rtte := rt, pendingFastRetransmit := pf } ∧
      (st = s.state ∨ st = .closed) ∧ (ls = s.remoteLastSeq ∨ ls = s.localSeqNo) ∧
      (∀ e, s.timer = .close e → tm = .close e) ∧ ∀ e, tm = .close e → s.timer = .close e := by
  unfold runTimers
  simp only [Id.run, pure]
  repeat' split
  all_goals refine ⟨_, _, _, _, _, _, _, rfl, ?_, ?_, ?_, ?_⟩
  all_goals simp_all [Timer.shouldRetransmit, Timer.setForIdle, Timer.setForZeroWindowProbe]
  all_goals (intro e he; simp_all)

/-- SND.UNA is at or before SND.NXT, by `sentFitsQueue`. -/
theorem RelatedParts.una_sle_sndMax (h : RelatedParts s t) (hcap : s.txBuffer.capacity ≤ 2 ^ 30)
    (hc : s.state ≠ .closed) (hl : s.state ≠ .listen) :
    SeqNum.sle s.localSeqNo s.sndMax = true := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, -⟩ := invariants_iff.mp h.invariants
  have h11 := (sentFitsQueue_iff s).mp h11
  simp only [hc, hl, false_or] at h11
  have hlen := Nat.le_trans (RingBuffer.len_le_capacity h.txWellFormed) hcap
  have hu : unackedControl s.state ≤ 2 := by cases s.state <;> decide
  exact (SeqNum.sle_iff_dist _ _).mpr (by omega)

/-- Setting up a retransmission leaves the socket related to the same TCB. -/
theorem RelatedParts.runTimers (hcap : s.txBuffer.capacity ≤ 2 ^ 30) (h : RelatedParts s t)
    (hs : (s.runTimers now).state = s.state)
    (hi : (s.runTimers now).invariants.all (·.2) = true) :
    RelatedParts (s.runTimers now) t := by
  obtain ⟨st, tm, ls, ts, cg, rt, pf, he, -, hls, htm, -⟩ := s.runTimers_eq now
  rw [he] at hs hi ⊢
  obtain rfl : st = s.state := hs
  refine { h with sending := fun hc hl => ?_, timeWait := fun hw => ?_, invariants := hi }
  · obtain ⟨h1, h2⟩ := h.sending hc hl
    rcases hls with rfl | rfl
    · exact ⟨h1, h2⟩
    · exact ⟨SeqNum.sle_refl _, h.una_sle_sndMax hcap hc hl⟩
  · have := h.timeWait hw
    cases ht : s.timer <;> simp_all

/-- The user timeout closes the connection, and owes the peer an RST
(`resetOnAbandon`, ADR 0023). -/
theorem simulates_runTimers_closed (h : RelatedParts s t) (hc : s.state ≠ .closed)
    (ht : s.tuple.isSome = true) (hs : (s.runTimers now).state = .closed)
    (hi : (s.runTimers now).invariants.all (·.2) = true) :
    Simulates t [label now (.timeout .user)] (s.runTimers now) := by
  have hl : s.state ≠ .listen := by
    intro hl
    have := h.tupleMatches
    simp_all [tupleMatchesState]
  obtain ⟨tp, htp⟩ := Option.isSome_iff_exists.mp ht
  obtain ⟨st, tm, ls, ts, cg, rt, pf, he, -, -, -, -⟩ := s.runTimers_eq now
  rw [he] at hs hi ⊢
  obtain rfl : st = .closed := hs
  refine .of_step (relatedParts_closed rfl rfl rfl ?_ ?_ hi)
    (Spec.step_userTimeout_reset (rs := kept) (by decide) (by decide))
  · simp only [Tcb.deletedKeepingUnread, RelatedParts.oweReset_received, h.received]
  · simp [abortReset, htp, Tcb.deletedKeepingUnread, h.oweReset_owed htp hc hl,
      (h.sndNxt hc hl).1, rcvNxt]

/-- When the close timer expires, the spec's TIME-WAIT is over too. -/
theorem simulates_timeWait_over (h : RelatedParts s t) (hc : s.state ≠ .closed) {u : Socket}
    (hu : u.rxBuffer.contents.bytes = [] ∧ u.state = .closed ∧ u.tuple = none)
    (ht : s.timer.shouldClose now = true) (hi : u.invariants.all (·.2) = true) :
    Simulates t [label now (.timeout .timeWait)] u := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h17, -⟩ := invariants_iff.mp h.invariants
  cases htm : s.timer with
  | close e =>
    have hw : s.state = .timeWait := by simpa [closeTimerMatchesState, htm, hc] using h17
    have hle := h.timeWait hw
    simp only [htm, Timer.shouldClose, decide_eq_true_eq] at hle ht
    refine .of_step (relatedParts_closed hu.2.1 rfl rfl hu.1.symm ?_ hi)
      (Spec.step_timeWait (by rw [h.state, hw]; rfl) (UInt64.le_trans hle ht))
    simp [abortReset, hu.2.2]
  | _ => simp [htm, Timer.shouldClose] at ht

/-! ## `prepare` -/

/-- While there is a connection and our address, `prepare` leaves the socket
`runTimers` gives, or forgets it as TIME-WAIT is over. -/
theorem prepare_fst_connected {tp : Tuple} (ht : s.tuple = some tp)
    (ha : cx.hasIpAddr tp.localEp.addr = true) :
    (s.prepare cx).1 = s.runTimers cx.now ∨
      (s.runTimers cx.now).state ≠ .closed ∧
        (s.runTimers cx.now).timer.shouldClose cx.now = true ∧
        s.prepare cx = ((s.runTimers cx.now).reset, none) := by
  generalize hr : s.prepare cx = r
  apply Id.of_run_eq_wp hr
  vcgen [prepare]
  all_goals first
    | (simp +zetaDelta only; done)
    | (rename_i hsend hcl
       refine .inr ⟨fun hc => ?_, hcl⟩
       simp +zetaDelta only [hc, beq_self_eq_true, Bool.or_true, Bool.true_or,
         Bool.not_true, Bool.false_eq_true] at hsend
       done)
    | (simp_all; done)

/-- The four things `prepare` does to a socket, and when it does each. -/
theorem prepare_fst_when (s : Socket) (cx : Context) :
    (s.tuple = none ∧ (s.prepare cx).1 = s) ∨
      ∃ tp, s.tuple = some tp ∧
        ((cx.hasIpAddr tp.localEp.addr = false ∧ (s.prepare cx).1 = s.reset) ∨
          (cx.hasIpAddr tp.localEp.addr = true ∧ (s.prepare cx).1 = s.runTimers cx.now) ∨
          (cx.hasIpAddr tp.localEp.addr = true ∧ (s.runTimers cx.now).state ≠ .closed ∧
            (s.runTimers cx.now).timer.shouldClose cx.now = true ∧
            s.prepare cx = ((s.runTimers cx.now).reset, none))) := by
  cases ht : s.tuple with
  | none => exact .inl ⟨rfl, by unfold prepare; simp only [ht]; rfl⟩
  | some tp =>
    refine .inr ⟨tp, rfl, ?_⟩
    cases ha : cx.hasIpAddr tp.localEp.addr with
    | false =>
      exact .inl ⟨rfl, by
        unfold prepare; simp only [ht, ha, Bool.not_false, ↓reduceIte]; rfl⟩
    | true =>
      rcases prepare_fst_connected ht ha with h | h
      · exact .inr (.inl ⟨rfl, h⟩)
      · exact .inr (.inr ⟨rfl, h⟩)

/-- `prepare` refines the spec, whatever becomes of the segment it builds. -/
theorem refines_prepare (hcap : s.txBuffer.capacity ≤ 2 ^ 30) (h : s.Refines t) :
    Simulates t (s.timerLabels cx) (s.prepare cx).1 := by
  have hr := refines_iff.mp h
  have hi := (LStep.prepare (cx := cx)).invariants hcap hr.invariants
  rcases s.prepare_fst_when cx with ⟨ht, he⟩ | ⟨tp, ht, ⟨ha, he⟩ | ⟨ha, he⟩ | ⟨ha, hc, hcl, he⟩⟩
  · rw [he]
    simp only [timerLabels, ht]
    exact ⟨t, h, .nil⟩
  · rw [he]
    simp only [timerLabels, ht, ha, Bool.not_false, ↓reduceIte]
    exact refines_reset hcap h
  · rw [he] at hi ⊢
    have htr : (s.runTimers cx.now).tuple = some tp := by rw [runTimers_tuple, ht]
    simp only [timerLabels, ht, ha, he, htr, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Option.isNone_some, Bool.and_false, Bool.false_and]
    split
    · rename_i hs
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hs
      exact simulates_runTimers_closed hr hs.1 (by simp [ht]) hs.2 hi
    · rename_i hs
      have hst : (s.runTimers cx.now).state = s.state := by
        obtain ⟨st, tm, ls, ts, cg, rt, pf, heq, hst, -⟩ := s.runTimers_eq cx.now
        rcases hst with rfl | rfl
        · rw [heq]
        · simp_all
      exact ⟨t, refines_iff.mpr (hr.runTimers hcap hst hi), .nil⟩
  · obtain ⟨st, tm, ls, ts, cg, rt, pf, heq, hst, -, -, htm⟩ := s.runTimers_eq cx.now
    have hs : s.state ≠ .closed := by
      rcases hst with rfl | rfl
      · simpa [heq] using hc
      · simp [heq] at hc
    have hclose : s.timer.shouldClose cx.now = true := by
      rw [heq] at hcl
      cases tm <;> simp only [Timer.shouldClose, Bool.false_eq_true] at hcl
      rw [htm _ rfl]; exact hcl
    simp only [timerLabels, ht, ha, he, hcl, Socket.reset, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, beq_iff_eq, hc, Bool.and_eq_true, and_false, Option.isNone_none, and_self]
    rw [he] at hi
    exact simulates_timeWait_over hr hs ⟨RingBuffer.contents_clear _, rfl, rfl⟩ hclose hi

end Smollet.TCP.Socket
