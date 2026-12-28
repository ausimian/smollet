import Smollet.TCP.Invariants.Buffers
import Smollet.TCP.Invariants.ReceiveSequence

/-!
# Send sequence numbers stay consistent

Every step keeps SND.NXT no further from SND.UNA than the queued data, our
SYN and our FIN (`sendSequence`), for a transmit buffer of at most 2³⁰
bytes, which `Smollet.Stack` enforces.

Measured from SND.UNA, the invariant is one inequality (`SendBound`). An
acceptable ACK lies between SND.UNA and the end of what may have been sent
(`checkAck`), so taking it frees no more than was queued (`takeAck`), and
what stays in flight shrinks by what was freed. A segment `prepare` builds
ends no further out than the queued data and the SYN and FIN the state
allows, or where SND.NXT already is, so `afterSend` keeps the bound.
-/

set_option experimental.vcgen true

namespace Smollet.TCP.Socket

open Smollet.Storage Smollet.Wire Std.WP SeqNum
open Std.Net (IPAddr)

/-- What our SYN and FIN may add to the flight in a state. -/
def controlAllowance (st : State) : Nat :=
  (if mayHaveSynInFlight st then 1 else 0) + (if mayHaveFinSent st then 1 else 0)

/-- `sendSequence` measured from SND.UNA. -/
def SendBound (s : Socket) : Prop :=
  s.tuple = none ∨
    dist s.localSeqNo s.remoteLastSeq ≤ s.txBuffer.len + controlAllowance s.state

theorem controlAllowance_le (st : State) : controlAllowance st ≤ 2 := by
  unfold controlAllowance; split <;> split <;> omega

/-- With at most 2³⁰ bytes queued, `sendSequence` is `SendBound`. -/
theorem sendSequence_iff {s : Socket} (hL : s.txBuffer.len ≤ 2 ^ 30) :
    s.sendSequence ↔ SendBound s := by
  have := controlAllowance_le s.state
  unfold controlAllowance at this
  simp only [sendSequence, SendBound, flightSize, diff, controlAllowance, Bool.or_eq_true,
    Option.isNone_iff_eq_none, Bool.and_eq_true, sle_iff_dist]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact Or.inl h
    · have h := of_decide_eq_true h
      exact Or.inr (by omega)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨by omega, decide_eq_true (by omega)⟩

/-- A socket whose send side is `s`'s keeps the bound. -/
theorem SendBound.congr {s t : Socket} (h : SendBound s) (ht : t.tuple = s.tuple)
    (hs : t.state = s.state) (hu : t.localSeqNo = s.localSeqNo)
    (hn : t.remoteLastSeq = s.remoteLastSeq) (hl : t.txBuffer.len = s.txBuffer.len) :
    SendBound t := by
  unfold SendBound at h ⊢
  rw [ht, hs, hu, hn, hl]
  exact h

/-! ## Replies -/

section
variable {s : Socket} {cx : Context} {src dst : IPAddr} {repr : TcpRepr}

theorem ackReply_sendBound (h : SendBound s) : SendBound (s.ackReply cx src dst repr).1 :=
  h.congr rfl rfl rfl rfl rfl

theorem challengeAckReply_sendBound (h : SendBound s) :
    SendBound (s.challengeAckReply cx src dst repr).1 := by
  rw [challengeAckReply_fst]
  split
  · exact h
  · exact h.congr rfl rfl rfl rfl rfl

end

/-! ## Taking an ACK -/

/-- `takeAck` first records when the peer was heard from. -/
theorem currentAck_lastTs (s : Socket) (repr : TcpRepr) (t : Option Instant) :
    { s with remoteLastTs := t }.currentAck repr = s.currentAck repr := rfl

theorem currentAck_none {s : Socket} {repr : TcpRepr} (h : repr.ackNumber = none) :
    s.currentAck repr = none := by simp [currentAck, h]

/-- An ACK less than 2³¹ past SND.UNA is taken. -/
theorem currentAck_some {s : Socket} {repr : TcpRepr} {a : SeqNum}
    (h : repr.ackNumber = some a) (hd : dist s.localSeqNo a < 2 ^ 31) :
    s.currentAck repr = some a := by
  simp only [currentAck, h, Option.filter, slt_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  exact ite_eq_left (by omega)

/-- Any other is below it, and ignored. -/
theorem currentAck_old {s : Socket} {repr : TcpRepr} {a : SeqNum}
    (h : repr.ackNumber = some a) (hd : 2 ^ 31 ≤ dist s.localSeqNo a) :
    s.currentAck repr = none := by
  simp only [currentAck, h, Option.filter, slt_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  exact ite_eq_right (by omega)

section
variable (s : Socket) (cx : Context) (repr : TcpRepr) (n : Nat)

theorem takeAck_none (h : s.currentAck repr = none) :
    (s.takeAck cx repr n).localSeqNo = s.localSeqNo ∧
      (s.takeAck cx repr n).remoteLastSeq = s.remoteLastSeq := by
  generalize hr : s.takeAck cx repr n = r
  apply Id.of_run_eq_wp hr
  vcgen [takeAck] <;> simp_all +zetaDelta [currentAck_lastTs]

theorem takeAck_some {a : SeqNum} (h : s.currentAck repr = some a) :
    (s.takeAck cx repr n).localSeqNo = a ∧
      (s.takeAck cx repr n).remoteLastSeq =
        if slt s.remoteLastSeq a then a else s.remoteLastSeq := by
  generalize hr : s.takeAck cx repr n = r
  apply Id.of_run_eq_wp hr
  vcgen [takeAck] <;> simp_all +zetaDelta [currentAck_lastTs] <;>
    (rename_i hne heq; exact absurd heq.symm (hne _))

theorem takeAck_len : (s.takeAck cx repr n).txBuffer.len = s.txBuffer.len - n := by
  rw [takeAck_txBuffer]
  split
  · exact RingBuffer.len_dequeueAllocated ..
  · omega

end

/-! ## Acceptable ACKs -/

/-- What `checkAck` lets through, measured from SND.UNA: an RST, a SYN or
nothing ACKed before we are synchronized, our SYN ACKed in SYN-RECEIVED,
and afterwards an ACK of no more than the queued data and a FIN sent, or
one below SND.UNA. -/
def CheckOk (s : Socket) (repr : TcpRepr) : Prop :=
  repr.control = .rst ∨
  (s.state = .listen ∧ repr.ackNumber = none) ∨
  (s.state = .synSent ∧
    (repr.ackNumber = none ∨ repr.ackNumber = some (s.localSeqNo.add 1))) ∨
  (s.state = .synReceived ∧ repr.ackNumber = some (s.localSeqNo.add 1)) ∨
  (s.state ≠ .listen ∧ s.state ≠ .synSent ∧ s.state ≠ .synReceived ∧ ∃ a,
    repr.ackNumber = some a ∧
    (dist s.localSeqNo a ≤ s.txBuffer.len + (if (sentFlags s.state).2 then 1 else 0) ∨
      2 ^ 31 ≤ dist s.localSeqNo a))

theorem checkAck_ok {s : Socket} {cx : Context} {src dst : IPAddr} {repr : TcpRepr}
    (hL : s.txBuffer.len ≤ 2 ^ 30) (h : s.checkAck cx src dst repr = .ok ()) :
    CheckOk s repr := by
  unfold checkAck at h
  dsimp only at h
  repeat' split at h
  all_goals try simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at h
  all_goals unfold CheckOk
  all_goals first | (simp_all [acksSyn]; done) | skip
  all_goals
    rename_i a ha hlis hss hsr _ _ _ _ _ _ hfst hfin hmax _
    have hd := dist_lt s.localSeqNo a
    have e := add_dist s.localSeqNo a
    generalize dist s.localSeqNo a = d at hd e ⊢
    subst e
  -- Our SYN is in flight only before we are synchronized.
  all_goals first
    | (exfalso
       revert hfst hlis hss hsr
       cases s.state <;> simp [sentFlags]
       done)
    | skip
  all_goals
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hlis, hss, hsr, _, ha, ?_⟩)))
    simp only [hfin, ite_true, ite_false, Bool.false_eq_true, dist_self_add,
      Nat.mod_eq_of_lt hd]
    simp only [sgt_eq, dist_add_add, Nat.mod_eq_of_lt hd, decide_eq_true_eq] at hmax
    omega

/-! ## What an ACK frees -/

theorem ackedBy_none {s : Socket} {repr : TcpRepr} (h : repr.ackNumber = none) :
    (s.ackedBy repr).len = 0 := by
  unfold ackedBy
  dsimp only
  split <;> simp_all

/-- An ACK of our SYN alone frees nothing. -/
theorem ackedBy_syn {s : Socket} {repr : TcpRepr} (hsyn : (sentFlags s.state).1 = true)
    (hfin : (sentFlags s.state).2 = false) (h : repr.ackNumber = some (s.localSeqNo.add 1)) :
    (s.ackedBy repr).len = 0 ∧ (s.ackedBy repr).ofFin = false := by
  unfold ackedBy
  dsimp only
  split
  · exact ⟨rfl, rfl⟩
  · simp_all
  · rename_i a ha _
    simp only [h, Option.some.injEq] at ha
    subst ha
    simp [hsyn, hfin, sge_eq, dist_self, diff]

/-- Once synchronized, an ACK frees what it covers, less the FIN. -/
theorem ackedBy_some {s : Socket} {repr : TcpRepr} {a : SeqNum}
    (hsyn : (sentFlags s.state).1 = false) (hc : repr.control ≠ .rst)
    (h : repr.ackNumber = some a) (hd : dist s.localSeqNo a < 2 ^ 31) :
    (s.ackedBy repr).len = (if (sentFlags s.state).2 && s.txBuffer.len + 1 == dist s.localSeqNo a
      then dist s.localSeqNo a - 1 else dist s.localSeqNo a) ∧
    (s.ackedBy repr).ofFin =
      ((sentFlags s.state).2 && s.txBuffer.len + 1 == dist s.localSeqNo a) := by
  unfold ackedBy
  dsimp only
  split
  · exact absurd ‹_› hc
  · simp_all
  · rename_i a' ha _
    simp only [h, Option.some.injEq] at ha
    subst ha
    simp only [hsyn, Bool.false_eq_true, ite_false, add_zero, sge_eq, decide_eq_true_eq, diff,
      hd, ite_true]
    split <;> simp_all

/-- An ACK below SND.UNA frees nothing. -/
theorem ackedBy_old {s : Socket} {repr : TcpRepr} {a : SeqNum}
    (hsyn : (sentFlags s.state).1 = false) (h : repr.ackNumber = some a)
    (hd : 2 ^ 31 ≤ dist s.localSeqNo a) : (s.ackedBy repr).len = 0 := by
  unfold ackedBy
  dsimp only
  split
  · rfl
  · rfl
  · rename_i a' ha _
    simp only [h, Option.some.injEq] at ha
    subst ha
    simp only [hsyn, Bool.false_eq_true, ite_false, add_zero, sge_eq, decide_eq_true_eq]
    rw [ite_eq_right (by omega)]

/-! ## Transitions -/

/-- SND.NXT after taking an ACK `d` past SND.UNA, from `n` past it: the ACK
itself, if it is further, which leaves nothing in flight. -/
theorem flight_after_ack (U : SeqNum) {n m d : Nat} (hn : n ≤ m) (hm : m < 2 ^ 31)
    (hd : d < 2 ^ 31) :
    dist (U.add d) (if slt (U.add n) (U.add d) then U.add d else U.add n) ≤ m - d := by
  split
  · simp [dist_self]
  · rename_i h
    simp only [slt_eq, dist_add_add, decide_eq_true_eq, Nat.mod_eq_of_lt (show n < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show d < 2 ^ 32 by omega)] at h ⊢
    omega

theorem takeMss_send (s : Socket) (repr : TcpRepr) :
    (s.takeMss repr).localSeqNo = s.localSeqNo ∧ (s.takeMss repr).remoteLastSeq = s.remoteLastSeq := by
  unfold takeMss
  split <;> (try split) <;> exact ⟨rfl, rfl⟩

/-- After the peer's SYN in SYN-SENT, at most our SYN is in flight. -/
theorem resumeAfterSyn_dist (s : Socket) (repr : TcpRepr) :
    dist s.localSeqNo (s.resumeAfterSyn repr) ≤ 1 := by
  unfold resumeAfterSyn
  split <;> simp [dist_self, dist_self_add]

/-- Once synchronized, taking an acceptable ACK keeps the bound, in any state
whose allowance for our FIN is no smaller, or once the peer is forgotten. -/
theorem sendBound_takeAck {s t : Socket} {cx : Context} {repr : TcpRepr} {a : SeqNum}
    {sf : Bool} (hL : s.txBuffer.len ≤ 2 ^ 30) (hb : SendBound s)
    (ha : repr.ackNumber = some a)
    (hd : dist s.localSeqNo a ≤ s.txBuffer.len + (if sf then 1 else 0))
    (hs : controlAllowance s.state ≤ 1) (hu : t.localSeqNo = s.localSeqNo)
    (hn : t.remoteLastSeq = s.remoteLastSeq) (hl : t.txBuffer.len = s.txBuffer.len)
    (ht : t.tuple = none ∨
      t.tuple = s.tuple ∧ controlAllowance s.state ≤ controlAllowance t.state) :
    SendBound (t.takeAck cx repr
      (if (sf && s.txBuffer.len + 1 == dist s.localSeqNo a) = true then dist s.localSeqNo a - 1
        else dist s.localSeqNo a)) := by
  obtain ⟨hu', hn'⟩ := takeAck_some t cx repr _
    (currentAck_some ha (by rw [hu]; split at hd <;> omega))
  unfold SendBound at hb ⊢
  rw [takeAck_len, hu', hn', takeAck_tuple, takeAck_state, hn, hl]
  rcases ht with ht | ⟨ht, hst⟩
  · exact Or.inl ht
  rw [ht]
  rcases hb with hb | hb
  · exact Or.inl hb
  right
  have := flight_after_ack s.localSeqNo (n := dist s.localSeqNo s.remoteLastSeq)
    (m := s.txBuffer.len + controlAllowance s.state) (d := dist s.localSeqNo a) hb
    (by omega) (by split at hd <;> omega)
  rw [add_dist, add_dist] at this
  have h1 : (if sf then 1 else 0) ≤ 1 := by split <;> omega
  split
  · simp [dist_self]
  · rename_i hc
    simp only [hc, Bool.false_eq_true, ite_false] at this
    split
    · rename_i hf
      simp only [Bool.and_eq_true, beq_iff_eq] at hf
      omega
    · rename_i hf
      cases sf <;> simp only [Bool.false_and, Bool.true_and, beq_iff_eq, Bool.false_eq_true,
        ite_false, ite_true] at hd hf <;> omega

/-- An ACK of our SYN alone is taken, before our SYN is acknowledged. -/
theorem takeAck_syn {s : Socket} {repr : TcpRepr} (cx : Context) (n : Nat)
    (ha : repr.ackNumber = some (s.localSeqNo.add 1)) (t : Socket)
    (hu : t.localSeqNo = s.localSeqNo) :
    (t.takeAck cx repr n).localSeqNo = s.localSeqNo.add 1 ∧
      (t.takeAck cx repr n).remoteLastSeq =
        if slt t.remoteLastSeq (s.localSeqNo.add 1) then s.localSeqNo.add 1
        else t.remoteLastSeq :=
  takeAck_some t cx repr n (currentAck_some ha (by rw [hu, dist_self_add]; decide))

/-- Ignoring an ACK below SND.UNA keeps the bound, in the same states. -/
theorem sendBound_takeAck_old {s t : Socket} {cx : Context} {repr : TcpRepr} {a : SeqNum}
    (hb : SendBound s) (ha : repr.ackNumber = some a) (hd : 2 ^ 31 ≤ dist s.localSeqNo a)
    (hu : t.localSeqNo = s.localSeqNo) (hn : t.remoteLastSeq = s.remoteLastSeq)
    (hl : t.txBuffer.len = s.txBuffer.len)
    (ht : t.tuple = none ∨
      t.tuple = s.tuple ∧ controlAllowance s.state ≤ controlAllowance t.state) :
    SendBound (t.takeAck cx repr 0) := by
  obtain ⟨hu', hn'⟩ := takeAck_none t cx repr 0 (currentAck_old ha (hu ▸ hd))
  unfold SendBound at hb ⊢
  rw [takeAck_len, hu', hn', takeAck_tuple, takeAck_state, hu, hn, hl]
  rcases ht with ht | ⟨ht, hst⟩
  · exact Or.inl ht
  · rw [ht]
    exact hb.imp id (by omega)

/-- What `transition` must keep, with the ACK taken after it. -/
def TransSend (cx : Context) (repr : TcpRepr) (n : Nat) : Except Outcome Socket → Prop
  | .ok t => SendBound (t.takeAck cx repr n)
  | .error o => SendBound o.1

theorem transition_send {s : Socket} {cx : Context} {src dst : IPAddr} {repr : TcpRepr}
    {c : Control} (hL : s.txBuffer.len ≤ 2 ^ 30) (hb : SendBound s) (hc : CheckOk s repr)
    (hrst : repr.control = .rst → c = .rst) :
    TransSend cx repr (s.ackedBy repr).len
      (s.transition cx src dst repr c (s.ackedBy repr).ofFin) := by
  rcases hc with hr | ⟨hs, ha⟩ | ⟨hs, ha⟩ | ⟨hs, ha⟩ | ⟨hs₁, hs₂, hs₃, a, ha, hd | hd⟩
  -- An RST never gets past `transition`.
  · rw [hrst hr]
    unfold transition
    split
    all_goals simp only [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    all_goals (repeat' split)
    all_goals (try simp only [TransSend])
    all_goals first | exact hb | exact Or.inl rfl | exact Or.inl s.leaveSynReceived_tuple |
      contradiction
  -- LISTEN: a SYN starts a connection with nothing in flight.
  · rw [ackedBy_none ha]
    cases c
    all_goals simp only [transition, hs, TransSend, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw]
    all_goals first | exact hb | skip
    right
    obtain ⟨hu, hn⟩ := takeAck_none _ cx repr 0 (currentAck_none ha)
    rw [hu, hn]
    simp [dist_self]
  -- SYN-SENT: the peer's SYN, and our SYN ACKed with it or not.
  · have h0 : (s.ackedBy repr).len = 0 := by
      rcases ha with ha | ha
      · exact ackedBy_none ha
      · exact (ackedBy_syn (by simp [hs, sentFlags]) (by simp [hs, sentFlags]) ha).1
    rw [h0]
    cases c
    all_goals simp only [transition, hs, TransSend, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw]
    all_goals first | exact hb | exact Or.inl rfl | skip
    right
    obtain ⟨hu, -⟩ := takeMss_send s repr
    rw [takeAck_len]
    rcases ha with ha | ha
    · obtain ⟨hu', hn'⟩ := takeAck_none _ cx repr 0 (currentAck_none ha)
      rw [hu', hn']
      have hd := resumeAfterSyn_dist ((s.takeMss repr).takeSynOptions repr) repr
      generalize ((s.takeMss repr).takeSynOptions repr).resumeAfterSyn repr = q at hd ⊢
      simp only [takeSynOptions, hu] at hd
      simp only [takeSynOptions, hu]
      refine Nat.le_trans hd ?_
      simp [ha, controlAllowance, mayHaveSynInFlight, mayHaveFinSent]
    · rw [(takeAck_syn cx 0 ha _ ?_).1, (takeAck_syn cx 0 ha _ ?_).2]
      · simp [takeSynOptions, resumeAfterSyn, ha, hu, slt_irrefl, dist_self]
      · exact hu
      · exact hu
  -- SYN-RECEIVED: the ACK of our SYN, which frees nothing.
  · obtain ⟨h0, hf0⟩ := ackedBy_syn (s := s) (by simp [hs, sentFlags]) (by simp [hs, sentFlags]) ha
    rw [h0, hf0]
    have hb' : s.tuple = none ∨ dist s.localSeqNo s.remoteLastSeq ≤ s.txBuffer.len + 1 := by
      simpa [SendBound, hs, controlAllowance, mayHaveSynInFlight, mayHaveFinSent] using hb
    cases c
    all_goals simp only [transition, hs, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    all_goals (repeat' split)
    all_goals simp only [TransSend]
    all_goals first | exact hb | exact Or.inl rfl | exact Or.inl s.leaveSynReceived_tuple | skip
    all_goals
      unfold SendBound
      rw [takeAck_len, (takeAck_syn cx 0 ha _ ?_).1, (takeAck_syn cx 0 ha _ ?_).2,
        takeAck_tuple, takeAck_state]
      any_goals rfl
      dsimp only
      rcases hb' with hb' | hb'
      · exact Or.inl hb'
      · right
        have := flight_after_ack s.localSeqNo (n := dist s.localSeqNo s.remoteLastSeq)
          (m := s.txBuffer.len + 1) (d := 1) hb' (by omega) (by omega)
        rw [add_dist] at this
        simp only [controlAllowance, mayHaveSynInFlight, mayHaveFinSent, Bool.false_eq_true,
          ite_false]
        omega
  -- Synchronized, with an ACK below SND.UNA: nothing of it is taken.
  rotate_left
  · rw [ackedBy_old (by revert hs₂ hs₃; cases s.state <;> simp [sentFlags]) ha hd]
    generalize (s.ackedBy repr).ofFin = f
    cases hst : s.state
    all_goals first
      | exact absurd hst hs₁
      | exact absurd hst hs₂
      | exact absurd hst hs₃
      | skip
    all_goals cases c
    all_goals simp only [transition, hst, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    all_goals (repeat' split)
    all_goals simp only [TransSend]
    all_goals first
      | exact hb
      | exact Or.inl rfl
      | exact sendBound_takeAck_old hb ha hd rfl rfl rfl
          (by first
            | exact Or.inl rfl
            | exact Or.inr ⟨rfl, by simp [hst, controlAllowance, mayHaveSynInFlight,
                mayHaveFinSent]⟩)
  -- Synchronized: the ACK is within what may have been sent.
  · have hd' : dist s.localSeqNo a < 2 ^ 31 := by split at hd <;> omega
    have hlen : ∀ (_ : repr.control ≠ .rst), (s.ackedBy repr).len =
        if ((sentFlags s.state).2 && s.txBuffer.len + 1 == dist s.localSeqNo a) = true then
          dist s.localSeqNo a - 1 else dist s.localSeqNo a := fun hcr =>
      (ackedBy_some (by revert hs₂ hs₃; cases s.state <;> simp [sentFlags]) hcr ha hd').1
    generalize (s.ackedBy repr).len = n at hlen ⊢
    generalize (s.ackedBy repr).ofFin = f
    have hcr : c ≠ .rst → repr.control ≠ .rst := fun hc hr => hc (hrst hr)
    cases hst : s.state
    all_goals first
      | exact absurd hst hs₁
      | exact absurd hst hs₂
      | exact absurd hst hs₃
      | skip
    all_goals rw [hst] at hd hlen
    all_goals cases c
    all_goals simp only [transition, hst, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    all_goals (repeat' split)
    all_goals simp only [TransSend]
    all_goals first
      | exact hb
      | exact Or.inl rfl
      | (rw [hlen (hcr (by decide))]
         exact sendBound_takeAck hL hb ha hd
           (by simp [hst, controlAllowance, mayHaveSynInFlight, mayHaveFinSent]) rfl rfl rfl
           (by first
             | exact Or.inl rfl
             | exact Or.inr ⟨rfl, by simp [hst, controlAllowance, mayHaveSynInFlight,
                 mayHaveFinSent]⟩))
      | skip

/-! ## `process` -/

theorem updateTimers_sendBound {s : Socket} {cx : Context} {repr : TcpRepr} {n : Nat}
    {all : Bool} (h : SendBound s) : SendBound (s.updateTimers cx repr n all) := by
  have : (s.updateTimers cx repr n all).localSeqNo = s.localSeqNo ∧
      (s.updateTimers cx repr n all).remoteLastSeq = s.remoteLastSeq := by
    generalize hr : s.updateTimers cx repr n all = r
    apply Id.of_run_eq_wp hr
    vcgen [updateTimers] <;> simp_all +zetaDelta
  exact h.congr (by simp) (by simp) this.1 this.2 (by simp)

theorem receive_sendBound {s : Socket} {cx : Context} {src dst : IPAddr} {repr : TcpRepr}
    {payload : ByteArray} {offset : Nat} (h : SendBound s) :
    SendBound (s.receive cx src dst repr payload offset).1 := by
  have : (s.receive cx src dst repr payload offset).1.localSeqNo = s.localSeqNo ∧
      (s.receive cx src dst repr payload offset).1.remoteLastSeq = s.remoteLastSeq := by
    simp only [receive]
    repeat' split
    all_goals simp_all [ackReply]
  exact h.congr (receive_connection ..).2.1 (receive_connection ..).1 this.1 this.2 (by simp)

/-- What `checkAck` must keep, if it ends processing. -/
def CheckSend : Except Outcome Unit → Prop
  | .ok _ => True
  | .error o => SendBound o.1

theorem checkAck_send {s : Socket} {cx : Context} {src dst : IPAddr} {repr : TcpRepr}
    (h : SendBound s) : CheckSend (s.checkAck cx src dst repr) := by
  unfold checkAck
  dsimp only
  repeat' split
  all_goals simp only [CheckSend, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
  all_goals first
    | trivial
    | exact h
    | exact challengeAckReply_sendBound h
    | exact Or.inl s.leaveSynReceived_tuple

/-- What `trimToWindow` must keep, if it ends processing, and otherwise
leaves of the send side. -/
def TrimSend (s : Socket) (seq : SeqNum) : Except Outcome (Socket × ByteArray × Nat) → Prop
  | .ok (s', _, _) => s' = s ∨ s' = { s with localRxLastSeq := some seq }
  | .error o => SendBound o.1

theorem trimToWindow_send {s : Socket} {cx : Context} {src dst : IPAddr} {repr : TcpRepr}
    (h : SendBound s) : TrimSend s repr.seqNumber (s.trimToWindow cx src dst repr) := by
  unfold trimToWindow
  split
  · exact Or.inl rfl
  · exact Or.inl rfl
  dsimp only
  split
  · split
    · exact Or.inr rfl
    · exact h
  split
  · simp [TrimSend, pure, Except.pure]
  · repeat' split
    all_goals simp only [TrimSend, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
    all_goals first
      | exact h
      | exact challengeAckReply_sendBound h
      | exact challengeAckReply_sendBound (h.congr rfl rfl rfl rfl rfl)
      | exact ackReply_sendBound h
      | exact ackReply_sendBound (h.congr rfl rfl rfl rfl rfl)

theorem process_sendBound {s : Socket} {cx : Context} {src dst : IPAddr} {repr : TcpRepr}
    (hL : s.txBuffer.len ≤ 2 ^ 30) (h : SendBound s) :
    SendBound (s.process cx src dst repr).1 := by
  have hc := checkAck_send (cx := cx) (src := src) (dst := dst) (repr := repr) h
  have hok : s.checkAck cx src dst repr = .ok () → CheckOk s repr := checkAck_ok hL
  have ht := trimToWindow_send (cx := cx) (src := src) (dst := dst) (repr := repr) h
  unfold process processPhases
  revert hc ht hok
  cases s.checkAck cx src dst repr with
  | error o => intro hc _ _; exact hc
  | ok u =>
    intro _ hok ht
    have hck := hok rfl
    revert ht
    cases s.trimToWindow cx src dst repr with
    | error o => intro ht; exact ht
    | ok r =>
      obtain ⟨s', p, off⟩ := r
      intro ht
      have hkeep : SendBound s' ∧ CheckOk s' repr ∧ s'.txBuffer.len ≤ 2 ^ 30 := by
        rcases ht with rfl | rfl
        · exact ⟨h, hck, hL⟩
        · exact ⟨h, hck, hL⟩
      clear ht hck hok
      obtain ⟨h', hck', hL'⟩ := hkeep
      have key : ∀ c T, (repr.control = .rst → c = .rst) →
          s'.transition cx src dst repr c (s'.ackedBy repr).ofFin = T →
          TransSend cx repr (s'.ackedBy repr).len T := by
        intro c T hr hT
        subst hT
        exact transition_send hL' h' hck' hr
      simp only [bind, Except.bind, pure, Except.pure]
      split
      all_goals
        rename_i heq
        split at heq
        all_goals
          rename_i htr
          have hk := key _ _ (by intro hr; simp [hr, Control.quashPsh]) htr
          -- The challenge ACK in LAST-ACK, the ACK of a FIN after a gap, or on to
          -- `receive`.
          try split at heq
          all_goals try split at heq
          all_goals cases heq
      all_goals simp only [TransSend] at hk
      all_goals first
        | exact hk
        | exact receive_sendBound (updateTimers_sendBound hk)
        | exact challengeAckReply_sendBound (updateTimers_sendBound hk)
        | exact ackReply_sendBound (updateTimers_sendBound hk)

/-! ## Sending -/

section SegEnd
variable {t : Socket} {sz : Nat} {st : State}

private theorem dist_self_add_le (a : SeqNum) (k : Nat) : dist a (a.add k) ≤ k := by
  rw [dist_self_add]; exact Nat.mod_le _ _

/-- SND.NXT, with the data after it. -/
theorem end_data0 (hL : t.txBuffer.len ≤ 2 ^ 30) :
    dist t.localSeqNo (t.remoteLastSeq.add (t.txBuffer.getAllocated t.flightSize sz).size) ≤
      max (dist t.localSeqNo t.remoteLastSeq) (t.txBuffer.len + controlAllowance t.state) := by
  have hP := RingBuffer.size_getAllocated t.txBuffer t.flightSize sz
  have hF : t.flightSize = dist t.localSeqNo t.remoteLastSeq := rfl
  by_cases h0 : (t.txBuffer.getAllocated t.flightSize sz).size = 0
  · rw [h0, SeqNum.add_zero]; exact Nat.le_max_left _ _
  · rw [dist_add_right _ _ (by omega)]
    exact Nat.le_trans (by omega) (Nat.le_max_right _ _)

/-- SND.NXT, with the data after it and a FIN. -/
theorem end_data1 (hL : t.txBuffer.len ≤ 2 ^ 30)
    (h : (t.flightSize + (t.txBuffer.getAllocated t.flightSize sz).size == t.txBuffer.len) = true)
    (hs : t.state = st) (hA : 1 ≤ controlAllowance st) :
    dist t.localSeqNo (t.remoteLastSeq.add ((t.txBuffer.getAllocated t.flightSize sz).size + 1)) ≤
      max (dist t.localSeqNo t.remoteLastSeq) (t.txBuffer.len + controlAllowance t.state) := by
  have hF : t.flightSize = dist t.localSeqNo t.remoteLastSeq := rfl
  rw [beq_iff_eq] at h
  subst hs
  rw [dist_add_right _ _ (by omega)]
  exact Nat.le_trans (by omega) (Nat.le_max_right _ _)

/-- A fast retransmission from SND.UNA. -/
theorem end_retx0 :
    dist t.localSeqNo (t.localSeqNo.add (t.txBuffer.getAllocated 0 sz).size) ≤
      max (dist t.localSeqNo t.remoteLastSeq) (t.txBuffer.len + controlAllowance t.state) := by
  have hP := RingBuffer.size_getAllocated t.txBuffer 0 sz
  exact Nat.le_trans (dist_self_add_le _ _) (Nat.le_trans (by omega) (Nat.le_max_right _ _))

/-- A fast retransmission from SND.UNA, with a FIN. -/
theorem end_retx1
    (h : (0 + (t.txBuffer.getAllocated 0 sz).size == t.txBuffer.len) = true)
    (hs : t.state = st) (hA : 1 ≤ controlAllowance st) :
    dist t.localSeqNo (t.localSeqNo.add ((t.txBuffer.getAllocated 0 sz).size + 1)) ≤
      max (dist t.localSeqNo t.remoteLastSeq) (t.txBuffer.len + controlAllowance t.state) := by
  rw [beq_iff_eq] at h
  subst hs
  exact Nat.le_trans (dist_self_add_le _ _) (Nat.le_trans (by omega) (Nat.le_max_right _ _))

/-- A SYN, or our FIN alone, from SND.UNA. -/
theorem end_one (hs : t.state = st) (hA : 1 ≤ controlAllowance st) :
    dist t.localSeqNo (t.localSeqNo.add 1) ≤
      max (dist t.localSeqNo t.remoteLastSeq) (t.txBuffer.len + controlAllowance t.state) := by
  subst hs
  exact Nat.le_trans (dist_self_add_le _ _) (Nat.le_trans (by omega) (Nat.le_max_right _ _))

/-- Where our FIN is wanted, the state allows it. -/
theorem allowance_of_wantsFin {b : Bool} (h : (t.wantsFin && b) = true) :
    1 ≤ controlAllowance t.state := by
  simp only [Bool.and_eq_true, wantsFin] at h
  split at h <;> simp_all +decide [controlAllowance]

end SegEnd

/-- What `prepare_segEnd` says of a segment: the RST of a closed connection, a
keep-alive, an ACK alone, or one that ends no further from SND.UNA than
`remoteLastSeq` is, or than the queued data and the SYN and FIN the state
allows. -/
def EndsInBound (p : Socket) (ka : Bool) (seq : SeqNum) (len : Nat) : Prop :=
  p.state = .closed ∨ ka = true ∨ len = 0 ∨
    dist p.localSeqNo (seq.add len) ≤
      max (dist p.localSeqNo p.remoteLastSeq) (p.txBuffer.len + controlAllowance p.state)

theorem EndsInBound.closed {p : Socket} {ka : Bool} {seq : SeqNum} {len : Nat}
    (h : p.state = .closed) : EndsInBound p ka seq len := Or.inl h

theorem EndsInBound.keepAlive {p : Socket} {ka : Bool} {seq : SeqNum} {len : Nat}
    (h : ka = true) : EndsInBound p ka seq len := Or.inr (Or.inl h)

theorem EndsInBound.of_le {p : Socket} {ka : Bool} {seq : SeqNum} {len : Nat}
    (h : dist p.localSeqNo (seq.add len) ≤
      max (dist p.localSeqNo p.remoteLastSeq) (p.txBuffer.len + controlAllowance p.state)) :
    EndsInBound p ka seq len := Or.inr (Or.inr (Or.inr h))

/-- An ACK alone takes no sequence space, wherever it goes. -/
theorem EndsInBound.ack {p : Socket} {ka : Bool} {a seq : SeqNum} {r : TcpRepr} {len : Nat}
    (hl : r.payload.size + r.control.len = len) (h : EndsInBound p ka seq len) :
    EndsInBound p ka (if r.isEmpty = true then a else seq) len := by
  subst hl
  split
  · rename_i he
    refine Or.inr (Or.inr (Or.inl ?_))
    simp only [TcpRepr.isEmpty, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      ByteArray.isEmpty] at he
    rcases he with ⟨h0, hc | hc⟩ <;> simp [Control.len, h0, hc]
  · exact h

/-- A segment `prepare` builds ends no further from SND.UNA than where sending
resumes, or than the queued data and the SYN and FIN the state allows. Left
out are the segments that do not move where sending resumes: the RST of a
closed connection, after which the peer is forgotten, a keep-alive, and an ACK
alone. They go at SND.NXT, which `sentFitsQueue` bounds. -/
theorem prepare_segEnd (s : Socket) (cx : Context) (hL : s.txBuffer.len ≤ 2 ^ 30) :
    ∀ sent, (s.prepare cx).2 = some sent → EndsInBound (s.prepare cx).1
      sent.isKeepAlive sent.packet.segment.seqNumber sent.packet.segment.segmentLen := by
  replace hL : (s.runTimers cx.now).txBuffer.len ≤ 2 ^ 30 := by rwa [runTimers_txBuffer]
  generalize hr : s.prepare cx = r
  apply Id.of_run_eq_wp hr
  vcgen [prepare]
  all_goals ((try intro _ _); rename_i hsent; cases hsent)
  all_goals try (with_reducible exact EndsInBound.closed ‹_›)
  all_goals try (with_reducible exact EndsInBound.keepAlive ‹_›)
  all_goals simp +zetaDelta only [TcpRepr.segmentLen, Control.len, ite_true, ite_false,
    Bool.false_eq_true, ByteArray.size_empty, Nat.zero_add, Nat.add_zero]
  all_goals try (with_reducible refine EndsInBound.ack ?_ ?_
                 · simp only [Control.len, ByteArray.size_empty, Nat.zero_add, Nat.add_zero])
  all_goals with_reducible refine EndsInBound.of_le ?_
  all_goals try simp only [SeqNum.add_zero]
  all_goals try (with_reducible exact Nat.le_max_left _ _)
  all_goals try (simp only [dist_self, Nat.zero_le]; done)
  all_goals try (simp_all only [beq_self_eq_true]; done)
  all_goals try (with_reducible exact absurd ‹(Control.fin == Control.syn) = true› (by decide))
  all_goals first
    | with_reducible exact end_data0 hL
    | with_reducible exact end_retx0
    | (-- With a FIN: the state allows one, and it follows the last of the text.
       have hA := allowance_of_wantsFin ‹_›
       have hE := ‹(_ + ByteArray.size _ == RingBuffer.len _) = true›
       simp +zetaDelta only [ite_true, ite_false, Bool.false_eq_true] at hA hE
       first
         | with_reducible exact end_data1 hL hE rfl hA
         | with_reducible exact end_retx1 hE rfl hA
         | with_reducible exact end_one rfl hA)
    | (with_reducible apply end_one <;> first | with_reducible assumption | decide)

theorem runTimers_sendBound {s : Socket} {now : Instant} (h : SendBound s) :
    SendBound (s.runTimers now) := by
  unfold SendBound at h ⊢
  rw [runTimers_tuple, runTimers_localSeqNo, runTimers_txBuffer]
  rcases h with h | h
  · exact Or.inl h
  right
  have h2 : controlAllowance .closed = 2 := rfl
  have := controlAllowance_le s.state
  rcases s.runTimers_remoteLastSeq now with hn | hn <;>
    rcases s.runTimers_state now with hs | hs <;> rw [hn, hs] <;>
    (try rw [dist_self]) <;> (try rw [h2]) <;> omega

theorem prepare_sendBound {s : Socket} {cx : Context} (h : SendBound s) :
    SendBound (s.prepare cx).1 := by
  have hb := runTimers_sendBound (now := cx.now) h
  generalize hr : s.prepare cx = r
  apply Id.of_run_eq_wp hr
  vcgen [prepare]
  all_goals first
    | exact h
    | exact hb
    | exact Or.inl rfl
    | exact hb.congr rfl rfl rfl rfl rfl

theorem afterSend_sendBound {s : Socket} {cx : Context} {sent : Sent} (h : SendBound s)
    (hend : s.EndsInBound sent.isKeepAlive sent.packet.segment.seqNumber
      sent.packet.segment.segmentLen) :
    SendBound (s.afterSend cx sent) := by
  unfold afterSend
  simp only [Id.run, pure]
  -- A closed connection's RST has gone, and the peer is forgotten.
  rcases hend with hc | hka | h0 | hend
  · repeat' split
    all_goals first
      | exact Or.inl rfl
      | with_reducible exact h.congr rfl rfl rfl rfl rfl
      | simp_all
  -- A keep-alive and an ACK alone leave where sending resumes.
  · simp only [hka]
    repeat' split
    all_goals first
      | exact Or.inl rfl
      | with_reducible exact h.congr rfl rfl rfl rfl rfl
      | simp_all
  · simp only [h0]
    repeat' split
    all_goals first
      | exact Or.inl rfl
      | with_reducible exact h.congr rfl rfl rfl rfl rfl
      | simp_all
  generalize hm : s.remoteLastSeq.max
    (sent.packet.segment.seqNumber.add sent.packet.segment.segmentLen) = m
  have hb : s.tuple = none ∨
      dist s.localSeqNo m ≤ s.txBuffer.len + controlAllowance s.state := by
    rcases h with h | h
    · exact Or.inl h
    right
    rw [← hm]
    unfold SeqNum.max
    split
    · exact h
    · exact Nat.le_trans hend (Nat.max_le.mpr ⟨h, Nat.le_refl _⟩)
  repeat' split
  all_goals first
    | exact Or.inl rfl
    | with_reducible exact h.congr rfl rfl rfl rfl rfl
    | exact hb

theorem dispatch_sendBound {s : Socket} {cx : Context} (hL : s.txBuffer.len ≤ 2 ^ 30)
    (h : SendBound s) : SendBound (s.dispatch cx).1 := by
  have hp := prepare_sendBound (cx := cx) h
  have he := prepare_segEnd s cx hL
  unfold dispatch
  split
  · rename_i heq
    rw [heq] at hp he
    exact afterSend_sendBound hp (he _ rfl)
  · rename_i heq
    rw [heq] at hp
    exact hp

/-! ## User calls and the step invariant -/

/-- A change of state that allows at least as much in flight keeps the
bound. -/
theorem SendBound.of_state {s : Socket} {st : State} (h : SendBound s)
    (hA : controlAllowance s.state ≤ controlAllowance st) : SendBound { s with state := st } := by
  unfold SendBound at h ⊢
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (by dsimp only; omega)

/-- Every step keeps SND.NXT no further past SND.UNA than the queued data and
the SYN and FIN the state allows, with a transmit buffer of at most 2³⁰
bytes, as `Stack.new` ensures, and both buffers well formed, so that what is
queued fits the buffer. -/
theorem Step.sendSequence {s s' : Socket} (h : Step s s')
    (hcap : s.txBuffer.capacity ≤ 2 ^ 30) (hbuf : s.buffersWellFormed) (hs : s.sendSequence) :
    s'.sendSequence := by
  have hwf := hbuf
  simp only [Socket.buffersWellFormed, Bool.and_eq_true] at hwf
  have hL : s.txBuffer.len ≤ 2 ^ 30 :=
    Nat.le_trans (RingBuffer.len_le_capacity hwf.2) hcap
  have hL' : s'.txBuffer.len ≤ 2 ^ 30 := by
    have hwf' := Step.buffersWellFormed h hbuf
    simp only [Socket.buffersWellFormed, Bool.and_eq_true] at hwf'
    exact Nat.le_trans (RingBuffer.len_le_capacity hwf'.2) (h.txBuffer_capacity ▸ hcap)
  rw [sendSequence_iff hL] at hs
  rw [sendSequence_iff hL']
  cases h with
  | process => exact process_sendBound hL hs
  | prepare => exact prepare_sendBound hs
  | dispatch => exact dispatch_sendBound hL hs
  | listen h =>
    obtain ⟨_, rfl⟩ := listen_ok h
    exact Or.inl rfl
  | connect h =>
    obtain ⟨_, rfl⟩ := connect_ok h
    right
    simp [dist_self]
  | sendSlice h =>
    obtain ⟨_, _, rfl⟩ := sendSlice_ok h
    unfold SendBound at hs ⊢
    have := RingBuffer.len_enqueueSlice s.txBuffer ‹ByteArray›
    rcases hs with hs | hs
    · exact Or.inl hs
    · exact Or.inr (by dsimp only; omega)
  | recv h => obtain ⟨_, rfl⟩ := recv_ok h; exact hs.congr rfl rfl rfl rfl rfl
  | recvSlice h => rw [recvSlice_ok h]; exact hs.congr rfl rfl rfl rfl rfl
  | reset => exact Or.inl rfl
  | close =>
    simp only [Socket.close]
    split
    all_goals first
      | exact hs
      | exact hs.of_state (by rename_i hst; simp [hst, controlAllowance, mayHaveSynInFlight,
          mayHaveFinSent])
  | abort =>
    exact hs.of_state (controlAllowance_le s.state)
  | setKeepAlive => simp only [Socket.setKeepAlive]; split <;> exact hs
  | setHopLimit => simp only [Socket.setHopLimit]; split <;> exact hs
  | setCongestionControl => rename_i c; cases c <;> exact hs
  | bind => exact hs
  | _ => exact hs

theorem new_sendSequence (rx tx : Nat) : (new rx tx).sendSequence := by
  simp [new, Socket.sendSequence]

end Smollet.TCP.Socket
