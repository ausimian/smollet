import Smollet.TCP.Invariants.SendSequence

/-!
# What was sent fits the queue

Every step keeps the highest sequence number sent within what is queued and
our SYN or FIN (`sentFitsQueue`), and nothing queued to send in the states
that can have no data (`queuesMatchState`). The two are proved of `process`
together. An ACK that takes us to FIN-WAIT-2 or TIME-WAIT covers our FIN, and
so everything queued and everything sent.

Every step also keeps the largest window taken from the peer to one that a
segment can carry (`maxSndWndInRange`).
-/

set_option experimental.vcgen true

namespace Smollet.TCP.Socket

open Smollet.Storage Smollet.Wire Std.WP SeqNum
open Std.Net (IPAddr)

/-- How many of our SYN and FIN a state may have unacknowledged. -/
def unackedControl (st : State) : Nat :=
  (if (sentFlags st).1 then 1 else 0) + (if (sentFlags st).2 then 1 else 0)

/-- The states with nothing queued to send. -/
def noData : State → Bool
  | .listen | .synSent | .synReceived | .finWait2 | .timeWait => true
  | _ => false

/-- `sentFitsQueue`, and what `queuesMatchState` says of the transmit
buffer. -/
def SentOk (s : Socket) : Prop :=
  (s.state = .closed ∨ s.state = .listen ∨
    dist s.localSeqNo s.sndMax ≤ s.txBuffer.len + unackedControl s.state) ∧
  (noData s.state = true → s.txBuffer.len = 0)

theorem sentFitsQueue_iff (s : Socket) : s.sentFitsQueue ↔
    (s.state = .closed ∨ s.state = .listen ∨
      dist s.localSeqNo s.sndMax ≤ s.txBuffer.len + unackedControl s.state) := by
  unfold sentFitsQueue unackedControl
  cases s.state <;> simp [sentFlags]

theorem queuesMatchState_iff (s : Socket) : s.queuesMatchState ↔
    (noData s.state = true → s.txBuffer.len = 0) ∧
      (s.state = .listen ∨ s.state = .synSent ∨ s.state = .synReceived →
        s.assembler.contigs = []) := by
  unfold queuesMatchState noData Assembler.isEmpty
  cases s.state <;> simp

/-- A socket whose send side is `s`'s keeps both. -/
theorem SentOk.congr {s t : Socket} (h : SentOk s) (hs : t.state = s.state)
    (hu : t.localSeqNo = s.localSeqNo) (hn : t.sndMax = s.sndMax)
    (hl : t.txBuffer.len = s.txBuffer.len) : SentOk t := by
  unfold SentOk at h ⊢
  rw [hs, hu, hn, hl]
  exact h

theorem SentOk.of_closed {s : Socket} (h : s.state = .closed) : SentOk s :=
  ⟨Or.inl h, by simp [h, noData]⟩

section
variable {s : Socket} {cx : Context} {src dst : IPAddr} {repr : TcpRepr}

theorem ackReply_sentOk (h : SentOk s) : SentOk (s.ackReply cx src dst repr).1 :=
  h.congr rfl rfl rfl rfl

theorem challengeAckReply_sentOk (h : SentOk s) :
    SentOk (s.challengeAckReply cx src dst repr).1 := by
  rw [challengeAckReply_fst]
  split
  · exact h
  · exact h.congr rfl rfl rfl rfl

theorem leaveSynReceived_sentOk (h : SentOk s) (hs : s.state = .synReceived) :
    SentOk s.leaveSynReceived := by
  have := h.2 (by simp [hs, noData])
  unfold leaveSynReceived
  split
  · exact ⟨Or.inr (Or.inl rfl), fun _ => this⟩
  · exact .of_closed rfl

end

/-! ## Arriving segments -/

/-- What `checkAck` says of SND.NXT when it lets a segment through. -/
def CheckSent (s : Socket) (repr : TcpRepr) : Prop :=
  repr.control = .rst ∨
  (s.state = .synSent ∨ s.state = .synReceived → repr.ackNumber.isSome → s.sndMax ≠ s.localSeqNo) ∧
  (s.state ≠ .listen → s.state ≠ .synSent → s.state ≠ .synReceived →
    ∀ a, repr.ackNumber = some a → sgt a s.sndMax = false)

theorem checkAck_sent {s : Socket} {cx : Context} {src dst : IPAddr} {repr : TcpRepr}
    (h : s.checkAck cx src dst repr = .ok ()) : CheckSent s repr := by
  unfold checkAck at h
  dsimp only at h
  repeat' split at h
  all_goals try simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at h
  all_goals unfold CheckSent
  all_goals simp_all [acksSyn]

/-- What `checkAck` must keep, if it ends processing. -/
def CheckEndsSent : Except Outcome Unit → Prop
  | .ok _ => True
  | .error o => SentOk o.1

theorem checkAck_endsSent {s : Socket} {cx : Context} {src dst : IPAddr} {repr : TcpRepr}
    (h : SentOk s) : CheckEndsSent (s.checkAck cx src dst repr) := by
  unfold checkAck
  dsimp only
  repeat' split
  all_goals simp only [CheckEndsSent, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
  all_goals first
    | trivial
    | exact h
    | exact challengeAckReply_sentOk h
    | exact leaveSynReceived_sentOk h ‹_›

/-- What `trimToWindow` must keep if it ends processing, and otherwise leaves of
the socket. -/
def TrimSent (s : Socket) (seq : SeqNum) : Except Outcome (Socket × ByteArray × Nat) → Prop
  | .ok (s', _, _) => s' = s ∨ s' = { s with localRxLastSeq := some seq }
  | .error o => SentOk o.1

theorem trimToWindow_sent {s : Socket} {cx : Context} {src dst : IPAddr} {repr : TcpRepr}
    (h : SentOk s) : TrimSent s repr.seqNumber (s.trimToWindow cx src dst repr) := by
  unfold trimToWindow
  dsimp only
  repeat' split
  all_goals simp only [TrimSent, throw, throwThe, MonadExceptOf.throw, pure, Except.pure, bind,
    Except.bind]
  all_goals first
    | exact Or.inl trivial
    | exact Or.inr trivial
    | exact h
    | exact challengeAckReply_sentOk h
    | exact ackReply_sentOk h
    | exact challengeAckReply_sentOk (h.congr rfl rfl rfl rfl)
    | exact ackReply_sentOk (h.congr rfl rfl rfl rfl)

/-- What `transition` must keep, with the ACK taken after it. -/
def TransSent (cx : Context) (repr : TcpRepr) (n : Nat) : Except Outcome Socket → Prop
  | .ok t => SentOk (t.takeAck cx repr n)
  | .error o => SentOk o.1

/-- What `takeAck` leaves of the send side, when it takes the ACK `a`. -/
theorem takeAck_sentOk {t : Socket} {cx : Context} {repr : TcpRepr} {n : Nat} {a : SeqNum}
    (ha : t.currentAck repr = some a)
    (h : t.state = .closed ∨ t.state = .listen ∨
      dist a t.sndMax ≤ t.txBuffer.len - n + unackedControl t.state)
    (hl : noData t.state = true → t.txBuffer.len - n = 0) : SentOk (t.takeAck cx repr n) := by
  unfold SentOk
  rw [takeAck_state, takeAck_len, takeAck_sndMax, (takeAck_some t cx repr n ha).1]
  exact ⟨h, hl⟩

/-- When it takes no ACK, `takeAck` leaves the send side alone. -/
theorem takeAck_sentOk_none {t : Socket} {cx : Context} {repr : TcpRepr}
    (ha : t.currentAck repr = none) (h : SentOk t) : SentOk (t.takeAck cx repr 0) := by
  unfold SentOk at h ⊢
  rw [takeAck_state, takeAck_len, takeAck_sndMax, (takeAck_none t cx repr 0 ha).1]
  exact h

/-- SND.NXT measured from an ACK between SND.UNA and it. -/
theorem dist_after_ack {u a m : SeqNum} (hm : dist u m < 2 ^ 31) (ha : dist u a < 2 ^ 31)
    (h : sgt a m = false) : dist u a ≤ dist u m ∧ dist a m = dist u m - dist u a := by
  have e₁ : dist a m = dist (u.add (dist u a)) (u.add (dist u m)) := by rw [add_dist, add_dist]
  have e₂ : dist m a = dist (u.add (dist u m)) (u.add (dist u a)) := by rw [add_dist, add_dist]
  rw [sgt_eq, e₂] at h
  rw [e₁]
  simp only [dist_add_add, decide_eq_false_iff_not] at h ⊢
  omega

theorem ackedBy_old_ofFin {s : Socket} {repr : TcpRepr} {a : SeqNum}
    (hsyn : (sentFlags s.state).1 = false) (h : repr.ackNumber = some a)
    (hd : 2 ^ 31 ≤ dist s.localSeqNo a) : (s.ackedBy repr).ofFin = false := by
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

theorem transition_sent {s : Socket} {cx : Context} {src dst : IPAddr} {repr : TcpRepr}
    {c : Control} (hL : s.txBuffer.len ≤ 2 ^ 30) (hb : SentOk s) (hc : CheckOk s repr)
    (hm : CheckSent s repr) (hrst : repr.control = .rst → c = .rst) :
    TransSent cx repr (s.ackedBy repr).len
      (s.transition cx src dst repr c (s.ackedBy repr).ofFin) := by
  by_cases hcr : c = .rst
  -- An RST never gets past `transition`.
  · subst hcr
    unfold transition
    split
    all_goals simp only [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    all_goals (repeat' split)
    all_goals (try simp only [TransSent])
    all_goals first | exact hb | exact .of_closed rfl | exact leaveSynReceived_sentOk hb ‹_› |
      contradiction
  have hrc : repr.control ≠ .rst := fun h => hcr (hrst h)
  replace hm := hm.resolve_left hrc
  by_cases hc₀ : s.state = .closed
  · cases c <;> first
      | contradiction
      | (simp only [transition, hc₀, TransSent, throw, throwThe, MonadExceptOf.throw]; exact hb)
  rcases hc with hr | ⟨hs, ha⟩ | ⟨hs, ha⟩ | ⟨hs, ha⟩ | ⟨hs₁, hs₂, hs₃, a, ha, hd | hd⟩
  · exact absurd hr hrc
  -- LISTEN: a SYN starts a connection with nothing sent.
  · have hz := hb.2 (by simp [hs, noData])
    rw [ackedBy_none ha]
    cases c
    all_goals simp only [transition, hs, TransSent, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw]
    all_goals first | exact hb | skip
    refine takeAck_sentOk_none (currentAck_none ha) ⟨Or.inr (Or.inr ?_), fun _ => ?_⟩
    · simp [dist_self]
    · simpa [takeSynOptions] using hz
  -- SYN-SENT: the peer's SYN, and our SYN ACKed with it or not.
  · have hz := hb.2 (by simp [hs, noData])
    have h1 : dist s.localSeqNo s.sndMax ≤ 1 := by
      simpa [hs, hz, unackedControl, sentFlags] using hb.1
    obtain ⟨hsm, hsu, -⟩ := takeMss_sndMax (s := s) (repr := repr)
    have h0 : (s.ackedBy repr).len = 0 := by
      rcases ha with ha | ha
      · exact ackedBy_none ha
      · exact (ackedBy_syn (by simp [hs, sentFlags]) (by simp [hs, sentFlags]) ha).1
    rw [h0]
    cases c
    all_goals simp only [transition, hs, TransSent, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw]
    all_goals first | exact hb | exact .of_closed rfl | skip
    rcases ha with ha | ha
    · refine takeAck_sentOk_none (currentAck_none ha) ⟨Or.inr (Or.inr ?_), fun _ => ?_⟩
      · simpa [takeSynOptions, ha, hsm, hsu, unackedControl, sentFlags] using Nat.le_add_left_of_le h1
      · simpa [takeSynOptions] using hz
    · have hne := hm.1 (Or.inl hs) (by simp [ha])
      have := dist_after_ack (a := s.localSeqNo.add 1) (u := s.localSeqNo) (m := s.sndMax)
        (by omega) (by simp [dist_self_add]) ?_
      · refine takeAck_sentOk (currentAck_some ha ?_) (Or.inr (Or.inr ?_)) ?_
        · simp [takeSynOptions, hsu, dist_self_add]
        · have h2 := this.2
          simp only [dist_self_add] at h2
          simp only [takeSynOptions, hsm]
          omega
        · simp [ha, noData]
      · have : 0 < dist s.localSeqNo s.sndMax := by
          rcases Nat.eq_zero_or_pos (dist s.localSeqNo s.sndMax) with h | h
          · exact absurd (dist_eq_zero.mp h).symm hne
          · exact h
        have e : s.sndMax = s.localSeqNo.add 1 := by
          rw [← add_dist s.localSeqNo s.sndMax, show dist s.localSeqNo s.sndMax = 1 by omega]
        simp [e, sgt_eq, dist_self]
  -- SYN-RECEIVED: the ACK of our SYN, which frees nothing.
  · have hz := hb.2 (by simp [hs, noData])
    have h1 : dist s.localSeqNo s.sndMax ≤ 1 := by
      simpa [hs, hz, unackedControl, sentFlags] using hb.1
    have hne := hm.1 (Or.inr hs) (by simp [ha])
    have e : s.sndMax = s.localSeqNo.add 1 := by
      rcases Nat.eq_zero_or_pos (dist s.localSeqNo s.sndMax) with h | h
      · exact absurd (dist_eq_zero.mp h).symm hne
      · rw [← add_dist s.localSeqNo s.sndMax, show dist s.localSeqNo s.sndMax = 1 by omega]
    obtain ⟨h0, hf0⟩ := ackedBy_syn (s := s) (by simp [hs, sentFlags]) (by simp [hs, sentFlags]) ha
    rw [h0, hf0]
    cases c
    all_goals simp only [transition, hs, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    all_goals simp only [TransSent]
    all_goals first | exact hb | contradiction | skip
    all_goals
      refine takeAck_sentOk (currentAck_some ha ?_) (Or.inr (Or.inr ?_)) ?_
      · simp [dist_self_add]
      · simp [e, dist_self]
      · simp [hz]
  -- Synchronized: the ACK is of something sent.
  · have hd' : dist s.localSeqNo a < 2 ^ 31 := by split at hd <;> omega
    obtain ⟨hn, hf⟩ := ackedBy_some (by revert hs₂ hs₃; cases s.state <;> simp [sentFlags]) hrc ha hd'
    have hgt := hm.2 hs₁ hs₂ hs₃ a ha
    have hb₀ := hb
    obtain ⟨hb₁, hb₂⟩ := hb
    replace hb₁ := (hb₁.resolve_left (fun h => by simp [h] at hc₀)).resolve_left hs₁
    generalize (s.ackedBy repr).len = n at hn ⊢
    generalize (s.ackedBy repr).ofFin = f at hf ⊢
    have ⟨hle, hsm⟩ := dist_after_ack (a := a) (u := s.localSeqNo) (m := s.sndMax)
      (by have : unackedControl s.state ≤ 1 := by cases s.state <;> decide
          omega) hd' hgt
    -- The ACK covers our FIN, and so everything, or data alone.
    have hcase : (f = true ∧ (sentFlags s.state).2 = true ∧
          s.txBuffer.len + 1 = dist s.localSeqNo a ∧ n = s.txBuffer.len) ∨
        (f = false ∧ n = dist s.localSeqNo a ∧ n ≤ s.txBuffer.len) := by
      cases hsf : (sentFlags s.state).2 <;>
        simp only [hsf, Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_true, ite_false,
          beq_iff_eq] at hn hf hd
      · exact Or.inr ⟨hf, hn, by omega⟩
      · by_cases he : s.txBuffer.len + 1 = dist s.localSeqNo a
        · exact Or.inl ⟨by simp [hf, he], rfl, he, by simp only [he, ite_true] at hn; omega⟩
        · exact Or.inr ⟨by simp [hf, he], by simpa only [he, ite_false] using hn,
            by simp only [he, ite_false] at hn; omega⟩
    clear hn hf hd
    cases hst : s.state
    all_goals first
      | exact absurd hst hs₁
      | exact absurd hst hs₂
      | exact absurd hst hs₃
      | exact absurd hst hc₀
      | skip
    all_goals
      simp only [hst, noData, unackedControl, sentFlags, Bool.false_eq_true, ite_true, ite_false,
        false_implies, true_implies, Nat.zero_add, Nat.add_zero] at hcase hb₁ hb₂
    all_goals
      rcases hcase with ⟨rfl, hc₁, hc₂, hc₃⟩ | ⟨rfl, hc₁, hc₂⟩
    all_goals first
      | exact absurd hc₁ (by decide)
      | skip
    all_goals cases c
    all_goals simp only [transition, hst, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
      Bool.false_eq_true, ite_true, ite_false]
    all_goals simp only [TransSent]
    all_goals first
      | exact hb₀
      | contradiction
      | (refine SentOk.of_closed ?_; simp only [takeAck_state]; done)
      | skip
    all_goals
      refine takeAck_sentOk (currentAck_some ha hd') (Or.inr (Or.inr ?_)) ?_
      · simp only [hst, unackedControl, sentFlags, Bool.false_eq_true, ite_true, ite_false]
        omega
      · simp only [hst, noData, Bool.false_eq_true, false_implies, true_implies]
        try omega
  -- Synchronized, with an ACK below SND.UNA: nothing of it is taken.
  · have hsyn : (sentFlags s.state).1 = false := by
      revert hs₂ hs₃; cases s.state <;> simp [sentFlags]
    rw [ackedBy_old hsyn ha hd, ackedBy_old_ofFin hsyn ha hd]
    have hb₀ := hb
    obtain ⟨hb₁, hb₂⟩ := hb
    cases hst : s.state
    all_goals first
      | exact absurd hst hs₁
      | exact absurd hst hs₂
      | exact absurd hst hs₃
      | skip
    all_goals
      simp only [hst, noData, unackedControl, sentFlags, Bool.false_eq_true, ite_true, ite_false,
        false_implies, true_implies, reduceCtorEq, false_or, Nat.zero_add, Nat.add_zero] at hb₁ hb₂
    all_goals cases c
    all_goals simp only [transition, hst, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
      Bool.false_eq_true, ite_false]
    all_goals simp only [TransSent]
    all_goals first
      | exact hb₀
      | contradiction
      | skip
    all_goals
      refine takeAck_sentOk_none (currentAck_old ha hd) ⟨Or.inr (Or.inr ?_), ?_⟩
      all_goals simp only [hst, noData, unackedControl, sentFlags, Bool.false_eq_true, ite_true,
        ite_false, false_implies, true_implies, Nat.zero_add, Nat.add_zero]
      all_goals first | exact hb₁ | exact hb₂

/-! ## `process` -/

theorem updateTimers_sentOk {s : Socket} {cx : Context} {repr : TcpRepr} {n : Nat} {all : Bool}
    (h : SentOk s) : SentOk (s.updateTimers cx repr n all) :=
  h.congr (by simp) updateTimers_sndMax.2.1 updateTimers_sndMax.1 (by simp)

theorem receive_sentOk {s : Socket} {cx : Context} {src dst : IPAddr} {repr : TcpRepr}
    {payload : ByteArray} {offset : Nat} (h : SentOk s) :
    SentOk (s.receive cx src dst repr payload offset).1 :=
  h.congr (by simp) receive_sndMax.2.1 receive_sndMax.1 (by simp)

theorem process_sentOk {s : Socket} {cx : Context} {src dst : IPAddr} {repr : TcpRepr}
    (hL : s.txBuffer.len ≤ 2 ^ 30) (h : SentOk s) :
    SentOk (s.process cx src dst repr).1 := by
  have hc := checkAck_endsSent (cx := cx) (src := src) (dst := dst) (repr := repr) h
  have hok : s.checkAck cx src dst repr = .ok () → CheckOk s repr ∧ CheckSent s repr :=
    fun h => ⟨checkAck_ok hL h, checkAck_sent h⟩
  have ht := trimToWindow_sent (cx := cx) (src := src) (dst := dst) (repr := repr) h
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
      have hkeep : SentOk s' ∧ (CheckOk s' repr ∧ CheckSent s' repr) ∧
          s'.txBuffer.len ≤ 2 ^ 30 := by
        rcases ht with rfl | rfl
        · exact ⟨h, hck, hL⟩
        · exact ⟨h.congr rfl rfl rfl rfl, hck, hL⟩
      clear ht hck hok
      obtain ⟨h', hck', hL'⟩ := hkeep
      have key : ∀ c T, (repr.control = .rst → c = .rst) →
          s'.transition cx src dst repr c (s'.ackedBy repr).ofFin = T →
          TransSent cx repr (s'.ackedBy repr).len T := by
        intro c T hr hT
        subst hT
        exact transition_sent hL' h' hck'.1 hck'.2 hr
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
      all_goals simp only [TransSent] at hk
      all_goals first
        | exact hk
        | exact receive_sentOk (updateTimers_sentOk hk)
        | exact challengeAckReply_sentOk (updateTimers_sentOk hk)
        | exact ackReply_sentOk (updateTimers_sentOk hk)

/-! ## Sending -/

/-- Where a segment `prepare` builds ends. An ACK alone ends at `ackSeq`, and
nothing with a length goes in FIN-WAIT-2 and TIME-WAIT but a keep-alive, which
ends there too. The RST of a closed connection is left out. -/
def EndsAtAck (p : Socket) (seq : SeqNum) (len : Nat) : Prop :=
  p.state = .closed ∨ seq.add len = p.ackSeq ∨
    (len ≠ 0 ∧ p.state ≠ .finWait2 ∧ p.state ≠ .timeWait)

theorem EndsAtAck.closed {p : Socket} {seq : SeqNum} {len : Nat}
    (h : p.state = .closed) : EndsAtAck p seq len := Or.inl h

/-- Text, or an ACK alone if there is none. -/
theorem EndsAtAck.text {p : Socket} {st : State} {q : SeqNum} {b : ByteArray}
    (h : p.state = st) (hs : st ≠ .finWait2 ∧ st ≠ .timeWait) :
    EndsAtAck p (if b.isEmpty = true then p.ackSeq else q) b.size := by
  subst h
  by_cases hb : b.size = 0
  · exact Or.inr (Or.inl (by simp [ByteArray.isEmpty, hb, SeqNum.add_zero]))
  · exact Or.inr (Or.inr ⟨hb, hs⟩)

/-- A segment with a SYN, a FIN or a keep-alive's octet. -/
theorem EndsAtAck.succ {p : Socket} {st : State} {q : SeqNum} {n : Nat}
    (h : p.state = st) (hs : st ≠ .finWait2 ∧ st ≠ .timeWait) (hn : n ≠ 0) :
    EndsAtAck p q n := by
  subst h
  exact Or.inr (Or.inr ⟨hn, hs⟩)

theorem add_pred_succ (a : SeqNum) : (a.sub 1).add 1 = a := by
  rw [sub_one, add_add, eq_add_dist a (a.add _), dist_self_add]
  exact SeqNum.add_zero _

theorem prepare_endsAtAck (s : Socket) (cx : Context) :
    ∀ sent, (s.prepare cx).2 = some sent → EndsAtAck (s.prepare cx).1
      sent.packet.segment.seqNumber sent.packet.segment.segmentLen := by
  generalize hr : s.prepare cx = r
  apply Id.of_run_eq_wp hr
  vcgen [prepare]
  all_goals ((try intro _ _); rename_i hsent; cases hsent)
  all_goals try (with_reducible exact EndsAtAck.closed ‹_›)
  all_goals simp +zetaDelta only [TcpRepr.segmentLen, Control.len, TcpRepr.isEmpty, ite_true,
    ite_false, Bool.false_eq_true, ByteArray.size_empty, Nat.zero_add, Nat.add_zero,
    beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.and_true]
  all_goals first
    | with_reducible exact EndsAtAck.text ‹_› (by decide)
    | with_reducible exact EndsAtAck.succ ‹_› (by decide) (Nat.succ_ne_zero _)
    | with_reducible exact EndsAtAck.succ ‹_› (by decide) (by decide)
    | exact Or.inr (Or.inl (SeqNum.add_zero _))
    | exact Or.inr (Or.inl (add_pred_succ _))

private theorem keepAlive_end {k o e b : Bool} {c : Control} {q a : SeqNum} {n : Nat}
    [Decidable ((b && (c == .none || c == .psh)) = true)]
    (h : (c == .none || c == .psh) = false ∨ n = 1) :
    (k && (b && (c == .none || c == .psh)) && o && e) = false ∨
      ((if (b && (c == .none || c == .psh)) = true then a else q).sub 1).add n = a := by
  by_cases hc : (b && (c == .none || c == .psh)) = true
  · rw [ite_eq_left hc]
    obtain rfl : n = 1 := h.resolve_left (by simp only [Bool.and_eq_true] at hc; simp [hc.2])
    exact Or.inr (add_pred_succ a)
  · exact Or.inl (by simp only [Bool.not_eq_true] at hc; simp [hc])

/-- A keep-alive's octet lies just before `ackSeq`. -/
theorem prepare_keepAlive_end (s : Socket) (cx : Context) :
    ∀ sent, (s.prepare cx).2 = some sent → sent.isKeepAlive = false ∨
      sent.packet.segment.seqNumber.add sent.packet.segment.segmentLen =
        (s.prepare cx).1.ackSeq := by
  generalize hr : s.prepare cx = r
  apply Id.of_run_eq_wp hr
  vcgen [prepare]
  all_goals ((try intro _ _); rename_i hsent; cases hsent)
  all_goals try (with_reducible exact Or.inl (Bool.eq_false_iff.mpr ‹_›))
  all_goals clear hr
  all_goals simp +zetaDelta only [TcpRepr.segmentLen, Control.len, TcpRepr.isEmpty]
  all_goals refine keepAlive_end ?_ <;> decide

/-- `prepare` closes the socket, or leaves its send side alone but for where
sending resumes. -/
theorem prepare_sendFrame (s : Socket) (cx : Context) :
    ((s.prepare cx).1.state = .closed ∨
      (s.prepare cx).1.state = s.state ∧ (s.prepare cx).1.tuple = s.tuple ∧
      (s.prepare cx).1.localSeqNo = s.localSeqNo ∧ (s.prepare cx).1.sndMax = s.sndMax ∧
      (s.prepare cx).1.txBuffer = s.txBuffer) ∧
    ((s.prepare cx).1.maxSndWnd = 0 ∨ (s.prepare cx).1.maxSndWnd = s.maxSndWnd) := by
  have hst := s.runTimers_state cx.now
  have hm := runTimers_sndMax (s := s) (now := cx.now)
  generalize hr : s.prepare cx = r
  apply Id.of_run_eq_wp hr
  vcgen [prepare]
  all_goals simp +zetaDelta only [Socket.reset, true_or, runTimers_tuple, runTimers_localSeqNo,
    runTimers_txBuffer, hm.1, hm.2, and_true, or_true]
  all_goals rcases hst with h | h <;> simp only [h, true_or, or_true]

theorem prepare_sentOk {s : Socket} {cx : Context} (h : SentOk s) : SentOk (s.prepare cx).1 := by
  rcases (s.prepare_sendFrame cx).1 with hc | ⟨hs, -, hu, hn, hl⟩
  · exact .of_closed hc
  · exact h.congr hs hu hn (by rw [hl])

/-- `ackSeq` is no further from SND.UNA than SND.NXT is. After a zero-window
probe it is where sending resumes, which is no further either. -/
theorem ackSeq_dist {s : Socket} (h : SentOk s) (hb : SendBound s) (ht : s.tuple ≠ none) :
    s.state = .closed ∨ s.state = .listen ∨
      dist s.localSeqNo s.ackSeq ≤ s.txBuffer.len + unackedControl s.state := by
  unfold ackSeq
  split
  · rename_i hp
    obtain ⟨h₁, h₂⟩ := h
    rcases h₁ with h₁ | h₁ | h₁
    · exact Or.inl h₁
    · exact Or.inr (Or.inl h₁)
    replace hb := hb.resolve_left ht
    simp only [probeOutstanding, Bool.and_eq_true, beq_iff_eq] at hp
    rw [hp.2, dist_self_add] at h₁
    cases hst : s.state <;> simp_all [unackedControl, controlAllowance, sentFlags,
      mayHaveSynInFlight, mayHaveFinSent, noData]
  · exact h.1

theorem dist_max_le {u a b : SeqNum} {n : Nat} (ha : dist u a ≤ n) (hb : dist u b ≤ n) :
    dist u (a.max b) ≤ n := by
  unfold SeqNum.max
  split <;> assumption

theorem dispatch_sentOk {s : Socket} {cx : Context} (hL : s.txBuffer.len ≤ 2 ^ 30)
    (hb : SendBound s) (h : SentOk s) : SentOk (s.dispatch cx).1 := by
  have hp := prepare_sentOk (cx := cx) h
  have hbp := prepare_sendBound (cx := cx) hb
  have he := prepare_segEnd s cx hL
  have ha := s.prepare_endsAtAck cx
  have hk := s.prepare_keepAlive_end cx
  have hf := (s.prepare_sendFrame cx).1
  have ht : s.tuple = none → (s.prepare cx).2 = none := by
    intro h; simp [prepare, h, Id.run, pure]
  unfold dispatch
  revert hp hbp he ha hk hf ht
  cases s.prepare cx with
  | mk p o =>
    intro hp hbp he ha hk hf ht
    cases o with
    | none => exact hp
    | some sent =>
      dsimp only at hp hbp he ha hk hf ht ⊢
      replace he := he sent rfl
      replace ha := ha sent rfl
      replace hk := hk sent rfl
      by_cases hc : p.state = .closed
      · exact .of_closed (by rw [afterSend_state, hc])
      obtain ⟨-, htp, -⟩ := hf.resolve_left hc
      have htp : p.tuple ≠ none := by
        rw [htp]
        exact fun h => nomatch ht h
      have hack := (ackSeq_dist hp hbp htp).resolve_left hc
      obtain ⟨hm, hu, -⟩ := p.afterSend_sndMax (cx := cx) (sent := sent)
      unfold SentOk at hp ⊢
      rw [afterSend_state, afterSend_txBuffer, hm, hu]
      refine ⟨Or.inr ?_, hp.2⟩
      by_cases hl : p.state = .listen
      · exact Or.inl hl
      right
      have hp₁ := (hp.1.resolve_left hc).resolve_left hl
      replace hack := hack.resolve_left hl
      refine dist_max_le hp₁ ?_
      unfold EndsInBound at he
      unfold EndsAtAck at ha
      generalize sent.packet.segment.seqNumber.add sent.packet.segment.segmentLen = e at he ha hk ⊢
      rcases ha with ha | ha | ⟨hn, hs₁, hs₂⟩
      · exact absurd ha hc
      · rw [ha]; exact hack
      rcases he with he | he | he | he
      · exact absurd he hc
      · rw [hk.resolve_left (by simp [he])]; exact hack
      · exact absurd he hn
      · have ha : controlAllowance p.state = unackedControl p.state := by
          revert hc hs₁ hs₂; cases p.state <;> simp [controlAllowance, unackedControl, sentFlags,
            mayHaveSynInFlight, mayHaveFinSent]
        rw [ha] at he
        have := hbp.resolve_left htp
        rw [ha] at this
        exact Nat.le_trans he (Nat.max_le.mpr ⟨this, Nat.le_refl _⟩)

/-! ## Nothing held before ESTABLISHED -/

/-- The states before ESTABLISHED, but for CLOSED. -/
def early : State → Bool
  | .listen | .synSent | .synReceived => true
  | _ => false

/-- What `queuesMatchState` says of the assembler. -/
def NoneHeld (s : Socket) : Prop := early s.state = true → s.assembler.contigs = []

theorem queuesMatchState_iff' (s : Socket) : s.queuesMatchState ↔
    (noData s.state = true → s.txBuffer.len = 0) ∧ NoneHeld s := by
  rw [queuesMatchState_iff]
  unfold NoneHeld early
  cases s.state <;> simp

theorem receive_empty (s : Socket) (cx : Context) (src dst : IPAddr) (repr : TcpRepr) (off : Nat) :
    s.receive cx src dst repr .empty off = (s, none) := rfl

theorem NoneHeld.of_late {s : Socket} (h : early s.state = false) : NoneHeld s := by
  intro h'; simp [h] at h'

theorem NoneHeld.congr {s t : Socket} (h : NoneHeld s) (hs : t.state = s.state)
    (ha : t.assembler = s.assembler) : NoneHeld t := by
  unfold NoneHeld at h ⊢
  rw [hs, ha]
  exact h

section
variable {s : Socket} {cx : Context} {src dst : IPAddr} {repr : TcpRepr}

theorem ackReply_noneHeld (h : NoneHeld s) : NoneHeld (s.ackReply cx src dst repr).1 :=
  h.congr rfl rfl

theorem challengeAckReply_noneHeld (h : NoneHeld s) :
    NoneHeld (s.challengeAckReply cx src dst repr).1 := by
  rw [challengeAckReply_fst]
  split
  · exact h
  · exact h.congr rfl rfl

theorem leaveSynReceived_noneHeld (h : NoneHeld s) (hs : s.state = .synReceived) :
    NoneHeld s.leaveSynReceived := by
  intro _
  rw [leaveSynReceived_assembler]
  exact h (by simp [hs, early])

end

theorem Ends.noneHeld {s t : Socket} {cx : Context} {src dst : IPAddr} {repr : TcpRepr}
    (he : Ends s cx src dst repr t) (h : NoneHeld s) : NoneHeld t := by
  cases he with
  | drop => exact h
  | challenge => exact challengeAckReply_noneHeld h
  | ack => exact h.congr rfl rfl
  | challengeTimeWait => exact challengeAckReply_noneHeld (h.congr rfl rfl)
  | ackTimeWait => exact h.congr rfl rfl
  | leave hs => exact leaveSynReceived_noneHeld h hs
  | closed => exact .of_late rfl

/-- Nothing is held when `transition` reaches a state before ESTABLISHED, and it
came from LISTEN or SYN-SENT. -/
theorem transition_noneHeld {s : Socket} {cx : Context} {src dst : IPAddr} {repr : TcpRepr}
    {c : Control} {f : Bool} (h : NoneHeld s) :
    ∀ t, s.transition cx src dst repr c f = .ok t → early t.state = true →
        t.assembler.contigs = [] ∧ (s.state = .listen ∨ s.state = .synSent) := by
  intro t ht he
  unfold transition at ht
  dsimp only at ht
  split at ht
  all_goals first
    | (cases ht; done)
    | cases ht
  all_goals first
    | exact absurd he (by rw [‹s.state = _›]; decide)
    | exact absurd he Bool.false_ne_true
    | (refine ⟨?_, by first | exact .inl ‹_› | exact .inr ‹_›⟩
       have := h (by rw [‹s.state = _›]; rfl)
       simpa [takeSynOptions, takeMss_assembler] using this)
    | (revert he; split
       · exact fun h => absurd h Bool.false_ne_true
       · rw [‹s.state = _›]; exact fun h => absurd h Bool.false_ne_true)

theorem process_noneHeld {s : Socket} {cx : Context} {src dst : IPAddr} {repr : TcpRepr}
    (h : NoneHeld s) : NoneHeld (s.process cx src dst repr).1 := by
  apply process_cases (fun o => NoneHeld o.1)
  · exact fun o ho => (checkAck_ends ho).noneHeld h
  · exact fun _ o ho => (trimToWindow_ends ho).noneHeld h
  · intro _ s' p off ho
    obtain ⟨⟨last, rfl⟩, hp⟩ := trimToWindow_ok ho
    replace h : NoneHeld { s with localRxLastSeq := last } := h
    have hst : ({ s with localRxLastSeq := last } : Socket).state = s.state := rfl
    clear ho
    generalize { s with localRxLastSeq := last } = s' at h hst ⊢
    rw [← hst] at hp
    split
    · rename_i hx
      exact (transition_ends hx).noneHeld h
    · rename_i t hx
      replace hx := transition_noneHeld h t hx
      have hu : NoneHeld ((t.takeAck cx repr (s'.ackedBy repr).len).updateTimers cx repr
          (s'.ackedBy repr).len (s'.ackedBy repr).all) := by
        intro he
        rw [updateTimers_assembler, takeAck_assembler]
        exact (hx (by simpa using he)).1
      dsimp only
      split
      · exact challengeAckReply_noneHeld hu
      split
      · exact ackReply_noneHeld hu
      · cases he : early t.state
        · exact .of_late (by simpa using he)
        · rw [hp (hx he).2, receive_empty]
          exact hu

theorem reset_noneHeld (s : Socket) : NoneHeld s.reset := by simp [NoneHeld, Socket.reset, early]

theorem prepare_noneHeld {s : Socket} {cx : Context} (h : NoneHeld s) :
    NoneHeld (s.prepare cx).1 := by
  have hst := s.runTimers_state cx.now
  have hr' : NoneHeld (s.runTimers cx.now) := by
    rcases hst with hs | hs
    · exact h.congr hs runTimers_assembler
    · intro he; simp [hs, early] at he
  generalize hr : s.prepare cx = r
  apply Id.of_run_eq_wp hr
  vcgen [prepare]
  all_goals first
    | exact h
    | exact hr'
    | exact reset_noneHeld _

theorem dispatch_noneHeld {s : Socket} {cx : Context} (h : NoneHeld s) :
    NoneHeld (s.dispatch cx).1 := by
  have := prepare_noneHeld (cx := cx) h
  unfold dispatch
  split
  · rename_i heq
    rw [heq] at this
    exact this.congr afterSend_state afterSend_assembler
  · rename_i heq
    rw [heq] at this
    exact this

/-! ## MAX.SND.WND -/

/-- A window a segment can carry, scaled by at most 14, is in range. -/
theorem scaled_le (w : UInt16) {k : Nat} (hk : k ≤ 14) : w.toNat <<< k ≤ 0xFFFF <<< 14 := by
  have := w.toNat_lt
  simp only [Nat.shiftLeft_eq]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) hk)

theorem takeAck_maxSndWnd_le {s : Socket} {cx : Context} {repr : TcpRepr} {n : Nat}
    (hw : repr.control ≠ .syn → s.remoteWinScale.all (· ≤ 14) = true)
    (h : s.maxSndWnd ≤ 0xFFFF <<< 14) : (s.takeAck cx repr n).maxSndWnd ≤ 0xFFFF <<< 14 := by
  rw [takeAck_maxSndWnd]
  split
  · refine Nat.max_le.mpr ⟨h, scaled_le _ ?_⟩
    split
    · exact Nat.zero_le _
    · rename_i hc
      have := hw (by simpa using hc)
      cases hs : s.remoteWinScale <;> simp_all [UInt8.le_iff_toNat_le]
  · exact h

theorem challengeAckReply_maxSndWnd {s : Socket} {cx : Context} {src dst : IPAddr}
    {repr : TcpRepr} : (s.challengeAckReply cx src dst repr).1.maxSndWnd = s.maxSndWnd := by
  rw [challengeAckReply_fst]
  split <;> rfl

theorem Ends.maxSndWnd {s t : Socket} {cx : Context} {src dst : IPAddr} {repr : TcpRepr}
    (he : Ends s cx src dst repr t) : t.maxSndWnd = s.maxSndWnd := by
  cases he with
  | challenge | challengeTimeWait => exact challengeAckReply_maxSndWnd
  | leave => exact leaveSynReceived_sndMax.2
  | _ => rfl

theorem transition_maxSndWnd {s t : Socket} {cx : Context} {src dst : IPAddr} {repr : TcpRepr}
    {c : Control} {f : Bool} (h : s.transition cx src dst repr c f = .ok t) :
    (t.maxSndWnd = 0 ∨ t.maxSndWnd = s.maxSndWnd) ∧
      (t.remoteWinScale = s.remoteWinScale ∨ t.remoteWinScale = repr.windowScale) := by
  unfold transition at h
  dsimp only at h
  split at h
  all_goals first
    | (cases h; done)
    | cases h
  all_goals (repeat' split)
  all_goals simp [takeSynOptions, (takeMss_sndMax (s := s) (repr := repr)).2.2]

theorem process_maxSndWnd {s : Socket} {cx : Context} {src dst : IPAddr} {repr : TcpRepr}
    (hr : repr.received) (hw : s.windowScalesInRange) (h : s.maxSndWndInRange) :
    (s.process cx src dst repr).1.maxSndWndInRange := by
  simp only [TcpRepr.received, windowScalesInRange, maxSndWndInRange, Bool.and_eq_true,
    decide_eq_true_eq] at hr hw h ⊢
  apply process_cases (fun o => o.1.maxSndWnd ≤ 0xFFFF <<< 14)
  · exact fun o ho => (checkAck_ends ho).maxSndWnd ▸ h
  · exact fun _ o ho => (trimToWindow_ends ho).maxSndWnd ▸ h
  · intro _ s' p off ho
    obtain ⟨⟨last, rfl⟩, -⟩ := trimToWindow_ok ho
    split
    · rename_i hx
      exact (transition_ends hx).maxSndWnd ▸ h
    · rename_i t hx
      obtain ⟨hm, hs⟩ := transition_maxSndWnd hx
      have := takeAck_maxSndWnd_le (s := t) (cx := cx) (repr := repr)
        (n := ({ s with localRxLastSeq := last }.ackedBy repr).len)
        (fun _ => by
          rcases hs with hs | hs <;> rw [hs]
          · exact hw.2
          · exact hr.1)
        (by
          rcases hm with hm | hm <;> rw [hm]
          · exact Nat.zero_le _
          · exact h)
      dsimp only
      split
      · rw [challengeAckReply_maxSndWnd, updateTimers_sndMax.2.2]; exact this
      split
      · rw [ackReply_fst, updateTimers_sndMax.2.2]; exact this
      · rw [receive_sndMax.2.2, updateTimers_sndMax.2.2]; exact this

/-! ## Every step -/

/-- Every step keeps SND.NXT within what is queued and our SYN or FIN, and
nothing queued to send in a state that can have no data. It takes a transmit
buffer of at most 2³⁰ bytes, well-formed buffers and `sendSequence`. -/
theorem Step.sentOk {s s' : Socket} (h : Step s s') (hcap : s.txBuffer.capacity ≤ 2 ^ 30)
    (hbuf : s.buffersWellFormed) (hs : s.sendSequence) (ho : SentOk s) : SentOk s' := by
  simp only [Socket.buffersWellFormed, Bool.and_eq_true] at hbuf
  have hL : s.txBuffer.len ≤ 2 ^ 30 :=
    Nat.le_trans (RingBuffer.len_le_capacity hbuf.2) hcap
  cases h with
  | process => exact process_sentOk hL ho
  | prepare => exact prepare_sentOk ho
  | dispatch => exact dispatch_sentOk hL ((sendSequence_iff hL).mp hs) ho
  | listen h =>
    obtain ⟨_, rfl⟩ := listen_ok h
    exact ⟨Or.inr (Or.inl rfl), fun _ => by simp [Socket.reset, RingBuffer.clear]⟩
  | connect h =>
    obtain ⟨_, rfl⟩ := connect_ok h
    exact ⟨Or.inr (Or.inr (by simp [dist_self])), fun _ => by simp [Socket.reset, RingBuffer.clear]⟩
  | sendSlice h =>
    rename_i data _
    have hst : noData s.state = false := by
      unfold Socket.sendSlice maySend at h
      cases hs : s.state <;> simp_all [noData]
    obtain ⟨_, _, rfl⟩ := sendSlice_ok h
    have := RingBuffer.len_enqueueSlice s.txBuffer data
    refine ⟨ho.1.imp id (Or.imp id fun h' => ?_), fun h' => ?_⟩
    · dsimp only at h' ⊢; omega
    · simp [hst] at h'
  | recv h => obtain ⟨_, rfl⟩ := recv_ok h; exact ho.congr rfl rfl rfl rfl
  | recvSlice h => rw [recvSlice_ok h]; exact ho.congr rfl rfl rfl rfl
  | reset => exact .of_closed rfl
  | close =>
    simp only [Socket.close]
    split
    all_goals first
      | exact ho
      | exact .of_closed rfl
      | exact ho.congr rfl rfl rfl rfl
      | (rename_i hst
         refine ⟨Or.inr (Or.inr ?_), nofun⟩
         have := ho.1
         simp only [hst, reduceCtorEq, false_or, unackedControl, sentFlags] at this ⊢
         simp only [ite_true, ite_false] at this ⊢
         omega)
  | abort => exact .of_closed rfl
  | setKeepAlive => simp only [Socket.setKeepAlive]; split <;> exact ho
  | setHopLimit => simp only [Socket.setHopLimit]; split <;> exact ho
  | setCongestionControl => rename_i c; cases c <;> exact ho
  | _ => exact ho

theorem Step.noneHeld {s s' : Socket} (h : Step s s') (ho : NoneHeld s) : NoneHeld s' := by
  cases h with
  | process => exact process_noneHeld ho
  | prepare => exact prepare_noneHeld ho
  | dispatch => exact dispatch_noneHeld ho
  | listen h => obtain ⟨_, rfl⟩ := listen_ok h; exact fun _ => rfl
  | connect h => obtain ⟨_, rfl⟩ := connect_ok h; exact fun _ => rfl
  | sendSlice h => obtain ⟨_, _, rfl⟩ := sendSlice_ok h; exact ho
  | recv h => obtain ⟨_, rfl⟩ := recv_ok h; exact ho
  | recvSlice h => rw [recvSlice_ok h]; exact ho
  | reset => exact reset_noneHeld s
  | close =>
    simp only [Socket.close]
    split <;> first | exact ho | exact NoneHeld.of_late rfl
  | abort => exact NoneHeld.of_late rfl
  | setKeepAlive => simp only [Socket.setKeepAlive]; split <;> exact ho
  | setHopLimit => simp only [Socket.setHopLimit]; split <;> exact ho
  | setCongestionControl => rename_i c; cases c <;> exact ho
  | _ => exact ho

/-- Every step keeps the highest sequence number sent within what is queued and
our SYN or FIN, on the assumptions of `Step.sentOk`. -/
theorem Step.sentFitsQueue {s s' : Socket} (h : Step s s')
    (hcap : s.txBuffer.capacity ≤ 2 ^ 30) (hbuf : s.buffersWellFormed) (hs : s.sendSequence)
    (hq : s.queuesMatchState) (hn : s.sentFitsQueue) : s'.sentFitsQueue :=
  (sentFitsQueue_iff s').mpr (h.sentOk hcap hbuf hs
    ⟨(sentFitsQueue_iff s).mp hn, ((queuesMatchState_iff' s).mp hq).1⟩).1

/-- Every step keeps nothing queued to send and nothing held out of order in the
states that can have none, on the assumptions of `Step.sentOk`. -/
theorem Step.queuesMatchState {s s' : Socket} (h : Step s s')
    (hcap : s.txBuffer.capacity ≤ 2 ^ 30) (hbuf : s.buffersWellFormed) (hs : s.sendSequence)
    (hn : s.sentFitsQueue) (hq : s.queuesMatchState) : s'.queuesMatchState :=
  have hq' := (queuesMatchState_iff' s).mp hq
  (queuesMatchState_iff' s').mpr
    ⟨(h.sentOk hcap hbuf hs ⟨(sentFitsQueue_iff s).mp hn, hq'.1⟩).2, h.noneHeld hq'.2⟩

/-- Every step keeps the largest window taken from the peer to one a segment can
carry, while the window scales are in range. -/
theorem Step.maxSndWndInRange {s s' : Socket} (h : Step s s') (hw : s.windowScalesInRange)
    (hm : s.maxSndWndInRange) : s'.maxSndWndInRange := by
  have hzero : ∀ t : Socket, t.maxSndWnd = 0 → t.maxSndWndInRange := by
    intro t ht; simp [Socket.maxSndWndInRange, ht]
  have hprep : ∀ cx, (s.prepare cx).1.maxSndWndInRange := by
    intro cx
    rcases (s.prepare_sendFrame cx).2 with h | h
    · exact hzero _ h
    · unfold Socket.maxSndWndInRange at hm ⊢; rw [h]; exact hm
  cases h with
  | process _ hr => exact process_maxSndWnd hr hw hm
  | prepare => exact hprep _
  | @dispatch _ cx =>
    have := hprep cx
    unfold Socket.dispatch
    split
    · rename_i heq
      rw [heq] at this
      unfold Socket.maxSndWndInRange at this ⊢
      rw [afterSend_sndMax.2.2]
      exact this
    · rename_i heq
      rw [heq] at this
      exact this
  | listen h => obtain ⟨_, rfl⟩ := listen_ok h; exact hzero _ rfl
  | connect h => obtain ⟨_, rfl⟩ := connect_ok h; exact hzero _ rfl
  | sendSlice h => obtain ⟨_, _, rfl⟩ := sendSlice_ok h; exact hm
  | recv h => obtain ⟨_, rfl⟩ := recv_ok h; exact hm
  | recvSlice h => rw [recvSlice_ok h]; exact hm
  | reset => exact hzero _ rfl
  | close => simp only [Socket.close]; split <;> exact hm
  | abort => exact hm
  | setKeepAlive => simp only [Socket.setKeepAlive]; split <;> exact hm
  | setHopLimit => simp only [Socket.setHopLimit]; split <;> exact hm
  | setCongestionControl => rename_i c; cases c <;> exact hm
  | _ => exact hm

theorem new_sentFitsQueue (rx tx : Nat) : (new rx tx).sentFitsQueue := rfl

theorem new_queuesMatchState (rx tx : Nat) : (new rx tx).queuesMatchState := rfl

theorem new_maxSndWndInRange (rx tx : Nat) : (new rx tx).maxSndWndInRange := rfl

end Smollet.TCP.Socket
