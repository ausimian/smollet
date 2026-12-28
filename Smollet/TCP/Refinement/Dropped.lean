import Smollet.TCP.Refinement.Taken

/-!
# Segments that stop early

A SYN, and any other segment `checkAck` refuses, ends processing early. None of its
text is taken, nor its FIN. `CheckFails` lists the ways, and
`simulates_checkFails` shows that the spec allows each. An RST and a segment
outside the window end early too, and are in
`Smollet.TCP.Refinement.ArriveConnected`.

The engine checks the ACK before the sequence number, and the spec the sequence
number first. A segment that fails both is answered by the first check to fail,
so the spec must allow the answer of either. It does: its first step may drop a
segment outside the window, and a challenge ACK is a segment it allows at any
time.
-/

namespace Smollet.TCP.Socket

open Smollet.Storage Smollet.Wire
open Smollet.Spec (kept Steps Tcb)
open Std.Net (IPAddr)

variable {s tr : Socket} {t : Tcb} {cx : Context} {src dst : IPAddr} {repr : TcpRepr}

/-! ## Labels -/

/-- What `arriveOther` reaches, as a step of the spec. -/
theorem step_arrive {t' : Tcb} (h : Linked s t) (hs : s.synReceived = true)
    (hm : t.receives (.ofRepr src dst repr) = true)
    (hmem : t' ∈ t.arriveOther kept cx.now (.ofRepr src dst repr)) :
    Spec.Step kept t (label cx.now (.arrive (.ofRepr src dst repr) cx.isn)) t' := by
  have h1 := h.state
  simp only [Spec.Step, Spec.next, label, Tcb.arrive]
  cases hq : s.state <;> simp_all [State.toSpec, synReceived]

/-- `t` takes the segments the socket accepts. -/
theorem Linked.receives (h : Linked s t) (hs : s.synReceived = true) (htp : s.tuple.isSome = true)
    (ha : s.accepts src dst repr = true) : t.receives (.ofRepr src dst repr) = true := by
  obtain ⟨hc, hl, -⟩ := ne_of_synReceived hs
  obtain ⟨tp, htp⟩ := Option.isSome_iff_exists.mp htp
  obtain ⟨h1, h2⟩ := h.endpoints hc
  simp only [accepts, htp, Bool.and_eq_true, beq_iff_eq] at ha
  obtain ⟨-, ⟨⟨h3, h4⟩, h5⟩, h6⟩ := ha
  simp only [hl, ite_false, htp, Option.map_some] at h2
  simp only [Socket.localSocket, htp] at h1
  simp [Tcb.receives, Tcb.localEndpoint, h1, h2, Endpoint.toSpec, Spec.Packet.ofRepr, h3, h4,
    h5, h6]

/-- `badSynAck` is `acksSyn`, as SND.NXT is the ISS or the ISS + 1. -/
theorem badSynAck_eq (h : RelatedParts s t) (hs : s.state = .synReceived) (a : SeqNum) :
    t.badSynAck a = !s.acksSyn a := by
  obtain ⟨hn, hx⟩ := h.sndNxt (by simp [hs]) (by simp [hs])
  have hu := h.sndUna (by simp [hs]) (by simp [hs])
  have hx : s.sndMax = s.localSeqNo ∨ s.sndMax = s.localSeqNo.add 1 := by
    simpa [Socket.synAcked, hs] using hx
  have e := SeqNum.add_dist s.localSeqNo a
  have hd := SeqNum.dist_lt s.localSeqNo a
  generalize SeqNum.dist s.localSeqNo a = d at e hd
  subst e
  have h1 : ((s.localSeqNo.add d == s.localSeqNo.add 1) = true) ↔ d = 1 := by
    rw [SeqNum.beq_eq, decide_eq_true_eq, SeqNum.dist_add_add]; omega
  have h2 : ((s.localSeqNo.add 1 != s.localSeqNo) = true) := by
    rw [bne_iff_ne, ne_eq, ← SeqNum.dist_eq_zero, SeqNum.dist_add_self]; omega
  unfold Tcb.badSynAck acksSyn
  congr 1
  rw [Bool.eq_iff_iff, hn, hu]
  rcases hx with hx | hx <;> rw [hx] <;>
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, h1, h2,
      SeqNum.slt_iff_dist, SeqNum.dist_self_add, SeqNum.dist_add_add, bne_self_eq_false,
      Bool.false_eq_true, and_false, and_true, iff_false] <;> omega

/-! ## The segments `checkAck` refuses -/

/-- How `checkAck` ends processing, for a segment that is not an RST. -/
inductive CheckFails (s : Socket) (cx : Context) (src dst : IPAddr) (repr : TcpRepr) :
    Outcome → Prop
  | noAck : repr.control ≠ .syn → repr.ackNumber = none → CheckFails s cx src dst repr (s, none)
  /-- A SYN while our SYN,ACK, or an ACK, is still to go. -/
  | pending : s.state = .synReceived → repr.control = .syn → repr.ackNumber = none →
      (s.sndMax == s.localSeqNo || s.ackToTransmit) = true → CheckFails s cx src dst repr (s, none)
  | badAck {a : SeqNum} : s.state = .synReceived → repr.ackNumber = some a → s.acksSyn a = false →
      CheckFails s cx src dst repr (s, some (rstReply src dst repr))
  | restart : s.state = .synReceived → repr.control = .syn →
      (∀ a, repr.ackNumber = some a → s.acksSyn a = true) → s.listenEndpoint.port ≠ 0 →
      s.startsInWindow repr = true → CheckFails s cx src dst repr (s.leaveSynReceived, none)
  | syn : repr.control = .syn → (s.state = .synReceived →
        (∀ a, repr.ackNumber = some a → s.acksSyn a = true) ∧ s.sndMax ≠ s.localSeqNo ∧
          (s.listenEndpoint.port = 0 ∨ s.startsInWindow repr = false)) →
      CheckFails s cx src dst repr (s.challengeAckReply cx src dst repr)
  | ack {a : SeqNum} : s.state ≠ .synReceived → repr.control ≠ .syn → repr.ackNumber = some a →
      (SeqNum.slt a (s.localSeqNo.sub s.maxSndWnd) = true ∨
        SeqNum.sgt a (s.localSeqNo.add (s.txBuffer.len +
          if (sentFlags s.state).2 then 1 else 0)) = true ∨ SeqNum.sgt a s.sndMax = true) →
      CheckFails s cx src dst repr (s.challengeAckReply cx src dst repr)

theorem checkAck_fails {o : Outcome} (h : s.checkAck cx src dst repr = .error o)
    (hs : s.synReceived = true) (hrst : repr.control ≠ .rst) : CheckFails s cx src dst repr o := by
  obtain ⟨hc, hl, hss⟩ := ne_of_synReceived hs
  by_cases hsy : repr.control = .syn
  · by_cases hsr : s.state = .synReceived
    · simp only [checkAck, hsr, hsy] at h
      by_cases h1 : repr.ackNumber.any (!s.acksSyn ·) = true
      · rw [ite_eq_left h1] at h
        obtain ⟨a, ha, hb⟩ := Option.any_eq_true_iff_get .. |>.mp h1 |> fun ⟨x, y⟩ =>
          (⟨_, (Option.some_get x).symm, y⟩ : ∃ a, repr.ackNumber = some a ∧ (!s.acksSyn a) = true)
        cases h
        exact .badAck hsr ha (by simpa using hb)
      · have hgood : ∀ a, repr.ackNumber = some a → s.acksSyn a = true := by
          intro a ha; simpa [ha] using h1
        rw [ite_eq_right h1] at h
        by_cases h2 : (repr.ackNumber.isNone && (s.sndMax == s.localSeqNo || s.ackToTransmit)) = true
        · rw [ite_eq_left h2] at h
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h2
          cases h
          exact .pending hsr hsy h2.1 h2.2
        · rw [ite_eq_right h2] at h
          have hgone : s.sndMax ≠ s.localSeqNo := by
            intro he
            cases ha : repr.ackNumber with
            | none => simp [ha, he] at h2
            | some a => simpa [acksSyn, he] using hgood a ha
          by_cases h3 : (s.listenEndpoint.port != 0 && s.startsInWindow repr) = true
          · rw [ite_eq_left h3] at h
            simp only [Bool.and_eq_true, bne_iff_ne] at h3
            cases h
            exact .restart hsr hsy hgood h3.1 h3.2
          · rw [ite_eq_right h3] at h
            cases h
            refine .syn hsy fun _ => ⟨hgood, hgone, ?_⟩
            by_cases hp : s.listenEndpoint.port = 0
            · exact .inl hp
            · right; simpa [hp] using h3
    · have : s.challengeAckReply cx src dst repr = o := by
        cases hq : s.state <;> simp_all [checkAck, synReceived] <;> exact Except.error.inj h
      rw [← this]
      exact .syn hsy fun hq => absurd hq hsr
  · cases ha : repr.ackNumber with
    | none =>
      have : (s, none) = o := by
        cases hq : s.state <;> cases hk : repr.control <;>
          simp_all [checkAck, synReceived] <;> exact Except.error.inj h
      rw [← this]
      exact .noAck hsy ha
    | some a =>
      by_cases hsr : s.state = .synReceived
      · have : s.acksSyn a = false ∧ (s, some (rstReply src dst repr)) = o := by
          cases hk : repr.control <;> cases hb : s.acksSyn a <;>
            simp_all [checkAck, synReceived] <;>
            first | exact Except.error.inj h | cases h
        rw [← this.2]
        exact .badAck hsr ha this.1
      · have hf : (sentFlags s.state).1 = false := by
          cases hq : s.state <;> simp_all [sentFlags]
        have h' : (if SeqNum.slt a (s.localSeqNo.sub s.maxSndWnd) then
              Except.error (s.challengeAckReply cx src dst repr)
            else if SeqNum.sgt a (s.localSeqNo.add (s.txBuffer.len +
                if (sentFlags s.state).2 then 1 else 0)) then
              .error (s.challengeAckReply cx src dst repr)
            else if SeqNum.sgt a s.sndMax then .error (s.challengeAckReply cx src dst repr)
            else .ok ()) = (.error o : Except Outcome Unit) := by
          cases hq : s.state <;> cases hk : repr.control <;>
            simp_all [checkAck, synReceived, sentFlags] <;> exact h
        split at h'
        · rename_i hx; cases h'; exact .ack hsr hsy ha (.inl hx)
        by_cases hx : SeqNum.sgt a (s.localSeqNo.add (s.txBuffer.len +
            if (sentFlags s.state).2 then 1 else 0)) = true
        · rw [ite_eq_left hx] at h'; cases h'; exact .ack hsr hsy ha (.inr (.inl hx))
        rw [ite_eq_right hx] at h'
        split at h'
        · rename_i hx; cases h'; exact .ack hsr hsy ha (.inr (.inr hx))
        · cases h'

/-- A state that stays, with nothing sent. -/
theorem simulates_drop {s' : Socket} {t' : Tcb} (h : RelatedParts s t) (hs : s.synReceived = true)
    (hm : t.receives (.ofRepr src dst repr) = true) (h' : RelatedParts s' t')
    (hmem : t' ∈ t.arriveOther kept cx.now (.ofRepr src dst repr)) :
    Simulates t (processLabels cx src dst repr none) s' :=
  .of_step h' (step_arrive h.toLinked hs hm hmem)

/-- What SYN-RECEIVED leaves when a valid RST, or a SYN after a passive open,
ends it. -/
theorem leaveSynReceived_related (h : RelatedParts s t) (hs : s.state = .synReceived)
    (hi : s.leaveSynReceived.invariants.all (·.2) = true) :
    ∃ t', t' ∈ t.resetConnection ∧ RelatedParts s.leaveSynReceived t' := by
  have hc : s.state ≠ .closed := by simp [hs]
  have hts : t.state = .synReceived := by rw [h.state, hs]; rfl
  have hq := (h.closeQueued hc).1
  have ho := h.origin (by simp [hs])
  have h0 : s.rxBuffer.len = 0 := h.receivedEarly (by simp [hs])
  have hrx : s.rxBuffer.contents.bytes = [] := (RingBuffer.contents_eq_nil h.rxWellFormed).mpr h0
  have hrn : t.received = [] := h.received.trans hrx
  by_cases hp : (s.listenEndpoint.port != 0 && !s.closeQueued) = true
  · have he : s.leaveSynReceived = { s with tuple := none, state := .listen } := by
      simp only [leaveSynReceived, hp, ↓reduceIte]
    rw [he] at hi ⊢
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    have hqm := (queuesMatchState_iff s).mp (by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h15, -⟩ := invariants_iff.mp h.invariants
      exact h15)
    refine ⟨Tcb.listening s.listenEndpoint.toSpec t.owed, ?_, { toLinked := ?_, invariants := hi }⟩
    · simp [Tcb.resetConnection, hts, ho, Socket.origin, hp.1, hq, hp.2]
    · have htx : s.txBuffer.contents.bytes = [] :=
        (RingBuffer.contents_eq_nil h.txWellFormed).mpr (hqm.1 (by simp [hs, noData]))
      have hh : s.heldOctets = [] := heldOctets_of_empty (hqm.2 (by simp [hs]))
      constructor <;> simp_all [Tcb.listening, State.toSpec, Socket.localSocket, Socket.origin,
        synReceived, Socket.synAcked, abortReset, heldOctets]
  · have he : s.leaveSynReceived =
        { s with state := .closed, tuple := none, closeQueued := false } := by
      simp only [leaveSynReceived, hp, Bool.false_eq_true, ↓reduceIte]
    rw [he] at hi ⊢
    refine ⟨t.deleted, ?_, relatedParts_closed rfl rfl rfl hrx.symm (by simp [abortReset]) hi⟩
    by_cases hp0 : s.listenEndpoint.port = 0
    · simp [Tcb.resetConnection, hts, ho, Socket.origin, hp0]
    · have : s.closeQueued = true := by simpa [hp0] using hp
      simp [Tcb.resetConnection, hts, ho, Socket.origin, hp0, hq, this]

/-- The engine's test of where a segment starts is the spec's. -/
theorem startsInWindow_eq (h : WindowLinked s t) :
    s.startsInWindow repr = (t.rcvWnd != 0 && t.inWindow repr.seqNumber) := by
  have hsm := h.small
  have e : SeqNum.sle s.rcvNxt (s.rcvNxt.add s.room) = true := SeqNum.sle_add _ (by omega)
  have ed : (s.rcvNxt.add s.room).diff s.rcvNxt = s.room := by
    simp only [SeqNum.diff, SeqNum.dist_self_add]; omega
  simp only [startsInWindow, receiveWindow_eq, e, ed, Bool.true_and, SeqNum.inWindow]
  by_cases h0 : t.rcvWnd = 0
  · have : s.room = 0 := by rw [← h.size]; exact h0
    simp [h0, this]
  · rw [Tcb.inWindow_iff h0 (by rw [h.size]; exact hsm), h.start, h.size]
    have : s.room ≠ 0 := by rw [← h.size]; exact h0
    simp [this]

/-- The engine and the spec take the same RSTs. -/
theorem rstValid_eq (h : WindowLinked s t) :
    t.rstValid (Spec.Seg.ofRepr repr) = s.rstValid repr := by
  simp only [Tcb.rstValid, rstValid, receiveWindow_eq, startsInWindow_eq h, h.start,
    Spec.Seg.ofRepr]

/-- The spec's first step may drop a SYN at an empty window. -/
theorem syn_refused (h : t.rcvWnd = 0) (hsyn : repr.control = .syn) :
    .done t ∈ t.checkSeq kept cx.now (Spec.Seg.ofRepr repr) := by
  have h1 : (Spec.Seg.ofRepr repr).syn = true := by simp [Spec.Seg.ofRepr, hsyn]
  have h2 : (Spec.Seg.ofRepr repr).rst = false := by simp [Spec.Seg.ofRepr, hsyn]
  have h3 : ((Spec.Seg.ofRepr repr).len == 0) = false := by simp [Spec.Seg.len, h1]
  have h4 : t.acceptable (Spec.Seg.ofRepr repr) = false := by simp [Tcb.acceptable, h3, h]
  simp only [Tcb.checkSeq, h2, h4, Bool.false_eq_true, ↓reduceIte]
  by_cases hT : (t.state == .timeWait) = true <;> simp only [hT, ↓reduceIte] <;> split <;> simp

/-- An ACK too high for the engine is too high for the spec, or so far on that it
is one of long ago. -/
theorem SendLinked.beyond (h : SendLinked s) {a : SeqNum}
    (ha : SeqNum.slt a (s.localSeqNo.sub s.maxSndWnd) = true ∨
        SeqNum.sgt a (s.localSeqNo.add (s.txBuffer.len +
          if (sentFlags s.state).2 then 1 else 0)) = true ∨ SeqNum.sgt a s.sndMax = true) :
    SeqNum.slt a (s.localSeqNo.sub s.maxSndWnd) = true ∨ SeqNum.slt s.sndMax a = true := by
  obtain ⟨hm, hq, hw⟩ := h
  rcases ha with ha | ha
  · exact .inl ha
  have hd := SeqNum.dist_lt s.localSeqNo a
  have e := SeqNum.add_dist s.localSeqNo a
  have e' := SeqNum.add_dist s.localSeqNo s.sndMax
  generalize SeqNum.dist s.localSeqNo a = d at *
  generalize SeqNum.dist s.localSeqNo s.sndMax = m at *
  subst e
  rw [← e'] at ha ⊢
  have hw : s.maxSndWnd ≤ 2 ^ 30 - 2 ^ 14 := Nat.le_trans hw (by decide)
  have hl : (s.txBuffer.len + if (sentFlags s.state).2 then 1 else 0) ≤ 2 ^ 30 + 1 := by
    split <;> omega
  generalize (s.txBuffer.len + if (sentFlags s.state).2 then 1 else 0) = l at *
  rw [SeqNum.sub_eq _ (by omega)]
  simp only [SeqNum.sgt_eq, SeqNum.slt_iff_dist, SeqNum.dist_add_add, decide_eq_true_eq] at ha ⊢
  omega

/-- Every segment `checkAck` refuses. -/
theorem simulates_checkFails (h : RelatedParts s t) (hcap : s.txBuffer.capacity ≤ 2 ^ 30)
    (hs : s.synReceived = true) (hm : t.receives (.ofRepr src dst repr) = true)
    (hrst : repr.control ≠ .rst) {o : Outcome} (hf : CheckFails s cx src dst repr o)
    (hi : o.1.invariants.all (·.2) = true) :
    Simulates t (processLabels cx src dst repr o.2) o.1 := by
  obtain ⟨hc, hl, hss⟩ := ne_of_synReceived hs
  have hW := h.windowLinked hs
  have hr : (Spec.Packet.ofRepr src dst repr).seg.rst = false := by
    simp [Spec.Packet.ofRepr, Spec.Seg.ofRepr, hrst]
  have hq : t.closeQueued = true → t.state = .synReceived := by
    obtain ⟨h1, h2⟩ := h.closeQueued hc
    intro h3; rw [h.state, h2 (h1 ▸ h3)]; rfl
  have htsr : t.state = .synReceived → s.state = .synReceived := by
    rw [h.state]; cases s.state <;> simp [State.toSpec]
  have hpass : s.listenEndpoint.port ≠ 0 → PassiveOk s := fun _ => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h16, -⟩ := invariants_iff.mp h.invariants
    exact (passiveOpenAcked_iff s).mp h16
  -- The spec's fourth step drops a SYN, unless it ends SYN-RECEIVED.
  have synDone : repr.control = .syn → (s.state = .synReceived →
      s.listenEndpoint.port = 0 ∨ t.inWindow repr.seqNumber = false) →
      .done t ∈ Tcb.checkSyn (Spec.Packet.ofRepr src dst repr).seg t := by
    intro hsyn hx
    have h1 : (Spec.Packet.ofRepr src dst repr).seg.syn = true := by
      simp [Spec.Packet.ofRepr, Spec.Seg.ofRepr, hsyn]
    simp only [Tcb.checkSyn, h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i l h2 h3
      have hsr := htsr h2
      have ho := h.origin (by simp [hsr])
      rcases hx hsr with h4 | h4
      · simp [h3, Socket.origin, h4] at ho
      · have : t.inWindow (Spec.Packet.ofRepr src dst repr).seg.seq = false := h4
        simp [this]
    · simp
  cases hf with
  | noAck hsyn ha =>
    refine simulates_drop h hs hm h (Tcb.mem_arriveOther_dropped hr ?_ hq (.inr ⟨?_, ?_⟩))
    · intro _ a ha'; simp [Spec.Packet.ofRepr, Spec.Seg.ofRepr, ha] at ha'
    · simp [Tcb.checkSyn, Spec.Packet.ofRepr, Spec.Seg.ofRepr, hsyn]
    · simp [Tcb.checkAck, Spec.Packet.ofRepr, Spec.Seg.ofRepr, ha]
  | pending hsr hsyn ha hp =>
    have hb : t.state = .synReceived → ∀ a, (Spec.Packet.ofRepr src dst repr).seg.ack = some a →
        t.badSynAck a = false := by
      intro _ a ha'; simp [Spec.Packet.ofRepr, Spec.Seg.ofRepr, ha] at ha'
    by_cases h0 : s.listenEndpoint.port = 0
    · exact simulates_drop h hs hm h
        (Tcb.mem_arriveOther_dropped hr hb hq (.inl (synDone hsyn fun _ => .inl h0)))
    · -- After a passive open the window is empty until our SYN goes, and once it
      -- has no ACK is owed.
      have h1 := ((hpass h0).resolve_left h0).2 hsr
      have h2 : s.remoteLastAck = none := by
        by_cases hg : s.sndMax = s.localSeqNo
        · simpa [hg] using h1
        · rw [ite_eq_right hg] at h1
          simp [hg, ackToTransmit, h1, rcvNxt, SeqNum.slt_irrefl] at hp
      have h3 : t.rcvWnd = 0 := by rw [hW.size]; exact room_none h2
      exact simulates_drop h hs hm h
        (Tcb.mem_arriveOther_refused (fun h1 _ => hb h1) hq (syn_refused h3 hsyn))
  | @badAck a hsr ha hb =>
    obtain ⟨owed, ho⟩ := Spec.step_transmit_owed (rs := kept) (t := t) (now := cx.now)
      (p := (rstReply src dst repr).toSpec) (q := (Spec.Packet.ofRepr src dst repr).resetFor a)
      (by rw [rstReply_toSpec ha]; simp [Spec.Packet.pays])
    refine ⟨{ t with owed }, refines_iff.mpr (h.owedAny hc owed), ?_⟩
    refine .cons (step_arrive h.toLinked hs hm ?_) (.single ho)
    rw [Tcb.arriveOther_reset (ack := a) (by decide) (by rw [h.state, hsr]; rfl) ha
      (by rw [badSynAck_eq h hsr, hb]; rfl) hr]
    exact List.mem_singleton.mpr rfl
  | restart hsr hsyn hgood hp hw =>
    obtain ⟨t', h1, h2⟩ := leaveSynReceived_related h hsr hi
    rw [startsInWindow_eq hW, Bool.and_eq_true, bne_iff_ne] at hw
    refine simulates_drop h hs hm h2 (Tcb.mem_arriveOther_synReset
      (l := s.listenEndpoint.toSpec) (by rw [h.state, hsr]; rfl)
      (by rw [h.origin (by simp [hsr])]; simp [Socket.origin, hp]) hr
      (by simp [Spec.Packet.ofRepr, Spec.Seg.ofRepr, hsyn]) ?_ hw.1 hw.2 h1)
    intro a ha
    rw [badSynAck_eq h hsr, hgood a ha]; rfl
  | syn hsyn hx =>
    refine simulates_challengeAckReply h.toLinked hs h.roomOk (fun hq => (hx hq).2.1) hm
      (step_arrive h.toLinked hs hm ?_) hi
    have hb : t.state = .synReceived → ∀ a, (Spec.Packet.ofRepr src dst repr).seg.ack = some a →
        t.badSynAck a = false := by
      intro h1 a ha
      rw [badSynAck_eq h (htsr h1), (hx (htsr h1)).1 a ha]; rfl
    by_cases h0 : t.rcvWnd = 0
    · exact Tcb.mem_arriveOther_refused (fun h1 _ => hb h1) hq (syn_refused h0 hsyn)
    · refine Tcb.mem_arriveOther_dropped hr hb hq (.inl (synDone hsyn fun hsr => ?_))
      refine (hx hsr).2.2.imp_right fun h1 => ?_
      rw [startsInWindow_eq hW] at h1
      simpa [h0] using h1
  | @ack a hsr hsyn ha hx =>
    refine simulates_challengeAckReply h.toLinked hs h.roomOk (fun hq => absurd hq hsr) hm
      (step_arrive h.toLinked hs hm ?_) hi
    by_cases hT : s.state = .timeWait
    · exact Tcb.mem_arriveOther_timeWait (by rw [h.state, hT]; rfl)
        (by rw [(h.closeQueued hc).1]
            cases hq' : s.closeQueued with
            | false => rfl
            | true => exact absurd ((h.closeQueued hc).2 hq') hsr) hr
    · refine Tcb.mem_arriveOther_dropped hr (fun h1 => absurd (htsr h1) hsr) hq (.inr ⟨?_, ?_⟩)
      · simp [Tcb.checkSyn, Spec.Packet.ofRepr, Spec.Seg.ofRepr, hsyn]
      · refine Tcb.mem_checkAck_refused (ack := a) ha ?_ (mt htsr hsr) ?_
        · rw [h.state]; cases hq' : s.state <;> simp_all [State.toSpec]
        · rw [h.sndUna hc hl, h.maxSndWnd hc hl, (h.sndNxt hc hl).1]
          exact (h.sendLinked hcap hs (synAcked_of hs hsr)).beyond hx

end Smollet.TCP.Socket
