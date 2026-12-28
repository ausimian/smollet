import Smollet.Spec.Rfc9293

/-!
# SEGMENT ARRIVES, computed

As `Smollet.Spec.Calls` does for the user calls: the successors of §3.10.7, for
the proofs of `Smollet.TCP.Refinement.ArriveOpen` and
`Smollet.TCP.Refinement.ArriveConnected`.

- In LISTEN and SYN-SENT there is one lemma for each class of segments.
- In the other states the spec takes a segment through eight steps
  (`Tcb.arriveOther`). There is one lemma for each way through them, such as a
  segment the first step drops (`Tcb.mem_arriveOther_refused`), or one whose text
  is taken (`Tcb.mem_arriveOther_taken`).
- `step_transmit_owed` and `Tcb.mem_emitAck` send the reply.

A lemma that needs a relaxation is stated for any `rs` that holds it.
-/

namespace Smollet.Spec

open Tcb (contiguous sendMssOf)

variable {rs : List Relaxation} {t : Tcb} {now : Instant} {p : Packet} {iss : SeqNum}

/-! ## LISTEN (§3.10.7.2) -/

/-- A segment with no SYN, ACK or RST is dropped. -/
theorem step_arrive_listen_other (h : t.state = .listen) (hm : t.localSocket.matches p.dst = true)
    (hr : p.seg.rst = false) (ha : p.seg.ack = none) (hs : p.seg.syn = false) :
    Step rs t ⟨now, .arrive p iss⟩ t := by
  simp [Step, next, Tcb.arrive, Tcb.arriveListen, h, hm, hr, ha, hs]

/-- The TCB a SYN takes LISTEN to. -/
def Tcb.synInListen (rs : List Relaxation) (t : Tcb) (p : Packet) (iss : SeqNum) : Tcb :=
  { t with
    state := .synReceived, localSocket := { t.localSocket with addr := some p.dst.addr },
    remote := some p.src, irs := p.seg.seq, rcvNxt := p.seg.seq.add 1,
    iss, sndUna := iss, sndNxt := iss, synAcked := false, sndWnd := none,
    maxSndWnd := p.seg.wnd.toNat,
    sndMss := sendMssOf rs p.seg p.src.addr, peerScale := p.seg.scale }

theorem step_arrive_listen_syn (h : t.state = .listen) (hm : t.localSocket.matches p.dst = true)
    (hr : p.seg.rst = false) (ha : p.seg.ack = none) (hs : p.seg.syn = true) :
    Step rs t ⟨now, .arrive p iss⟩ (t.synInListen rs p iss) := by
  simp [Step, next, Tcb.arrive, Tcb.arriveListen, Tcb.synInListen, h, hm, hr, ha, hs]

/-! ## SYN-SENT (§3.10.7.3) -/

/-- Whether an ACK is one §3.10.7.3 resets: SEG.ACK =< ISS or SEG.ACK >
SND.NXT. -/
def Tcb.badAck (t : Tcb) (ack : SeqNum) : Bool := SeqNum.sle ack t.iss || SeqNum.slt t.sndNxt ack

/-- An RST with an unacceptable ACK is dropped. -/
theorem step_arrive_synSent_badRst {ack : SeqNum} (h : t.state = .synSent)
    (hm : t.receives p = true) (ha : p.seg.ack = some ack) (hb : t.badAck ack = true)
    (hr : p.seg.rst = true) : Step rs t ⟨now, .arrive p iss⟩ t := by
  simp only [Tcb.badAck] at hb
  simp [Step, next, Tcb.arrive, Tcb.arriveSynSent, h, hm, ha, hb, hr]

/-- Any other unacceptable ACK owes a reset. -/
theorem step_arrive_synSent_badAck {ack : SeqNum} (h : t.state = .synSent)
    (hm : t.receives p = true) (ha : p.seg.ack = some ack) (hb : t.badAck ack = true)
    (hr : p.seg.rst = false) : Step rs t ⟨now, .arrive p iss⟩ (t.owe (p.resetFor ack)) := by
  simp only [Tcb.badAck] at hb
  simp [Step, next, Tcb.arrive, Tcb.arriveSynSent, h, hm, ha, hb, hr]

/-- An RST with no ACK is dropped. -/
theorem step_arrive_synSent_rstNoAck (h : t.state = .synSent) (hm : t.receives p = true)
    (ha : p.seg.ack = none) (hr : p.seg.rst = true) : Step rs t ⟨now, .arrive p iss⟩ t := by
  simp [Step, next, Tcb.arrive, Tcb.arriveSynSent, h, hm, ha, hr]

/-- An RST that acknowledges our SYN deletes the TCB. -/
theorem step_arrive_synSent_rst {ack : SeqNum} (h : t.state = .synSent)
    (hm : t.receives p = true) (ha : p.seg.ack = some ack) (hb : t.badAck ack = false)
    (hr : p.seg.rst = true) : Step rs t ⟨now, .arrive p iss⟩ t.deleted := by
  simp only [Tcb.badAck] at hb
  simp [Step, next, Tcb.arrive, Tcb.arriveSynSent, h, hm, ha, hb, hr]

/-- A segment with neither SYN nor RST, and no unacceptable ACK, is dropped. -/
theorem step_arrive_synSent_other (h : t.state = .synSent) (hm : t.receives p = true)
    (hb : ∀ ack, p.seg.ack = some ack → t.badAck ack = false) (hr : p.seg.rst = false)
    (hs : p.seg.syn = false) : Step rs t ⟨now, .arrive p iss⟩ t := by
  cases ha : p.seg.ack with
  | none => simp [Step, next, Tcb.arrive, Tcb.arriveSynSent, h, hm, ha, hr, hs]
  | some ack =>
    have hb := hb ack ha
    simp only [Tcb.badAck] at hb
    simp [Step, next, Tcb.arrive, Tcb.arriveSynSent, h, hm, ha, hb, hr, hs]

/-- What a SYN sets in SYN-SENT, with its ACK or without. -/
def Tcb.synInSynSent (rs : List Relaxation) (t : Tcb) (p : Packet) : Tcb :=
  { t with irs := p.seg.seq, rcvNxt := p.seg.seq.add 1,
           sndMss := sendMssOf rs p.seg p.src.addr, peerScale := p.seg.scale }

/-- A bare SYN is a simultaneous open. Its text may be dropped. -/
theorem step_arrive_synSent_syn (h : t.state = .synSent) (hm : t.receives p = true)
    (ha : p.seg.ack = none) (hr : p.seg.rst = false) (hs : p.seg.syn = true) :
    Step rs t ⟨now, .arrive p iss⟩
      ({ t.synInSynSent rs p with state := .synReceived }.takeWindow p.seg.wnd.toNat p.seg.seq
        t.iss) := by
  simp only [Step, next, Tcb.arrive, Tcb.arriveSynSent, Tcb.synInSynSent, h, hm, ha, hr, hs]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split <;> simp

/-- Our SYN is acknowledged: ESTABLISHED. With nothing held at RCV.NXT, and by
`synAckTextDropped` (ADR 0020), nothing is received. -/
theorem step_arrive_synSent_synAck {ack : SeqNum} (hrs : rs.contains .synAckTextDropped = true)
    (h : t.state = .synSent) (hm : t.receives p = true) (ha : p.seg.ack = some ack)
    (hb : t.badAck ack = false) (hr : p.seg.rst = false) (hs : p.seg.syn = true)
    (hf : p.seg.fin = false) (hh : contiguous t.held = ([], t.held)) :
    Step rs t ⟨now, .arrive p iss⟩
      ({ t.synInSynSent rs p with
          state := .established, sndUna := ack, synAcked := true,
          sendQueue := t.sendQueue.drop (SeqNum.dist (t.iss.add 1) ack) }.takeWindow
        p.seg.wnd.toNat p.seg.seq ack) := by
  simp only [Tcb.badAck] at hb
  have hrs : .synAckTextDropped ∈ rs := by simpa using hrs
  simp [Step, next, Tcb.arrive, Tcb.arriveSynSent, Tcb.synInSynSent, h, hm, ha, hb, hr, hs, hrs,
    Tcb.andThen, Tcb.trim, Tcb.takeWindow, Tcb.processText, Tcb.processFin, State.takesText,
    Tcb.deliver, Tcb.overlays, Tcb.overlay, Tcb.overwrite, hh, hf, Tcb.Phase.tcb, SeqNum.add_zero,
    SeqNum.sle_refl, SeqNum.dist_self]

/-! ## SYN-RECEIVED and the synchronized states (§3.10.7.4)

The steps of `Tcb.arriveOther`, put together. A segment that is not an RST
leaves the TCB as it is up to the fifth step, so whichever step drops it, the
TCB is unchanged (`Tcb.mem_arriveOther_dropped`). -/

namespace Tcb

theorem mem_andThen_more {ps : List Phase} {f : Tcb → List Phase} {x : Phase}
    (h : .more t ∈ ps) (hx : x ∈ f t) : x ∈ andThen ps f :=
  List.mem_flatMap.mpr ⟨_, h, hx⟩

theorem mem_andThen_done {ps : List Phase} {f : Tcb → List Phase} (h : .done t ∈ ps) :
    .done t ∈ andThen ps f :=
  List.mem_flatMap.mpr ⟨_, h, List.mem_singleton.mpr rfl⟩

/-- Whether an ACK is one SYN-RECEIVED resets: SEG.ACK =< SND.UNA or SEG.ACK >
SND.NXT. -/
def badSynAck (t : Tcb) (ack : SeqNum) : Bool :=
  !(SeqNum.slt t.sndUna ack && !SeqNum.slt t.sndNxt ack)

/-- What the seventh and eighth steps read: the segment trimmed, with a FIN just
past the window taken to lie in it (ADR 0027). -/
def trimmed (rs : List Relaxation) (t : Tcb) (seg : Seg) : Trimmed :=
  if rs.contains .finPastWindow && t.finJustPast seg then { t.trim seg with fin := true }
  else t.trim seg

/-- SYN-RECEIVED resets a bad ACK before the first step
(`resetBadAckInSynReceived`, ADR 0019). -/
theorem arriveOther_reset {ack : SeqNum} (hrs : rs.contains .resetBadAckInSynReceived = true)
    (h : t.state = .synReceived) (ha : p.seg.ack = some ack) (hb : t.badSynAck ack = true)
    (hr : p.seg.rst = false) : t.arriveOther rs now p = [t.owe (p.resetFor ack)] := by
  unfold badSynAck at hb
  simp only [arriveOther, hrs, h, ha, hb, hr]
  rfl

/-- Any other segment goes through the steps in order. -/
theorem arriveOther_steps (h : t.state = .synReceived → p.seg.rst = false →
      ∀ ack, p.seg.ack = some ack → t.badSynAck ack = false) :
    t.arriveOther rs now p =
      (andThen (andThen (andThen (andThen (andThen (t.checkSeq rs now p.seg) (checkRst p.seg))
        (checkSyn p.seg)) (checkAck rs now p)) (processText (t.trimmed rs p.seg)))
        (processFin now (t.trimmed rs p.seg))).map fun ph => carryOutClose rs ph.tcb := by
  unfold badSynAck at h
  unfold arriveOther
  dsimp only
  rw [ite_eq_right]
  · rfl
  · intro hx
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hx
    obtain ⟨⟨⟨-, h1⟩, h2⟩, h3⟩ := hx
    split at h3
    · rename_i ack ha
      rw [h h1 h2 ack ha] at h3
      cases h3
    · cases h3

/-- A CLOSE is queued only in SYN-RECEIVED, so there is none to carry out. -/
theorem carryOutClose_of_none (h : t.closeQueued = false) : carryOutClose rs t = t := by
  simp [carryOutClose, h]

theorem carryOutClose_self (h : t.closeQueued = true → t.state = .synReceived) :
    carryOutClose rs t = t := by
  unfold carryOutClose
  split
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    rw [h hc.1]
  · rfl

/-- The first step drops a segment, or passes it on. -/
theorem checkSeq_self (rs : List Relaxation) (now : Instant) (t : Tcb) (seg : Seg) :
    .done t ∈ t.checkSeq rs now seg ∨ .more t ∈ t.checkSeq rs now seg := by
  simp only [checkSeq]
  repeat' split
  all_goals simp

/-- A segment with no RST that the fourth or fifth step drops, wherever it
lies. -/
theorem mem_arriveOther_dropped (hr : p.seg.rst = false)
    (hb : t.state = .synReceived → ∀ ack, p.seg.ack = some ack → t.badSynAck ack = false)
    (hc : t.closeQueued = true → t.state = .synReceived)
    (h : .done t ∈ checkSyn p.seg t ∨
      .more t ∈ checkSyn p.seg t ∧ .done t ∈ checkAck rs now p t) :
    t ∈ t.arriveOther rs now p := by
  rw [arriveOther_steps fun h1 _ => hb h1]
  refine List.mem_map.mpr ⟨.done t, ?_, carryOutClose_self hc⟩
  refine mem_andThen_done (mem_andThen_done ?_)
  rcases checkSeq_self rs now t p.seg with hq | hq
  · exact mem_andThen_done (mem_andThen_done (mem_andThen_done hq))
  · have h1 : .more t ∈ andThen (t.checkSeq rs now p.seg) (checkRst p.seg) :=
      mem_andThen_more hq (by simp [checkRst, hr])
    rcases h with h | ⟨h, h'⟩
    · exact mem_andThen_done (mem_andThen_more h1 h)
    · exact mem_andThen_more (mem_andThen_more h1 h) h'

/-- A segment the first step drops. -/
theorem mem_arriveOther_refused {t' : Tcb}
    (hb : t.state = .synReceived → p.seg.rst = false →
      ∀ ack, p.seg.ack = some ack → t.badSynAck ack = false)
    (hc : t'.closeQueued = true → t'.state = .synReceived)
    (h : .done t' ∈ t.checkSeq rs now p.seg) : t' ∈ t.arriveOther rs now p := by
  rw [arriveOther_steps hb]
  refine List.mem_map.mpr ⟨.done t', ?_, carryOutClose_self hc⟩
  exact mem_andThen_done (mem_andThen_done (mem_andThen_done (mem_andThen_done
    (mem_andThen_done h))))

/-- A segment that reaches the fifth step and is not a SYN or an RST. -/
theorem mem_arriveOther_acked {ph : Phase} {t' : Tcb}
    (hb : t.state = .synReceived → ∀ ack, p.seg.ack = some ack → t.badSynAck ack = false)
    (hr : p.seg.rst = false) (hs : p.seg.syn = false)
    (hq : .more t ∈ t.checkSeq rs now p.seg)
    (h : ph ∈ andThen (andThen (checkAck rs now p t) (processText (t.trimmed rs p.seg)))
      (processFin now (t.trimmed rs p.seg)))
    (hc : carryOutClose rs ph.tcb = t') : t' ∈ t.arriveOther rs now p := by
  rw [arriveOther_steps fun h1 _ => hb h1]
  refine List.mem_map.mpr ⟨ph, ?_, hc⟩
  simp only [andThen, List.mem_flatMap] at h ⊢
  obtain ⟨a, ⟨b, hb, hab⟩, ha⟩ := h
  refine ⟨a, ⟨b, ⟨.more t, ⟨.more t, ⟨.more t, hq, ?_⟩, ?_⟩, hb⟩, hab⟩, ha⟩
  · simp [checkRst, hr]
  · simp [checkSyn, hs]

/-! ### The ACK, in closed form -/

/-- Whether `ack` acknowledges our FIN. -/
def finAcked (t : Tcb) (ack : SeqNum) : Bool := t.state.finQueued && ack == t.dataEnd.add 1

/-- The TCB with what `ack` acknowledges taken off the send queue. -/
def advanced (t : Tcb) (ack : SeqNum) : Tcb :=
  if SeqNum.slt t.sndUna ack then
    { t with
      sndUna := ack
      sendQueue := t.sendQueue.drop (if t.finAcked ack then t.sendQueue.length
        else min t.sendQueue.length (SeqNum.dist t.dataStart ack))
      synAcked := true }
  else t

/-- Whether the segment's window is newer than the one held. -/
def windowNewer (t : Tcb) (seg : Seg) (ack : SeqNum) : Bool :=
  SeqNum.sle t.sndUna ack && (t.sndWnd.isNone || SeqNum.slt t.sndWl1 seg.seq ||
    (t.sndWl1 == seg.seq && SeqNum.sle t.sndWl2 ack))

/-- The TCB once ESTABLISHED's processing has taken the ACK and the window, but
for the state. -/
def afterAck (t : Tcb) (seg : Seg) (ack : SeqNum) : Tcb :=
  if t.windowNewer seg ack then (t.advanced ack).takeWindow (t.windowOffered seg) seg.seq ack
  else t.advanced ack

/-- What each state makes of an ACK that is taken. -/
def ackOutcome (rs : List Relaxation) (now : Instant) (finAcked : Bool) (t : Tcb) : Phase :=
  match t.state with
  | .finWait1 => .more (if finAcked then { t with state := .finWait2 } else t)
  | .closing =>
    if finAcked then .more { t with state := .timeWait, timeWaitFrom := now } else .done t
  | .lastAck => if finAcked then .done (t.deletedWith rs) else .more t
  | _ => .more t

theorem ackEstablished_eq {seg : Seg} {ack : SeqNum} (h : t.state ≠ .timeWait)
    (hn : SeqNum.slt t.sndNxt ack = false) :
    ackEstablished rs now seg t ack =
      [ackOutcome rs now (t.finAcked ack) (t.afterAck seg ack)] := by
  unfold ackEstablished
  rw [ite_eq_right (by simp [h]), ite_eq_right (by simp [hn])]
  change (match (t.afterAck seg ack).state with
    | .finWait1 => [Phase.more (if t.finAcked ack then
        { t.afterAck seg ack with state := .finWait2 } else t.afterAck seg ack)]
    | .closing => if t.finAcked ack then
        [Phase.more { t.afterAck seg ack with state := .timeWait, timeWaitFrom := now }]
        else [Phase.done (t.afterAck seg ack)]
    | .lastAck => if t.finAcked ack then [Phase.done ((t.afterAck seg ack).deletedWith rs)]
        else [Phase.more (t.afterAck seg ack)]
    | _ => [Phase.more (t.afterAck seg ack)]) = _
  unfold ackOutcome
  split <;> (try split) <;> rfl

/-- In the synchronized states but TIME-WAIT. -/
theorem mem_checkAck {ack : SeqNum} (ha : p.seg.ack = some ack) (h : t.state ≠ .timeWait)
    (hr : t.state ≠ .synReceived) (hn : SeqNum.slt t.sndNxt ack = false) :
    ackOutcome rs now (t.finAcked ack) (t.afterAck p.seg ack) ∈ checkAck rs now p t := by
  have : ackEstablished rs now p.seg t ack = _ := ackEstablished_eq h hn
  simp only [checkAck, ha]
  apply List.mem_append_right
  rw [this]
  exact List.mem_singleton.mpr rfl

/-- In SYN-RECEIVED an acceptable ACK enters ESTABLISHED, whose processing takes
the ACK too. By `closeAfterSynAcked` a CLOSE queued waits (ADR 0014). -/
theorem mem_checkAck_synReceived {ack : SeqNum} (hrs : rs.contains .closeAfterSynAcked = true)
    (ha : p.seg.ack = some ack) (h : t.state = .synReceived) (hb : t.badSynAck ack = false) :
    .more ((({ t with state := .established }.takeWindow
      ({ t with state := .established }.windowOffered p.seg) p.seg.seq ack)).afterAck p.seg ack) ∈
        checkAck rs now p t := by
  simp only [badSynAck, Bool.not_eq_eq_eq_not, Bool.not_false, Bool.and_eq_true] at hb
  simp only [checkAck, ha, h, hb, hrs]
  apply List.mem_append_right
  simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
    Bool.and_self]
  rw [ackEstablished_eq (by simp [takeWindow]) (by simpa [takeWindow] using hb.2)]
  refine List.mem_singleton.mpr ?_
  have : ∀ t : Tcb, t.state = .established → (t.afterAck p.seg ack).state = .established := by
    intro t ht
    unfold afterAck advanced
    split <;> split <;> exact ht
  unfold ackOutcome
  rw [this _ rfl]

/-! ### The text and the FIN -/

/-- The TCB once the peer's first FIN is taken: RCV.NXT is past it, and the state
is the one §3.10.7.4's eighth step enters. -/
def withFin (now : Instant) (t : Tcb) : Tcb :=
  let t := { t with rcvNxt := t.rcvNxt.add 1, rcvWnd := t.rcvWnd - 1 }
  match t.state with
  | .established => { t with state := .closeWait }
  | .finWait1 => { t with state := .closing }
  | .finWait2 => { t with state := .timeWait, timeWaitFrom := now }
  | _ => t

theorem processFin_taken {tr : Trimmed} (hf : tr.fin = true) (hn : tr.finSeq = t.rcvNxt)
    (hs : t.state.takesText = true) : .done (t.withFin now) ∈ processFin now tr t := by
  simp only [processFin, hf, hn, hs, withFin]
  cases ht : t.state <;> simp_all [State.takesText]

/-- With no FIN at RCV.NXT, or a second one, the TCB may stay as it is. -/
theorem processFin_self {tr : Trimmed}
    (h : tr.fin = false ∨ tr.finSeq ≠ t.rcvNxt ∨ t.state.takesText = false) :
    .done t ∈ processFin now tr t ∨ .more t ∈ processFin now tr t := by
  simp only [processFin]
  by_cases hf : (!tr.fin || tr.finSeq != t.rcvNxt) = true
  · simp [hf]
  · have ht : t.state.takesText = false := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, not_or, Bool.not_eq_false,
        Decidable.not_not] at hf
      simp_all
    simp only [hf, ht, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    split <;> simp

/-- A segment that is neither a SYN nor an RST, through all the steps: `t₁` once
the ACK is taken, `t₂` once the text is, and then the peer's FIN if `fin`. -/
theorem mem_arriveOther_taken {fin : Bool} {t₁ t₂ : Tcb}
    (hb : t.state = .synReceived → ∀ ack, p.seg.ack = some ack → t.badSynAck ack = false)
    (hr : p.seg.rst = false) (hs : p.seg.syn = false)
    (hq : .more t ∈ t.checkSeq rs now p.seg) (h1 : .more t₁ ∈ checkAck rs now p t)
    (h2 : .more t₂ ∈ processText (t.trimmed rs p.seg) t₁)
    (h3 : if fin then (t.trimmed rs p.seg).fin = true ∧ (t.trimmed rs p.seg).finSeq = t₂.rcvNxt ∧
        t₂.state.takesText = true
      else (t.trimmed rs p.seg).fin = false ∨ (t.trimmed rs p.seg).finSeq ≠ t₂.rcvNxt ∨
        t₂.state.takesText = false) :
    carryOutClose rs (if fin then t₂.withFin now else t₂) ∈ t.arriveOther rs now p := by
  have h12 := mem_andThen_more h1 h2
  cases fin with
  | true =>
    exact mem_arriveOther_acked hb hr hs hq
      (mem_andThen_more h12 (processFin_taken h3.1 h3.2.1 h3.2.2)) rfl
  | false =>
    rcases processFin_self (now := now) h3 with h | h <;>
      exact mem_arriveOther_acked hb hr hs hq (mem_andThen_more h12 h) rfl

/-- One the fifth step ends with. -/
theorem mem_arriveOther_ackDone {t' : Tcb}
    (hr : p.seg.rst = false) (hs : p.seg.syn = false) (hns : t.state ≠ .synReceived)
    (hq : .more t ∈ t.checkSeq rs now p.seg) (h1 : .done t' ∈ checkAck rs now p t)
    (hc : t'.closeQueued = false) : t' ∈ t.arriveOther rs now p :=
  mem_arriveOther_acked (fun h => absurd h hns) hr hs hq
    (mem_andThen_done (mem_andThen_done h1)) (carryOutClose_of_none hc)

/-! ### The segments that end processing early -/

theorem resetConnection_closeQueued {t' : Tcb} (h : t' ∈ t.resetConnection) :
    t'.closeQueued = false := by
  unfold resetConnection at h
  dsimp only at h
  split at h <;> split at h <;> (try split at h) <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;>
    (first | (rcases h with rfl | rfl) | subst h) <;> rfl

/-- A valid RST resets the connection. Elsewhere in the window than RCV.NXT the
spec allows RFC 793's check as well as RFC 5961's. -/
theorem mem_arriveOther_rst {t' : Tcb} (hr : p.seg.rst = true) (hv : t.rstValid p.seg = true)
    (h : t' ∈ t.resetConnection) : t' ∈ t.arriveOther rs now p := by
  rw [arriveOther_steps (by simp [hr])]
  refine List.mem_map.mpr ⟨.done t', ?_, carryOutClose_of_none (resetConnection_closeQueued h)⟩
  refine mem_andThen_done (mem_andThen_done (mem_andThen_done (mem_andThen_done ?_)))
  have h1 : .more t ∈ t.checkSeq rs now p.seg := by simp [checkSeq, hr, hv]
  refine mem_andThen_more h1 ?_
  simp only [checkRst, hr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split <;> simp [h]

/-- An RST that is not valid is dropped. -/
theorem mem_arriveOther_badRst (hr : p.seg.rst = true) (hv : t.rstValid p.seg = false)
    (hc : t.closeQueued = true → t.state = .synReceived) : t ∈ t.arriveOther rs now p :=
  mem_arriveOther_refused (by simp [hr]) hc (by simp [checkSeq, hr, hv])

/-- After a passive OPEN a SYN in the window ends SYN-RECEIVED. -/
theorem mem_arriveOther_synReset {t' : Tcb} {l : LocalSocket} (h : t.state = .synReceived)
    (ho : t.origin = .passive l) (hr : p.seg.rst = false) (hs : p.seg.syn = true)
    (hb : ∀ ack, p.seg.ack = some ack → t.badSynAck ack = false) (hw : t.rcvWnd ≠ 0)
    (hin : t.inWindow p.seg.seq = true) (hm : t' ∈ t.resetConnection) :
    t' ∈ t.arriveOther rs now p := by
  rw [arriveOther_steps fun _ _ => hb]
  refine List.mem_map.mpr ⟨.done t', ?_, carryOutClose_of_none (resetConnection_closeQueued hm)⟩
  refine mem_andThen_done (mem_andThen_done (mem_andThen_done ?_))
  have hlen : p.seg.len ≠ 0 := by simp [Seg.len, hs]
  have h1 : .more t ∈ t.checkSeq rs now p.seg := by
    simp [checkSeq, hr, acceptable, hlen, hw, hin]
  have h2 : .more t ∈ checkRst p.seg t := by simp [checkRst, hr]
  refine mem_andThen_more (mem_andThen_more h1 h2) ?_
  simp [checkSyn, hs, h, ho, hin, hm]

/-- An ACK too far below SND.UNA, or of something not yet sent, may be
discarded. -/
theorem mem_checkAck_refused {ack : SeqNum} (ha : p.seg.ack = some ack) (hT : t.state ≠ .timeWait)
    (hr : t.state ≠ .synReceived)
    (h : SeqNum.slt ack (t.sndUna.sub t.maxSndWnd) = true ∨ SeqNum.slt t.sndNxt ack = true) :
    .done t ∈ checkAck rs now p t := by
  simp only [checkAck, ha]
  rcases h with h | h
  · simp [h]
  · apply List.mem_append_right
    simp [ackEstablished, hT, h]

/-- In TIME-WAIT a segment that is not an RST may always leave the TCB as it
is. -/
theorem mem_arriveOther_timeWait (h : t.state = .timeWait) (hc : t.closeQueued = false)
    (hr : p.seg.rst = false) : t ∈ t.arriveOther rs now p := by
  have hno : t.state = .synReceived → ∀ ack, p.seg.ack = some ack → t.badSynAck ack = false := by
    simp [h]
  cases hs : p.seg.syn with
  | true => exact mem_arriveOther_dropped hr hno (by simp [hc]) (.inl (by simp [checkSyn, hs, h]))
  | false =>
    cases ha : p.seg.ack with
    | none =>
      exact mem_arriveOther_dropped hr hno (by simp [hc])
        (.inr ⟨by simp [checkSyn, hs], by simp [checkAck, ha]⟩)
    | some ack =>
      rcases checkSeq_self rs now t p.seg with hq | hq
      · exact mem_arriveOther_refused (by simp [h]) (by simp [hc]) hq
      · have h1 : .more t ∈ checkAck rs now p t := by
          simp [checkAck, ha, h, ackEstablished]
        have h2 : .more t ∈ processText (t.trimmed rs p.seg) t := by
          simp [processText, h, State.takesText]
        have h3 : .done t ∈ processFin now (t.trimmed rs p.seg) t ∨
            .more t ∈ processFin now (t.trimmed rs p.seg) t := by
          simp only [processFin, h]
          repeat' split
          all_goals simp_all [State.takesText]
        rcases h3 with h3 | h3 <;>
          exact mem_arriveOther_acked hno hr hs hq
            (mem_andThen_more (mem_andThen_more h1 h2) h3) (carryOutClose_of_none hc)

/-- The peer's FIN at RCV.NXT in TIME-WAIT may restart the timer. -/
theorem mem_arriveOther_timeWait_fin {ack : SeqNum} (h : t.state = .timeWait)
    (hc : t.closeQueued = false) (hr : p.seg.rst = false) (hs : p.seg.syn = false)
    (ha : p.seg.ack = some ack) (hq : .more t ∈ t.checkSeq rs now p.seg)
    (hf : (t.trimmed rs p.seg).fin = true) (hn : (t.trimmed rs p.seg).finSeq = t.rcvNxt) :
    { t with timeWaitFrom := now } ∈ t.arriveOther rs now p := by
  have h1 : .more t ∈ checkAck rs now p t := by
    simp [checkAck, ha, h, ackEstablished]
  have h2 : .more t ∈ processText (t.trimmed rs p.seg) t := by
    simp [processText, h, State.takesText]
  have h3 : .done { t with timeWaitFrom := now } ∈ processFin now (t.trimmed rs p.seg) t := by
    simp [processFin, h, hf, hn, State.takesText]
  exact mem_arriveOther_acked (by simp [h]) hr hs hq
    (mem_andThen_more (mem_andThen_more h1 h2) h3) (carryOutClose_of_none hc)

end Tcb

/-! ## Sending a segment owed -/

/-- A segment just owed may be sent, whatever else was owed. -/
theorem step_transmit_owed {q : Packet} (hp : p.pays q = true) :
    ∃ owed, Step rs (t.owe q) ⟨now, .transmit p⟩ { t with owed } := by
  have hf : ((t.owe q).owed.find? p.pays).isSome = true := by
    simp [Tcb.owe, List.find?_append, hp]
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hf
  refine ⟨(t.owe q).owed.erase r, ?_⟩
  simp only [Step, next, Tcb.transmit, hr]
  exact List.mem_append_left _ (by simp [Tcb.owe])

/-- An ACK with nothing else in it may go at SND.NXT, or before a zero-window
probe's octet by `ackBeforeProbe` (ADR 0026). -/
theorem Tcb.mem_emitAck {seg : Seg} {t' : Tcb} (ha : seg.ack = some t.rcvNxt)
    (hm : seg.mss = none) (hw : seg.wscale = none) (hx : seg.text = []) (hf : seg.fin = false)
    (hq : seg.seq = t.sndNxt ∨ rs.contains .ackBeforeProbe = true ∧ t.state.synchronized = true ∧
      t.sndWnd = some 0 ∧ t.sndNxt = t.sndUna.add 1 ∧ seg.seq = t.sndUna ∧ t.synAcked = true)
    (hadv : t.advertise (seg.wnd.toNat <<< t.rcvShift) (2 ^ t.rcvShift) = some t') :
    t' ∈ t.emitAck rs seg := by
  simp only [Tcb.emitAck, ha, hm, hw, hx, hf, bne_self_eq_false, Option.isSome_none, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero]
  rcases hq with hq | ⟨h1, h2, h3, h4, h5, h6⟩
  · simp only [hq, Nat.lt_irrefl, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      hadv]
    simp
  · have hd : t.dataStart = t.sndUna := by simp [Tcb.dataStart, h6]
    have h0 : ¬ SeqNum.dist t.sndUna (t.sndUna.add 1) < 0 := Nat.not_lt_zero _
    simp only [h1, h2, h3, h4, h5, hd, SeqNum.dist_self, h0, decide_false, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, hadv]
    simp

end Smollet.Spec
