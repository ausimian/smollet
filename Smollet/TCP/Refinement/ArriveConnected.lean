import Smollet.TCP.Refinement.Dropped

/-!
# SEGMENT ARRIVES in SYN-RECEIVED and the synchronized states refines the spec

`refines_process_synReceived` covers §3.10.7.4, and `refines_process` puts it
together with LISTEN and SYN-SENT (`Smollet.TCP.Refinement.ArriveOpen`).

`process` runs in phases, and the socket between two of them need not keep the
invariants. So the relation is built once, for the socket at the end:

- A segment `checkAck` refuses, or an RST, changes little
  (`Smollet.TCP.Refinement.Dropped`, `simulates_rst`).
- So does one outside the window (`simulates_refusal`).
- For any other, `transition` says where the state goes (`nextState`). The final
  socket is then related to the TCB read from it (`tcbFrom`), which the spec's
  steps reach (`delivered_mem`).

As in the other proofs, that a reply owed is sent is not proved: the spec is about
safety alone.
-/

namespace Smollet.TCP.Socket

open Smollet.Storage Smollet.Wire
open Smollet.Spec (kept Steps Tcb)
open Std.Net (IPAddr)

variable {s tr : Socket} {t : Tcb} {cx : Context} {src dst : IPAddr} {repr : TcpRepr}
  {payload : ByteArray} {offset : Nat}

/-! ## The ACK -/

/-- The socket `transition` leaves has the send side of the TCB. -/
theorem Moved.sendSide {fin : Bool} (ht : Moved s tr repr fin) (h : SendSide s t)
    (hs : s.state ≠ .synReceived) : SendSide tr t := by
  have hw := ht.window
  rw [ite_eq_right hs] at hw
  exact ⟨h.synAcked, by rw [h.sndUna, ht.localSeqNo], by rw [h.sendQueue, ht.txBuffer],
    by rw [h.sndWnd, ht.remoteWinLen], by rw [h.sndWl1, hw.1], by rw [h.sndWl2, hw.2],
    by rw [h.maxSndWnd, ht.maxSndWnd], by rw [h.scale, ht.same.remoteWinScale]⟩

theorem Moved.queue {fin : Bool} (ht : Moved s tr repr fin) {a : SeqNum}
    (hn : SeqNum.dist s.localSeqNo a ≤ 2 ^ 30 + 1 ∧
        (s.ackedBy repr).len = min s.txBuffer.len (SeqNum.dist s.localSeqNo a) ∨
      2 ^ 31 < SeqNum.dist s.localSeqNo a ∧ (s.ackedBy repr).len = 0) :
    SeqNum.dist tr.localSeqNo a ≤ 2 ^ 30 + 1 ∧
        (s.ackedBy repr).len = min tr.txBuffer.len (SeqNum.dist tr.localSeqNo a) ∨
      2 ^ 31 < SeqNum.dist tr.localSeqNo a ∧ (s.ackedBy repr).len = 0 := by
  rw [ht.localSeqNo, ht.txBuffer]; exact hn

/-- Once synchronized, but for TIME-WAIT, the spec takes the ACK as the engine
does. -/
theorem ack_mem (h : RelatedParts s t) (hcap : s.txBuffer.capacity ≤ 2 ^ 30)
    (hs : s.synReceived = true) (hsr : s.state ≠ .synReceived) (hT : s.state ≠ .timeWait)
    (hrst : repr.control ≠ .rst) (hck : s.checkAck cx src dst repr = .ok ()) {fin : Bool}
    (ht : Moved s tr repr fin) (all : Bool) :
    Tcb.ackOutcome kept cx.now (s.ackedBy repr).ofFin
      (withSendSide t (tr.acked cx repr (s.ackedBy repr).len all)) ∈
        Tcb.checkAck kept cx.now (.ofRepr src dst repr) t := by
  obtain ⟨hc, hl, hss⟩ := ne_of_synReceived hs
  have hsa := synAcked_of hs hsr
  obtain ⟨hsyn, a, ha, b1, b2⟩ := checkAck_connected hck hs hsa hrst
  have hsl := h.sendLinked hcap hs hsa
  have hb := hsl.ack b1 b2
  have hfl : (sentFlags s.state).1 = false := by cases hq : s.state <;> simp_all [sentFlags]
  obtain ⟨hof, hnum⟩ := hsl.acked hfl hrst ha hb
  have hside := h.sendSide hs hsa
  have haf := afterAck_eq (cx := cx) (all := all) (ht.sendSide hside hsr)
    (by rw [ht.txBuffer]; exact h.txWellFormed) (by rw [ht.txBuffer]; exact hsl.queue) hsyn ha
    (ht.queue hnum)
  have hfin : t.finAcked a = (s.ackedBy repr).ofFin := by
    have hq := hsl.queue
    have h1 : t.state.finQueued = (sentFlags s.state).2 := by
      rw [h.state]; cases s.state <;> rfl
    have h2 : t.dataEnd = s.localSeqNo.add s.txBuffer.len := by
      simp [Tcb.dataEnd, Tcb.dataStart, hside.synAcked, hside.sndUna, hside.sendQueue,
        RingBuffer.length_contents h.txWellFormed]
    rw [Bool.eq_iff_iff, hof]
    simp only [Tcb.finAcked, h1, h2, Bool.and_eq_true, beq_iff_eq, SeqNum.add_add]
    refine and_congr_right fun _ => ⟨fun he => ?_, fun he => ?_⟩
    · rw [he, SeqNum.dist_self_add]; omega
    · rw [← he, SeqNum.add_dist]
  have hnxt : SeqNum.slt t.sndNxt a = false := by
    rw [(h.sndNxt hc hl).1]; exact hsl.not_beyond b1 b2
  have := Tcb.mem_checkAck (rs := kept) (now := cx.now) (p := .ofRepr src dst repr) (t := t) ha
    (by rw [h.state]; cases hq : s.state <;> simp_all [State.toSpec])
    (by rw [h.state]; cases hq : s.state <;> simp_all [State.toSpec]) hnxt
  rw [hfin] at this
  exact haf ▸ this

/-- In SYN-RECEIVED the ACK of our SYN enters ESTABLISHED, with the segment's
window. -/
theorem ack_mem_synReceived (h : RelatedParts s t) (hs : s.state = .synReceived)
    (hrst : repr.control ≠ .rst) (hck : s.checkAck cx src dst repr = .ok ()) {fin : Bool}
    (ht : Moved s tr repr fin) (all : Bool) :
    .more { withSendSide t (tr.acked cx repr (s.ackedBy repr).len all) with
        state := .established } ∈ Tcb.checkAck kept cx.now (.ofRepr src dst repr) t := by
  have hc : s.state ≠ .closed := by simp [hs]
  have hl : s.state ≠ .listen := by simp [hs]
  obtain ⟨hsyn, ha, hgone⟩ := checkAck_synReceived hck hs hrst
  have hbad : t.badSynAck (s.localSeqNo.add 1) = false := by
    rw [badSynAck_eq h hs]
    simp [acksSyn, hgone]
  have hm := Tcb.mem_checkAck_synReceived (rs := kept) (now := cx.now)
    (p := .ofRepr src dst repr) (by decide) ha (by rw [h.state, hs]; rfl) hbad
  refine Eq.mp (congrArg (· ∈ _) (congrArg _ ?_)) hm
  have h0 : (s.ackedBy repr).len = 0 :=
    (ackedBy_syn (by simp [hs, sentFlags]) (by simp [hs, sentFlags]) ha).1
  have htx : s.txBuffer.len = 0 := by
    have := (queuesMatchState_iff s).mp (by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h15, -⟩ := invariants_iff.mp h.invariants
      exact h15)
    exact this.1 (by simp [hs, noData])
  have hq : t.sendQueue = [] := by
    rw [h.sendQueue hc, RingBuffer.contents_eq_nil h.txWellFormed]; exact htx
  have hsa : t.synAcked = false := by rw [h.synAcked hc hl]; simp [Socket.synAcked, hs]
  have hu := h.sndUna hc hl
  have hw := ht.window
  rw [ite_eq_left hs] at hw
  have hcur : tr.currentAck repr = some (s.localSeqNo.add 1) :=
    currentAck_some ha (by rw [ht.localSeqNo, SeqNum.dist_self_add]; decide)
  have hsyn' : (repr.control == .syn) = false := by simp [hsyn]
  have hle : SeqNum.sle s.localSeqNo (s.localSeqNo.add 1) = true := SeqNum.sle_add _ (by decide)
  have hlt : SeqNum.slt s.localSeqNo (s.localSeqNo.add 1) = true :=
    SeqNum.slt_add _ (by decide) (by decide)
  have hfresh : tr.windowFresh repr = true := by
    simp only [windowFresh, hsyn', hcur, hw.1, hw.2, hle]
    simp
  obtain ⟨u1, -⟩ := updateTimers_sending (s := tr.takeAck cx repr 0) (cx := cx) (repr := repr) 0 all
  obtain ⟨w1, w2, w3, -⟩ := updateTimers_window (tr.takeAck cx repr 0) cx repr 0 all
  obtain ⟨v1, v2, v3⟩ := takeAck_window tr cx repr 0
  have w4 := (updateTimers_sndMax (s := tr.takeAck cx repr 0) (cx := cx) (repr := repr) (n := 0)
    (all := all)).2.2
  have hsh := (h.shifts (by simp [synReceived, hs]) fun _ => hgone).1
  have hoff : t.windowOffered (Spec.Seg.ofRepr repr) =
      repr.windowLen.toNat <<< (s.remoteWinScale.getD 0).toNat := by
    simp [Tcb.windowOffered, Spec.Seg.ofRepr, hsyn', hsh]
  have hoff' : ∀ t' : Tcb, t'.peerScale = t.peerScale → t'.ourScale = t.ourScale →
      t'.windowOffered (Spec.Packet.ofRepr src dst repr).seg =
        repr.windowLen.toNat <<< (s.remoteWinScale.getD 0).toNat := by
    intro t' h1 h2
    rw [← hoff]; simp only [Tcb.windowOffered, Tcb.sndShift, h1, h2]; rfl
  have hseq : (Spec.Packet.ofRepr src dst repr).seg.seq = repr.seqNumber := rfl
  have hempty : tr.txBuffer.contents.bytes = [] := by
    rw [ht.txBuffer, RingBuffer.contents_eq_nil h.txWellFormed]; exact htx
  simp only [withSendSide, acked, h0, u1, w1, w2, w3, w4, v1, v2, v3, updateTimers_txBuffer,
    takeAck_txBuffer, takeAck_maxSndWnd, hfresh, hsyn', (takeAck_some tr cx repr 0 hcur).1, ha,
    Tcb.afterAck, Tcb.windowNewer, Tcb.advanced, Tcb.takeWindow, hu, hle, hlt, hq, hoff', hseq,
    ht.maxSndWnd, ht.same.remoteWinScale, h.maxSndWnd hc hl, List.drop_nil,
    SeqNum.sle_refl, Nat.lt_irrefl, gt_iff_lt]
  simp
  exact hempty

/-! ## The window -/

/-- What `trimToWindow` keeps of the segment's text. -/
def keptText (s : Socket) (repr : TcpRepr) : ByteArray :=
  if s.rxFinReceived then .empty
  else repr.payload.extract ((s.receiveWindow.1.max repr.seqNumber).diff repr.seqNumber)
    ((s.receiveWindow.2.min (repr.seqNumber.add repr.payload.size)).diff repr.seqNumber)

/-- How far past RCV.NXT it starts. -/
def keptAt (s : Socket) (repr : TcpRepr) : Nat :=
  (s.receiveWindow.1.max repr.seqNumber).diff s.receiveWindow.1

/-- The answer to a segment outside the window. -/
def refusal (s : Socket) (cx : Context) (src dst : IPAddr) (repr : TcpRepr) : Outcome :=
  let s := if s.state == .timeWait then { s with timer := Timer.setForClose cx.now } else s
  if repr.control == .fin || !repr.payload.isEmpty then s.ackReply cx src dst repr
  else s.challengeAckReply cx src dst repr

theorem trimToWindow_eq (hs : s.synReceived = true) (hr : repr.control ≠ .rst)
    (hsyn : repr.control ≠ .syn) :
    s.trimToWindow cx src dst repr = if s.acceptsWindow repr then
        .ok ({ s with localRxLastSeq := some repr.seqNumber }, s.keptText repr, s.keptAt repr)
      else .error (s.refusal cx src dst repr) := by
  obtain ⟨hc, hl, hss⟩ := ne_of_synReceived hs
  have h1 : (repr.control == .rst) = false := by simp [hr]
  have h2 : (repr.control == .fin ||
      !repr.payload.isEmpty && (repr.control == .none || repr.control == .psh)) =
        (repr.control == .fin || !repr.payload.isEmpty) := by
    cases hk : repr.control <;> simp_all
  unfold trimToWindow
  split
  · exact absurd ‹_› hl
  · exact absurd ‹_› hss
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
  change (if s.acceptsWindow repr = true then _ else _) = _
  by_cases hA : s.acceptsWindow repr = true
  · simp only [hA, ↓reduceIte]; rfl
  · simp only [hA, Bool.false_eq_true, ↓reduceIte, refusal]
    split <;> rfl

theorem trimToWindow_ofRst (hs : s.synReceived = true) (hr : repr.control = .rst) :
    s.trimToWindow cx src dst repr = if s.rstValid repr then
        .ok ({ s with localRxLastSeq := some repr.seqNumber }, .empty, 0)
      else .error (s, none) := by
  obtain ⟨hc, hl, hss⟩ := ne_of_synReceived hs
  unfold trimToWindow
  split
  · exact absurd ‹_› hl
  · exact absurd ‹_› hss
  simp only [hr, beq_self_eq_true, ↓reduceIte]
  split <;> rfl

/-- The text kept fits the window, and is the text the spec keeps. -/
theorem kept_related (cx : Context) (src dst : IPAddr) (h : RelatedParts s t) (hs : s.synReceived = true)
    (hn : repr.payload.size ≤ 0xFFFF) (hrst : repr.control ≠ .rst) (hsyn : repr.control ≠ .syn)
    (hacc : s.acceptsWindow repr = true) :
    ((s.keptText repr).size = 0 ∨
      s.rxFinReceived = false ∧ s.keptAt repr + (s.keptText repr).size ≤ s.room) ∧
    (s.rxFinReceived = false → (t.trim (Spec.Seg.ofRepr repr)).off = s.keptAt repr ∧
      (t.trim (Spec.Seg.ofRepr repr)).text = (s.keptText repr).bytes) := by
  constructor
  · have h1 := trimToWindow_fits (cx := cx) (src := src) (dst := dst) hn h.receiveSequence (invariants_iff.mp h.invariants).2.2.2.1
    rw [trimToWindow_eq hs hrst hsyn, ite_eq_left hacc] at h1
    exact h1.2
  · intro hf
    have := trim_eq (h.windowLinked hs) hsyn hn hf hacc
    simp only [keptAt, keptText, hf, Bool.false_eq_true, ↓reduceIte]
    exact this

/-- What `processPhases` passes to `transition`: a FIN only if it is taken. -/
theorem control_taken (hrst : repr.control ≠ .rst) (hsyn : repr.control ≠ .syn) :
    (if repr.control.quashPsh == .fin && !s.finInOrder repr payload offset then Control.none
      else repr.control.quashPsh) =
      if repr.control == .fin && s.finInOrder repr payload offset then .fin else .none := by
  cases hk : repr.control <;> cases hf : s.finInOrder repr payload offset <;>
    simp_all [Control.quashPsh]

/-- `process`, once the window test has passed. -/
def afterTrim (s : Socket) (cx : Context) (src dst : IPAddr) (repr : TcpRepr) (p : ByteArray)
    (off : Nat) : Outcome :=
  match s.transition cx src dst repr
      (if repr.control.quashPsh == .fin && !s.finInOrder repr p off then .none
        else repr.control.quashPsh) (s.ackedBy repr).ofFin with
  | .error o => o
  | .ok tr =>
    let u := tr.acked cx repr (s.ackedBy repr).len (s.ackedBy repr).all
    if s.challengedInLastAck (s.ackedBy repr) then u.challengeAckReply cx src dst repr
    else if s.finAfterGap repr p off then u.ackReply cx src dst repr
    else u.receive cx src dst repr p off

/-- After the peer's FIN no other follows a gap. -/
theorem finAfterGap_of_received (h : s.rxFinReceived = true) :
    s.finAfterGap repr payload offset = false := by
  simp [finAfterGap, h]

/-- Past the challenge in LAST-ACK, `afterTrim` receives the text, or answers a FIN
after a gap, which has none. -/
theorem receive_or_ackReply {u : Socket} {o : Outcome}
    (ho : o = if s.finAfterGap repr payload offset then u.ackReply cx src dst repr
      else u.receive cx src dst repr payload offset) :
    o = u.receive cx src dst repr payload offset ∨ payload.size = 0 ∧
      (o = u.challengeAckReply cx src dst repr ∨ o = u.ackReply cx src dst repr) := by
  split at ho
  · rename_i h
    simp only [finAfterGap, Bool.and_eq_true, beq_iff_eq] at h
    exact .inr ⟨h.1.2, .inr ho⟩
  · exact .inl ho

theorem process_of_trim_error (hck : s.checkAck cx src dst repr = .ok ()) {o : Outcome}
    (h : s.trimToWindow cx src dst repr = .error o) : s.process cx src dst repr = o := by
  simp only [process, processPhases, hck, h, bind, Except.bind]

theorem process_of_trim_ok (hck : s.checkAck cx src dst repr = .ok ()) {s₁ : Socket}
    {p : ByteArray} {off : Nat} (h : s.trimToWindow cx src dst repr = .ok (s₁, p, off)) :
    s.process cx src dst repr = s₁.afterTrim cx src dst repr p off := by
  simp only [process, processPhases, hck, h, bind, Except.bind, afterTrim, acked]
  cases s₁.transition cx src dst repr
      (if repr.control.quashPsh == .fin && !s₁.finInOrder repr p off then .none
        else repr.control.quashPsh) (s₁.ackedBy repr).ofFin with
  | error o => rfl
  | ok tr =>
    dsimp only
    cases s₁.challengedInLastAck (s₁.ackedBy repr) <;> cases s₁.finAfterGap repr p off <;>
      simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure]

/-- The relation does not read the last sequence number received. -/
theorem RelatedParts.lastSeq (h : RelatedParts s t) (x : Option SeqNum) :
    RelatedParts { s with localRxLastSeq := x } t :=
  { toLinked := { h.toLinked with }, invariants := h.invariants }

/-- Nor does `checkAck`, but in the socket it ends processing with. -/
theorem checkAck_lastSeq (hs : s.synReceived = true) (hrst : repr.control ≠ .rst)
    (hsl : s.synAcked = true → SendLinked s)
    (h : s.checkAck cx src dst repr = .ok ()) (x : Option SeqNum) :
    ({ s with localRxLastSeq := x } : Socket).checkAck cx src dst repr = .ok () := by
  cases hk : ({ s with localRxLastSeq := x } : Socket).checkAck cx src dst repr with
  | ok u => rfl
  | error o =>
    exfalso
    have hf := checkAck_fails hk hs hrst
    by_cases hsr : s.state = .synReceived
    · obtain ⟨h1, h2, h3⟩ := checkAck_synReceived h hsr hrst
      cases hf with
      | noAck _ ha => simp [ha] at h2
      | pending _ hsyn => exact h1 hsyn
      | badAck _ ha hb =>
        cases ha.symm.trans h2
        simp [acksSyn, h3] at hb
      | restart _ hsyn => exact h1 hsyn
      | syn hsyn => exact h1 hsyn
      | ack h4 => exact h4 hsr
    · have hsa := synAcked_of hs hsr
      obtain ⟨h1, a, h2, b1, b2⟩ := checkAck_connected h hs hsa hrst
      cases hf with
      | noAck _ ha => simp [ha] at h2
      | pending h3 => exact hsr h3
      | badAck h3 => exact hsr h3
      | restart h3 => exact hsr h3
      | syn hsyn => exact h1 hsyn
      | ack _ _ ha hx =>
        cases ha.symm.trans h2
        rcases (hsl hsa).beyond hx with h4 | h4
        · simp [b1] at h4
        · simp [(hsl hsa).not_beyond b1 b2] at h4

/-! ## An RST -/

/-- An RST resets the connection if it is valid, and is dropped if not. -/
theorem simulates_rst (h : RelatedParts s t) (hs : s.synReceived = true)
    (hm : t.receives (.ofRepr src dst repr) = true) (hr : repr.control = .rst)
    (hi : (s.process cx src dst repr).1.invariants.all (·.2) = true) :
    Simulates t (processLabels cx src dst repr (s.process cx src dst repr).2)
      (s.process cx src dst repr).1 := by
  obtain ⟨hc, hl, hss⟩ := ne_of_synReceived hs
  have hW := h.windowLinked hs
  have hrs : (Spec.Packet.ofRepr src dst repr).seg.rst = true := by
    simp [Spec.Packet.ofRepr, Spec.Seg.ofRepr, hr]
  have hck : s.checkAck cx src dst repr = .ok () := by
    cases hq : s.state <;> simp_all [checkAck] <;> rfl
  have htr := trimToWindow_ofRst (cx := cx) (src := src) (dst := dst) hs hr
  by_cases hv : s.rstValid repr = true
  · rw [ite_eq_left hv] at htr
    rw [process_of_trim_ok hck htr] at hi ⊢
    have h' := h.lastSeq (some repr.seqNumber)
    generalize hs1 : ({ s with localRxLastSeq := some repr.seqNumber } : Socket) = s₁ at hi h' ⊢
    have hst : s₁.state = s.state := by rw [← hs1]
    have hv' : t.rstValid (Spec.Packet.ofRepr src dst repr).seg = true :=
      (rstValid_eq hW).trans hv
    by_cases hsr : s.state = .synReceived
    · have he : s₁.afterTrim cx src dst repr .empty 0 = (s₁.leaveSynReceived, none) := by
        simp [afterTrim, hr, Control.quashPsh, transition, hst, hsr, throw, throwThe,
          MonadExceptOf.throw]
      rw [he] at hi ⊢
      obtain ⟨t', h1, h2⟩ := leaveSynReceived_related h' (hst.trans hsr) hi
      exact simulates_drop h hs hm h2 (Tcb.mem_arriveOther_rst hrs hv' h1)
    · have he : s₁.afterTrim cx src dst repr .empty 0 =
          ({ s₁ with state := .closed, tuple := none }, none) := by
        unfold afterTrim transition
        cases hq : s.state <;> simp_all [Control.quashPsh, throw, throwThe, MonadExceptOf.throw,
          synReceived]
      rw [he] at hi ⊢
      have hts : t.state ≠ .synReceived := by
        rw [h.state]; cases hq : s.state <;> simp_all [State.toSpec]
      by_cases hu : t.received = []
      · refine simulates_drop h hs hm (t' := t.deleted) (relatedParts_closed rfl rfl rfl ?_
          (by simp [abortReset]) hi) (Tcb.mem_arriveOther_rst hrs hv' ?_)
        · exact hu.symm.trans h'.received
        · unfold Tcb.resetConnection; split <;> simp_all
      · refine simulates_drop h hs hm (t' := t.deletedKeepingUnread) (relatedParts_closed rfl rfl
          rfl h'.received (by simp [abortReset]) hi) (Tcb.mem_arriveOther_rst hrs hv' ?_)
        unfold Tcb.resetConnection; split <;> simp_all
  · rw [ite_eq_right hv] at htr
    rw [process_of_trim_error hck htr]
    refine simulates_drop h hs hm h (Tcb.mem_arriveOther_badRst hrs
      ((rstValid_eq hW).trans (by simpa using hv)) ?_)
    obtain ⟨h1, h2⟩ := h.closeQueued hc
    intro h3; rw [h.state, h2 (h1 ▸ h3)]; rfl

/-! ## A segment outside the window -/

/-- A segment outside the window is dropped and answered with an ACK. In TIME-WAIT
it starts the wait again. -/
theorem simulates_refusal (h : RelatedParts s t) (hs : s.synReceived = true)
    (hm : t.receives (.ofRepr src dst repr) = true) (hn : repr.payload.size ≤ 0xFFFF)
    (hrst : repr.control ≠ .rst) (hck : s.checkAck cx src dst repr = .ok ())
    (ha : s.acceptsWindow repr = false)
    (hi : (s.refusal cx src dst repr).1.invariants.all (·.2) = true) :
    Simulates t (processLabels cx src dst repr (s.refusal cx src dst repr).2)
      (s.refusal cx src dst repr).1 := by
  obtain ⟨hc, hl, hss⟩ := ne_of_synReceived hs
  have hW := h.windowLinked hs
  have hr : (Spec.Packet.ofRepr src dst repr).seg.rst = false := by
    simp [Spec.Packet.ofRepr, Spec.Seg.ofRepr, hrst]
  have hq : t.closeQueued = true → t.state = .synReceived := by
    obtain ⟨h1, h2⟩ := h.closeQueued hc
    intro h3; rw [h.state, h2 (h1 ▸ h3)]; rfl
  have htsr : t.state = .synReceived → s.state = .synReceived := by
    rw [h.state]; cases s.state <;> simp [State.toSpec]
  have hsyn : repr.control ≠ .syn := by
    by_cases hsr : s.state = .synReceived
    · exact (checkAck_synReceived hck hsr hrst).1
    · exact (checkAck_connected hck hs (synAcked_of hs hsr) hrst).1
  have hgone : s.state = .synReceived → s.sndMax ≠ s.localSeqNo := fun hsr =>
    (checkAck_synReceived hck hsr hrst).2.2
  have hb : t.state = .synReceived → ∀ a, (Spec.Packet.ofRepr src dst repr).seg.ack = some a →
      t.badSynAck a = false := by
    intro h1 a ha
    have h2 := htsr h1
    obtain ⟨-, h3, h4⟩ := checkAck_synReceived hck h2 hrst
    have : a = s.localSeqNo.add 1 := Option.some.inj (ha.symm.trans h3)
    rw [badSynAck_eq h h2, this]
    simp [acksSyn, h4]
  -- Whatever TCB the spec reaches, both replies are allowed from it.
  have fin : ∀ {s' : Socket} {t' : Tcb}, Linked s' t' → s'.synReceived = true → RoomOk s' →
      (s'.state = .synReceived → s'.sndMax ≠ s'.localSeqNo) →
      t'.receives (.ofRepr src dst repr) = true →
      t' ∈ t.arriveOther kept cx.now (.ofRepr src dst repr) → ∀ o : Outcome,
      (o = if repr.control == .fin || !repr.payload.isEmpty then s'.ackReply cx src dst repr
        else s'.challengeAckReply cx src dst repr) → o.1.invariants.all (·.2) = true →
      Simulates t (processLabels cx src dst repr o.2) o.1 := by
    intro s' t' h1 h2 h3 h4 h5 h6 o ho hio
    subst ho
    split at hio
    · rename_i hp
      rw [ite_eq_left hp]
      exact simulates_ackReply h1 h2 h3 h4 h5 (step_arrive h.toLinked hs hm h6) hio
    · rename_i hp
      rw [ite_eq_right hp]
      exact simulates_challengeAckReply h1 h2 h3 h4 h5 (step_arrive h.toLinked hs hm h6) hio
  have hR : s.state = .timeWait → s.rxFinReceived = true := by
    intro hT; have := h.finMatches; simpa [finMatchesState, hT] using this
  by_cases hT : s.state = .timeWait
  · -- TIME-WAIT starts again.
    have hte : t.state = .timeWait := by rw [h.state, hT]; rfl
    have hmem : { t with timeWaitFrom := cx.now } ∈
        t.arriveOther kept cx.now (.ofRepr src dst repr) := by
      have hsr : s.state ≠ .synReceived := by simp [hT]
      have hcq : t.closeQueued = false := by
        cases h1 : t.closeQueued with
        | false => rfl
        | true => exact absurd (htsr (hq h1)) hsr
      rcases checkSeq_refused (now := cx.now) hW hsyn hrst hn hR ha with ⟨-, h1⟩ |
        ⟨-, h1, h2, h3, h4⟩
      · exact Tcb.mem_arriveOther_refused (fun h1 _ => hb h1) (by simp [hcq]) (h1 hT)
      · obtain ⟨-, a, hak, -⟩ := checkAck_connected hck hs (synAcked_of hs hsr) hrst
        refine Tcb.mem_arriveOther_timeWait_fin hte hcq hr
          (by simp [Spec.Packet.ofRepr, Spec.Seg.ofRepr, hsyn]) hak h1 ?_ ?_
        · have hin : t.inWindow (repr.seqNumber.add repr.payload.size) = true := by
            have h0 : t.rcvWnd = s.room := hW.size
            rw [Tcb.inWindow_iff (by omega) (by rw [h0]; exact hW.small), h4, hW.start,
              decide_eq_true_eq, SeqNum.dist_eq_zero.mpr rfl]
            omega
          have hE : (t.trim (Spec.Seg.ofRepr repr)).fin = true := by
            simp [Tcb.trim, Spec.Seg.ofRepr, h2, ByteArray.toList_eq_bytes, hin]
          change (t.trimmed kept (Spec.Seg.ofRepr repr)).fin = true
          unfold Tcb.trimmed
          split
          · rfl
          · exact hE
        · rw [hW.start, ← h4]
          change (t.trimmed kept (Spec.Seg.ofRepr repr)).finSeq = _
          unfold Tcb.trimmed
          split <;> simp [Tcb.trim, Spec.Seg.ofRepr, hsyn, ByteArray.toList_eq_bytes]
    refine fin (s' := { s with timer := Timer.setForClose cx.now })
      (t' := { t with timeWaitFrom := cx.now }) { h.toLinked with timeWait := ?_ } hs
      { h.roomOk with } hgone hm hmem _ (by simp only [refusal, hT, beq_self_eq_true, ↓reduceIte])
      hi
    intro _
    change cx.now + Spec.msl * 2 ≤ cx.now + closeDelay
    exact UInt64.le_refl _
  · have hf : (s.state == .timeWait) = false := by simp [hT]
    refine fin h.toLinked hs h.roomOk hgone hm (Tcb.mem_arriveOther_refused (fun h1 _ => hb h1) hq
      ?_) _ (by simp only [refusal, hf, Bool.false_eq_true, ↓reduceIte]) hi
    rcases checkSeq_refused (now := cx.now) hW hsyn hrst hn hR ha with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h1
    · exact absurd h1 hT

/-! ## A segment that is taken -/

/-- With no text, no FIN and no change of state, the TCB read from the socket is the
one the ACK leaves. -/
theorem tcbFrom_unchanged (h : RelatedParts s t) (hs : s.synReceived = true)
    (hsr : s.state ≠ .synReceived) (ht : Moved s tr repr false) (hst : tr.state = s.state) {n : Nat}
    {all : Bool} : tcbFrom t (tr.acked cx repr n all) t.timeWaitFrom =
      withSendSide t (tr.acked cx repr n all) := by
  obtain ⟨hc, hl, hss⟩ := ne_of_synReceived hs
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := acked_receiveSide (cx := cx) ht n all
  have hust : (tr.acked cx repr n all).state = tr.state := by simp [acked]
  have hcq : t.closeQueued = false := by
    obtain ⟨h1, h2⟩ := h.closeQueued hc
    cases hq : s.closeQueued with
    | false => rw [h1, hq]
    | true => exact absurd (h2 hq) hsr
  generalize tr.acked cx repr n all = u at *
  have hn : u.rcvNxt = s.rcvNxt := by
    simp only [rcvNxt, u1, u6, Bool.false_eq_true, ↓reduceIte, SeqNum.add_zero]
  have hr : u.room = s.room := room_congr' hn u4 u5
  simp only [tcbFrom, hust, hst, ← h.state, hn, ← h.rcvNxt hc hl, hr, ← rcvWnd_eq hss,
    ← h.rcvWnd hc hl, u1, ← h.received, ← hcq]
  have : u.heldOctets = t.held := by rw [h.held hc]; simp only [heldOctets, u1, u2]
  rw [this]
  rfl

/-- A segment that is taken, and the reply to it: the socket is related to the
TCB read from it, which the spec reaches. -/
theorem simulates_delivered (h : RelatedParts s t) (hs : s.synReceived = true)
    (hm : t.receives (.ofRepr src dst repr) = true)
    (hgone : s.state = .synReceived → s.sndMax ≠ s.localSeqNo)
    (hd : SeqNum.dist s.localSeqNo s.sndMax ≤ 2 ^ 30 + 1) {fin : Bool} (ht : Moved s tr repr fin)
    {a : SeqNum} (ha : repr.ackNumber = some a)
    (hb : SeqNum.dist s.localSeqNo a ≤ SeqNum.dist s.localSeqNo s.sndMax ∨
      2 ^ 31 < SeqNum.dist s.localSeqNo a)
    (hfit : payload.size = 0 ∨ s.rxFinReceived = false ∧ offset + payload.size ≤ s.room)
    {n : Nat} {all : Bool} {x : Instant} (hx : tr.state = .timeWait →
      ∃ e, (tr.acked cx repr n all).timer = .close e ∧ x + Spec.msl * 2 ≤ e)
    (hmem : ∀ tm, tcbFrom t
      ((tr.acked cx repr n all).delivered cx src dst repr payload offset tm) x ∈
        t.arriveOther kept cx.now (.ofRepr src dst repr)) {o : Outcome}
    (ho : o = (tr.acked cx repr n all).receive cx src dst repr payload offset ∨
      payload.size = 0 ∧ (o = (tr.acked cx repr n all).challengeAckReply cx src dst repr ∨
        o = (tr.acked cx repr n all).ackReply cx src dst repr))
    (hi : o.1.invariants.all (·.2) = true) :
    Simulates t (processLabels cx src dst repr o.2) o.1 := by
  have key : ∀ tm, let v := (tr.acked cx repr n all).delivered cx src dst repr payload offset tm
      v.synReceived = true ∧ (v.state = .synReceived → v.sndMax ≠ v.localSeqNo) ∧ RoomOk v ∧
        Linked v (tcbFrom t v x) := by
    intro tm
    obtain ⟨-, h2, h3, h4⟩ := delivered_linked (src := src) (dst := dst) (payload := payload)
      (offset := offset) (tm := tm) h hs hgone hd ht ha hb hx
    obtain ⟨-, -, -, h5⟩ := delivered_room (cx := cx) (src := src) (dst := dst) h ht hfit (n := n)
      (all := all) (tm := tm)
    exact ⟨h2, fun hq => by simp [Socket.synAcked, hq] at h3, h5, h4⟩
  have hstep := fun tm => step_arrive h.toLinked hs hm (hmem tm)
  rcases ho with ho | ⟨h0, ho⟩
  · obtain ⟨v, tm, hv, he⟩ := receive_eq (tr.acked cx repr n all) cx src dst repr payload offset
    obtain ⟨k1, k2, k3, k4⟩ := key tm
    replace hv : v = (tr.acked cx repr n all).delivered cx src dst repr payload offset tm := hv
    have hst := hstep tm
    rw [← hv] at k1 k2 k3 k4 hst
    rcases he with he | he
    · rw [ho, he] at hi ⊢
      exact .of_step { toLinked := k4, invariants := hi } hst
    · rw [ho, he] at hi ⊢
      exact simulates_ackReply k4 k1 k3 k2 hm hst hi
  · obtain ⟨k1, k2, k3, k4⟩ := key (tr.acked cx repr n all).ackDelayTimer
    have hst := hstep (tr.acked cx repr n all).ackDelayTimer
    have hv : (tr.acked cx repr n all).delivered cx src dst repr payload offset
        (tr.acked cx repr n all).ackDelayTimer = tr.acked cx repr n all := by
      unfold delivered
      rw [receive_of_empty h0]
    rw [hv] at k1 k2 k3 k4 hst
    rcases ho with ho | ho <;> rw [ho] at hi ⊢
    · exact simulates_challengeAckReply k4 k1 k3 k2 hm hst hi
    · exact simulates_ackReply k4 k1 k3 k2 hm hst hi

/-- Where a segment that is taken leads from a synchronized state: `ofFin` if it
acknowledges our FIN, and `fin` if the peer's FIN is taken. -/
def nextState : State → (ofFin fin : Bool) → State
  | .established, _, true => .closeWait
  | .finWait1, false, true => .closing
  | .finWait1, true, false => .finWait2
  | .finWait1, true, true => .timeWait
  | .finWait2, _, true => .timeWait
  | .closing, true, _ => .timeWait
  | st, _, _ => st

/-- `transition` in the synchronized states, for a segment with no SYN and no
RST. In TIME-WAIT it ends processing, and LAST-ACK's move to CLOSED is apart. -/
theorem transition_connected (hs : s.synReceived = true) (hsr : s.state ≠ .synReceived)
    (hcq : s.closeQueued = false) {fin ofFin : Bool} (hfr : s.rxFinReceived = true → fin = false)
    (hR : s.rxFinReceived = !s.state.toSpec.takesText)
    (hT : s.state ≠ .timeWait) (hL : s.state = .lastAck → ofFin = false) :
    ∃ tr, s.transition cx src dst repr (if fin then .fin else .none) ofFin = .ok tr ∧
      Moved s tr repr fin ∧ tr.state = nextState s.state ofFin fin ∧
      (tr.state = .timeWait → tr.timer = Timer.setForClose cx.now) := by
  have mk : ∀ tr : Socket, SameConnection s tr → tr.localSeqNo = s.localSeqNo →
      tr.remoteLastSeq = s.remoteLastSeq → tr.txBuffer = s.txBuffer →
      tr.remoteWinLen = s.remoteWinLen → tr.maxSndWnd = s.maxSndWnd → tr.rxBuffer = s.rxBuffer →
      tr.assembler = s.assembler → tr.remoteLastAck = s.remoteLastAck →
      tr.advertisedEdge = s.advertisedEdge →
      tr.remoteSeqNo = s.remoteSeqNo.add (if fin then 1 else 0) → tr.closeQueued = s.closeQueued →
      tr.sndWl1 = s.sndWl1 → tr.sndWl2 = s.sndWl2 → tr.state = nextState s.state ofFin fin →
      Moved s tr repr fin := by
    intro tr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12.trans hcq, ?_, ?_, ?_⟩
    · simp only [synReceived, h15]
      cases hq : s.state <;> cases ofFin <;> cases fin <;> simp_all [nextState, synReceived]
    · simp only [Socket.synAcked, h15]
      cases hq : s.state <;> cases ofFin <;> cases fin <;> simp_all [nextState, synReceived]
    · rw [ite_eq_right hsr]; exact ⟨h13, h14⟩
  cases hq : s.state <;> cases fin <;> cases ofFin <;>
    simp only [hq, synReceived, State.toSpec, Spec.State.takesText, ne_eq, not_true_eq_false,
      reduceCtorEq, not_false_eq_true, Bool.false_eq_true, Bool.not_true, Bool.not_false,
      forall_const, false_imp_iff, Bool.true_eq_false, implies_true] at hs hsr hT hL hR hfr ⊢ <;>
    first
      | (exfalso; exact absurd (hfr hR) (by decide))
      | (refine ⟨_, by simp only [transition, hq, ↓reduceIte]; rfl, ?_, ?_, ?_⟩
         · refine mk _ ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ rfl rfl rfl
             ?_ <;> simp [hq, nextState, SeqNum.add_zero]
         all_goals simp [hq, nextState])

/-- TIME-WAIT's timer runs from this segment: the ACK leaves nothing to send, so
no other timer replaces it. -/
theorem acked_timer (hcap : s.txBuffer.capacity ≤ 2 ^ 30) (h : RelatedParts s t)
    (hs : s.synReceived = true) (hsr : s.state ≠ .synReceived) (hT : s.state ≠ .timeWait)
    (hrst : repr.control ≠ .rst) {a : SeqNum} (hak : repr.ackNumber = some a)
    (hb : SeqNum.dist s.localSeqNo a ≤ SeqNum.dist s.localSeqNo s.sndMax ∨
      2 ^ 31 < SeqNum.dist s.localSeqNo a) {fin : Bool} (hfin : fin = true → repr.control = .fin)
    (hmv : Moved s tr repr fin) (hst : tr.state = nextState s.state (s.ackedBy repr).ofFin fin)
    (htm : tr.state = .timeWait → tr.timer = Timer.setForClose cx.now)
    (hw : tr.state = .timeWait) :
    (tr.acked cx repr (s.ackedBy repr).len (s.ackedBy repr).all).timer =
      .close (cx.now + closeDelay) := by
  obtain ⟨hc, hl, hss⟩ := ne_of_synReceived hs
  have hsa := synAcked_of hs hsr
  have hsl := h.sendLinked hcap hs hsa
  have hfl : (sentFlags s.state).1 = false := by cases hq : s.state <;> simp_all [sentFlags]
  obtain ⟨hof, hnum⟩ := hsl.acked hfl hrst hak hb
  have hqm := (queuesMatchState_iff s).mp (by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h15, -⟩ := invariants_iff.mp h.invariants
    exact h15)
  have hwf := h.txWellFormed
  -- Either our FIN is acknowledged, or it was before, in FIN-WAIT-2.
  have hcase : (s.ackedBy repr).ofFin = true ∨ s.state = .finWait2 ∧ fin = true := by
    rw [hst] at hw
    cases hq : s.state <;> cases hf : fin <;> cases ho : (s.ackedBy repr).ofFin <;>
      simp_all [nextState]
  have hlen : s.txBuffer.len - (s.ackedBy repr).len = 0 := by
    rcases hcase with h1 | ⟨h1, -⟩
    · have := (hof.mp h1).2
      have := hsl.queue
      omega
    · have := hqm.1 (by simp [h1, noData]); omega
  unfold acked
  refine updateTimers_timer_close _ _ _ _ _ ?_ ?_ (by simp [wantsFin, hw])
  · rw [takeAck_timer, htm hw]; rfl
    cases hf : fin with
    | true => exact .inl (hfin hf)
    | false =>
      right
      intro b hb'
      have : b = a := Option.some.inj (hb'.symm.trans hak)
      subst this
      have h1 := (hof.mp (hcase.resolve_right (by simp [hf]))).2
      have hsend := h.sending hc hl
      have hsent := hsl.sent
      have hq := hsl.queue
      have e := SeqNum.add_dist s.localSeqNo b
      have er := SeqNum.add_dist s.localSeqNo s.remoteLastSeq
      have em := SeqNum.add_dist s.localSeqNo s.sndMax
      have hdr := SeqNum.dist_lt s.localSeqNo s.remoteLastSeq
      rw [hmv.remoteLastSeq, Bool.eq_false_iff, ne_eq]
      generalize SeqNum.dist s.localSeqNo b = d at *
      generalize SeqNum.dist s.localSeqNo s.remoteLastSeq = r at *
      generalize SeqNum.dist s.localSeqNo s.sndMax = m at *
      rw [← er, ← em] at hsend
      rw [← e, ← er]
      simp only [SeqNum.slt_iff_dist, SeqNum.sle_iff_dist, SeqNum.dist_self_add,
        SeqNum.dist_add_add] at hsend ⊢
      have : m ≤ s.txBuffer.len + 1 := by split at hsent <;> omega
      omega
  · rw [takeAck_txBuffer, hmv.txBuffer]
    split
    · rw [RingBuffer.len_dequeueAllocated]; omega
    · omega

/-- LAST-ACK, with our FIN acknowledged: CLOSED, with what is not yet read
kept. -/
theorem simulates_lastAck_closed (h : RelatedParts s t) (hcap : s.txBuffer.capacity ≤ 2 ^ 30)
    (hs : s.synReceived = true) (hq : s.state = .lastAck)
    (hm : t.receives (.ofRepr src dst repr) = true) (hrst : repr.control ≠ .rst)
    (hsyn : repr.control ≠ .syn) (hck : s.checkAck cx src dst repr = .ok ())
    (hseq : .more t ∈ t.checkSeq kept cx.now (Spec.Seg.ofRepr repr))
    (hof : (s.ackedBy repr).ofFin = true) {n : Nat} {all : Bool}
    (hi : (({ s with state := .closed, tuple := none } : Socket).acked cx repr n all).invariants.all
      (·.2) = true) :
    Simulates t (processLabels cx src dst repr none)
      (({ s with state := .closed, tuple := none } : Socket).acked cx repr n all) := by
  have hts : t.state = .lastAck := by rw [h.state, hq]; rfl
  have hcq : s.closeQueued = false := by
    cases h1 : s.closeQueued with
    | false => rfl
    | true => have := (h.closeQueued (by simp [hq])).2 h1; simp [hq] at this
  have hmv : Moved s s repr false := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, by simp [SeqNum.add_zero], hcq, hs, synAcked_of hs (by simp [hq]), by simp [hq]⟩
  have hack := ack_mem (cx := cx) (src := src) (dst := dst) h hcap hs (by simp [hq]) (by simp [hq])
    hrst hck hmv (s.ackedBy repr).all
  have hst : ∀ u, (withSendSide t u).state = .lastAck := fun _ => hts
  simp only [hof, Tcb.ackOutcome, hst, ↓reduceIte] at hack
  refine simulates_drop h hs hm (relatedParts_closed ?_ rfl rfl ?_ ?_ hi)
    (Tcb.mem_arriveOther_ackDone (by simp [Spec.Packet.ofRepr, Spec.Seg.ofRepr, hrst])
      (by simp [Spec.Packet.ofRepr, Spec.Seg.ofRepr, hsyn]) (by simp [hts]) hseq hack rfl)
  · simp [acked]
  · have : (({ s with state := .closed, tuple := none } : Socket).acked cx repr n all).rxBuffer =
        s.rxBuffer := by simp [acked]
    rw [this]; exact h.received
  · have : (({ s with state := .closed, tuple := none } : Socket).acked cx repr n all).tuple =
        none := by simp [acked]
    simp [abortReset, this]

/-- A segment in a synchronized state that passes `checkAck` and the window
test. -/
theorem simulates_connected (h : RelatedParts s t) (hcap : s.txBuffer.capacity ≤ 2 ^ 30)
    (hasm : 0 < s.assembler.capacity) (hs : s.synReceived = true) (hsr : s.state ≠ .synReceived)
    (hm : t.receives (.ofRepr src dst repr) = true) (hn : repr.payload.size ≤ 0xFFFF)
    (hrst : repr.control ≠ .rst) (hck : s.checkAck cx src dst repr = .ok ())
    (hacc : s.acceptsWindow repr = true)
    (hi : (s.afterTrim cx src dst repr (s.keptText repr) (s.keptAt repr)).1.invariants.all
      (·.2) = true) :
    Simulates t (processLabels cx src dst repr
        (s.afterTrim cx src dst repr (s.keptText repr) (s.keptAt repr)).2)
      (s.afterTrim cx src dst repr (s.keptText repr) (s.keptAt repr)).1 := by
  obtain ⟨hc, hl, hss⟩ := ne_of_synReceived hs
  have hsa := synAcked_of hs hsr
  obtain ⟨hsyn, a, hak, b1, b2⟩ := checkAck_connected hck hs hsa hrst
  have hsl := h.sendLinked hcap hs hsa
  have hb := hsl.ack b1 b2
  have hd : SeqNum.dist s.localSeqNo s.sndMax ≤ 2 ^ 30 + 1 := by
    have h1 := hsl.sent; have h2 := hsl.queue; split at h1 <;> omega
  have hW := h.windowLinked hs
  have hcq : s.closeQueued = false := by
    cases h1 : s.closeQueued with
    | false => rfl
    | true => exact absurd ((h.closeQueued hc).2 h1) hsr
  have htq : t.closeQueued = false := (h.closeQueued hc).1.trans hcq
  have hR : s.rxFinReceived = !s.state.toSpec.takesText := by
    have := h.finMatches
    cases hq : s.state <;> simp_all [finMatchesState, State.toSpec, Spec.State.takesText]
  have hr : (Spec.Packet.ofRepr src dst repr).seg.rst = false := by
    simp [Spec.Packet.ofRepr, Spec.Seg.ofRepr, hrst]
  have hsy : (Spec.Packet.ofRepr src dst repr).seg.syn = false := by
    simp [Spec.Packet.ofRepr, Spec.Seg.ofRepr, hsyn]
  -- The text that is kept.
  obtain ⟨hfit, hoff⟩ := kept_related cx src dst h hs hn hrst hsyn hacc
  -- The peer's FIN.
  obtain ⟨fin, hfin⟩ : ∃ fin : Bool, fin = (repr.control == .fin &&
      s.finInOrder repr (s.keptText repr) (s.keptAt repr)) := ⟨_, rfl⟩
  have hfr : s.rxFinReceived = true → fin = false := by
    intro hf; rw [hfin]; simp [finInOrder, hf]
  unfold afterTrim at hi ⊢
  rw [control_taken hrst hsyn, ← hfin] at hi ⊢
  by_cases hT : s.state = .timeWait
  · -- Nothing changes in TIME-WAIT.
    have he : s.transition cx src dst repr (if fin then .fin else .none) (s.ackedBy repr).ofFin =
        .error (s, none) := by
      rw [hfr (by rw [hR, hT]; rfl)]
      simp only [transition, hT]; rfl
    rw [he] at hi ⊢
    exact simulates_drop h hs hm h (Tcb.mem_arriveOther_timeWait (by rw [h.state, hT]; rfl) htq hr)
  have hseq := checkSeq_accepted (now := cx.now) hW hT hsyn hrst hn hacc
  by_cases hL : s.state = .lastAck ∧ (s.ackedBy repr).ofFin = true
  · obtain ⟨hq, hof⟩ := hL
    have hf := hfr (by rw [hR, hq]; rfl)
    have hp : (s.keptText repr).size = 0 := by
      simpa [show s.rxFinReceived = true by rw [hR, hq]; rfl] using hfit
    have he : s.transition cx src dst repr (if fin then .fin else .none) (s.ackedBy repr).ofFin =
        .ok { s with state := .closed, tuple := none } := by
      rw [hf, hof]; simp only [transition, hq]; rfl
    have hch : s.challengedInLastAck (s.ackedBy repr) = false := by simp [challengedInLastAck, hof]
    have hg : s.finAfterGap repr (s.keptText repr) (s.keptAt repr) = false :=
      finAfterGap_of_received (by rw [hR, hq]; rfl)
    rw [he] at hi ⊢
    simp only [hch, hg, Bool.false_eq_true, ↓reduceIte, receive_of_empty hp] at hi ⊢
    exact simulates_lastAck_closed h hcap hs hq hm hrst hsyn hck hseq hof hi
  obtain ⟨tr, he, hmv, hst, htm⟩ := transition_connected (cx := cx) (src := src) (dst := dst)
    (repr := repr) hs hsr hcq (fin := fin) (ofFin := (s.ackedBy repr).ofFin) hfr hR hT
    (fun hq => by simpa [hq] using hL)
  rw [he] at hi ⊢
  have hack := ack_mem (cx := cx) (src := src) (dst := dst) h hcap hs hsr hT hrst hck hmv
    (s.ackedBy repr).all
  have hfc : fin = true ↔ repr.control = .fin ∧
      s.finInOrder repr (s.keptText repr) (s.keptAt repr) = true := by
    rw [hfin, Bool.and_eq_true, beq_iff_eq]
  have htmr := acked_timer (cx := cx) hcap h hs hsr hT hrst hak hb (fun hf => (hfc.mp hf).1) hmv
    hst htm
  -- When TIME-WAIT begins, if it does.
  obtain ⟨x, hx⟩ : ∃ x, x = if tr.state = .timeWait then cx.now else t.timeWaitFrom := ⟨_, rfl⟩
  refine simulates_delivered (tr := tr) (payload := s.keptText repr) (offset := s.keptAt repr)
    (n := (s.ackedBy repr).len) (all := (s.ackedBy repr).all) (x := x) h hs hm
    (fun hq => absurd hq hsr) hd hmv hak hb hfit ?_ ?_ ?_ hi
  · intro hw
    refine ⟨_, htmr hw, ?_⟩
    rw [hx, ite_eq_left hw]
    exact UInt64.le_refl _
  · intro tm
    have hts := h.state
    by_cases hcl : s.state = .closing ∧ (s.ackedBy repr).ofFin = false
    · -- The spec ends processing here.
      obtain ⟨hq, hof⟩ := hcl
      have hf := hfr (by rw [hR, hq]; rfl)
      have hp : (s.keptText repr).size = 0 := by
        simpa [show s.rxFinReceived = true by rw [hR, hq]; rfl] using hfit
      subst hf
      have hst' : tr.state = s.state := by rw [hst, hq, hof]; rfl
      have hx' : x = t.timeWaitFrom := by rw [hx, hst', hq]; rfl
      have hv : ∀ u : Socket, tcbFrom t (u.delivered cx src dst repr (s.keptText repr)
          (s.keptAt repr) tm) x = tcbFrom t u x := by
        intro u
        unfold delivered
        rw [receive_of_empty hp]
        rfl
      rw [hv, hx', tcbFrom_unchanged h hs hsr hmv hst']
      refine Tcb.mem_arriveOther_ackDone hr hsy (by rw [hts, hq]; simp [State.toSpec]) hseq ?_ htq
      have : ∀ u, (withSendSide t u).state = .closing := fun _ => by
        change t.state = _; rw [hts, hq]; rfl
      simpa only [hof, Tcb.ackOutcome, this, Bool.false_eq_true, ↓reduceIte] using hack
    · have hco : ∀ t' : Tcb, t'.closeQueued = false → Tcb.carryOutClose kept t' = t' :=
        fun _ h1 => Tcb.carryOutClose_of_none h1
      refine delivered_mem (st := (nextState s.state (s.ackedBy repr).ofFin false).toSpec)
        (x' := if s.state = .closing then cx.now else t.timeWaitFrom) h hs hasm hn hrst hsyn
        (fun h1 => ?_) hacc hT hoff hfit hfc hmv ?_ ?_ ?_
      · rw [hts] at h1; exact absurd (by cases hq : s.state <;> simp_all [State.toSpec]) hsr
      · rw [hR]
        cases hq : s.state <;> cases ho : (s.ackedBy repr).ofFin <;>
          simp_all [nextState, State.toSpec, Spec.State.takesText]
      · have hw : ∀ w : Tcb, w.state = s.state.toSpec → w.timeWaitFrom = t.timeWaitFrom →
            Tcb.ackOutcome kept cx.now (s.ackedBy repr).ofFin w =
              .more { w with
                state := (nextState s.state (s.ackedBy repr).ofFin false).toSpec
                timeWaitFrom := if s.state = .closing then cx.now else t.timeWaitFrom } := by
          intro w h1 h2
          cases hq : s.state <;> cases ho : (s.ackedBy repr).ofFin <;> cases w <;>
            simp_all [Tcb.ackOutcome, nextState, State.toSpec]
        rw [hw (withSendSide t _) hts rfl] at hack
        exact hack
      · intro t' h1 h2 h3
        rw [hco _ (by split <;> simp_all [Tcb.withFin] <;> split <;> simp_all)]
        cases hq : s.state <;> cases ho : (s.ackedBy repr).ofFin <;> cases hf : fin <;> cases t' <;>
          simp_all [Tcb.withFin, nextState, State.toSpec, SeqNum.add_zero]
  · by_cases hch : s.challengedInLastAck (s.ackedBy repr) = true
    · right
      have hq : s.state = .lastAck := by
        simp only [challengedInLastAck, Bool.and_eq_true, beq_iff_eq] at hch
        exact hch.1.1
      refine ⟨?_, .inl (by simp only [hch, ↓reduceIte])⟩
      simpa [show s.rxFinReceived = true by rw [hR, hq]; rfl] using hfit
    · simp only [hch, Bool.false_eq_true, ↓reduceIte]
      exact receive_or_ackReply rfl

/-! ## SYN-RECEIVED -/

/-- `transition` in SYN-RECEIVED once our SYN is acknowledged. It carries out the
close queued there, if any. -/
theorem transition_synReceived (hs : s.state = .synReceived) {fin ofFin : Bool} :
    ∃ tr, s.transition cx src dst repr (if fin then .fin else .none) ofFin = .ok tr ∧
      Moved s tr repr fin ∧ tr.state = (match s.closeQueued, fin with
        | false, false => .established
        | true, false => .finWait1
        | false, true => .closeWait
        | true, true => .lastAck) := by
  cases fin <;> cases hc : s.closeQueued <;>
    (refine ⟨_, by simp only [transition, hs, hc, Bool.false_eq_true, ↓reduceIte]; rfl, ?_, ?_⟩
     · refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_,
         ?_⟩ <;> simp [hs, synReceived, Socket.synAcked, SeqNum.add_zero]
     all_goals rfl)

/-- A segment in SYN-RECEIVED that passes `checkAck` and the window test. -/
theorem simulates_synReceived (h : RelatedParts s t) (hasm : 0 < s.assembler.capacity)
    (hq : s.state = .synReceived) (hm : t.receives (.ofRepr src dst repr) = true)
    (hn : repr.payload.size ≤ 0xFFFF) (hrst : repr.control ≠ .rst)
    (hck : s.checkAck cx src dst repr = .ok ()) (hacc : s.acceptsWindow repr = true)
    (hi : (s.afterTrim cx src dst repr (s.keptText repr) (s.keptAt repr)).1.invariants.all
      (·.2) = true) :
    Simulates t (processLabels cx src dst repr
        (s.afterTrim cx src dst repr (s.keptText repr) (s.keptAt repr)).2)
      (s.afterTrim cx src dst repr (s.keptText repr) (s.keptAt repr)).1 := by
  have hs : s.synReceived = true := by simp [synReceived, hq]
  have hc : s.state ≠ .closed := by simp [hq]
  have hl : s.state ≠ .listen := by simp [hq]
  obtain ⟨hsyn, hak, hgone⟩ := checkAck_synReceived hck hq hrst
  have hW := h.windowLinked hs
  have hcq := (h.closeQueued hc).1
  have hts : t.state = .synReceived := by rw [h.state, hq]; rfl
  have hR : s.rxFinReceived = false := by
    have := h.finMatches; simpa [finMatchesState, hq] using this
  -- Our SYN alone is in flight.
  have hd : SeqNum.dist s.localSeqNo s.sndMax = 1 := by
    have h1 := (h.sndNxt hc hl).2
    have h2 : s.sndMax = s.localSeqNo.add 1 := by
      simpa [Socket.synAcked, hq, hgone] using h1
    rw [h2, SeqNum.dist_self_add]
  have hb : SeqNum.dist s.localSeqNo (s.localSeqNo.add 1) ≤ SeqNum.dist s.localSeqNo s.sndMax ∨
      2 ^ 31 < SeqNum.dist s.localSeqNo (s.localSeqNo.add 1) := by
    left; rw [hd, SeqNum.dist_self_add]; decide
  -- The text that is kept.
  obtain ⟨hfit, hoff⟩ := kept_related cx src dst h hs hn hrst hsyn hacc
  -- The peer's FIN.
  obtain ⟨fin, hfin⟩ : ∃ fin : Bool, fin = (repr.control == .fin &&
      s.finInOrder repr (s.keptText repr) (s.keptAt repr)) := ⟨_, rfl⟩
  have hfc : fin = true ↔ repr.control = .fin ∧
      s.finInOrder repr (s.keptText repr) (s.keptAt repr) = true := by
    rw [hfin, Bool.and_eq_true, beq_iff_eq]
  have hch : s.challengedInLastAck (s.ackedBy repr) = false := by simp [challengedInLastAck, hq]
  unfold afterTrim at hi ⊢
  rw [control_taken hrst hsyn, ← hfin] at hi ⊢
  obtain ⟨tr, he, hmv, hst⟩ := transition_synReceived (cx := cx) (src := src) (dst := dst)
    (repr := repr) hq (fin := fin) (ofFin := (s.ackedBy repr).ofFin)
  rw [he] at hi ⊢
  have hnt : tr.state ≠ .timeWait := by
    rw [hst]; cases s.closeQueued <;> cases fin <;> simp
  refine simulates_delivered (tr := tr) (payload := s.keptText repr) (offset := s.keptAt repr)
    (n := (s.ackedBy repr).len) (all := (s.ackedBy repr).all) (x := t.timeWaitFrom) h hs hm
    (fun _ => hgone) (by rw [hd]; decide) hmv hak hb hfit (fun hw => absurd hw hnt) ?_ ?_ hi
  · intro tm
    refine delivered_mem (st := .established) (x' := t.timeWaitFrom) h hs hasm hn hrst hsyn
      (fun _ a ha => ?_) hacc (by simp [hq]) hoff hfit hfc hmv (by rw [hR]; rfl)
      (ack_mem_synReceived h hq hrst hck hmv (s.ackedBy repr).all) ?_
    · have : a = s.localSeqNo.add 1 := Option.some.inj (ha.symm.trans hak)
      rw [badSynAck_eq h hq, this]
      simp [acksSyn, hgone]
    · intro t' h1 h2 h3
      rw [hst]
      have hk : kept.contains .closeAfterSynAcked = true := by decide
      cases hcs : s.closeQueued <;> cases hf : fin <;> cases t' <;>
        simp_all [Tcb.carryOutClose, Tcb.withFin, State.toSpec, SeqNum.add_zero]
  · simp only [hch, Bool.false_eq_true, ↓reduceIte]
    exact receive_or_ackReply rfl

/-! ## The theorems -/

/-- SEGMENT ARRIVES in SYN-RECEIVED and the synchronized states (§3.10.7.4). -/
theorem refines_process_synReceived (hcap : s.txBuffer.capacity ≤ 2 ^ 30)
    (hasm : 0 < s.assembler.capacity) (h : s.Refines t) (hs : s.synReceived = true)
    (ha : s.accepts src dst repr = true) (hr : repr.received = true) :
    Simulates t (processLabels cx src dst repr (s.process cx src dst repr).2)
      (s.process cx src dst repr).1 := by
  have hp := refines_iff.mp h
  obtain ⟨hc, hl, -⟩ := ne_of_synReceived hs
  have hi := (LStep.process (cx := cx) ha hr).invariants hcap hp.invariants
  have hm := hp.toLinked.receives hs (by
    obtain ⟨tp, htp⟩ := hp.tuple_isSome hc hl; simp [htp]) ha
  have hn : repr.payload.size ≤ 0xFFFF := by
    simp only [TcpRepr.received, Bool.and_eq_true, decide_eq_true_eq] at hr; exact hr.2
  by_cases hrst : repr.control = .rst
  · exact simulates_rst hp hs hm hrst hi
  cases hck : s.checkAck cx src dst repr with
  | error o =>
    rw [process_of_checkAck hck] at hi ⊢
    exact simulates_checkFails hp hcap hs hm hrst (checkAck_fails hck hs hrst) hi
  | ok u =>
    have hsyn : repr.control ≠ .syn := by
      by_cases hsr : s.state = .synReceived
      · exact (checkAck_synReceived hck hsr hrst).1
      · exact (checkAck_connected hck hs (synAcked_of hs hsr) hrst).1
    have htr := trimToWindow_eq (cx := cx) (src := src) (dst := dst) hs hrst hsyn
    cases hacc : s.acceptsWindow repr with
    | false =>
      rw [ite_eq_right (by simp [hacc])] at htr
      rw [process_of_trim_error hck htr] at hi ⊢
      exact simulates_refusal hp hs hm hn hrst hck hacc hi
    | true =>
      rw [ite_eq_left hacc] at htr
      rw [process_of_trim_ok hck htr] at hi ⊢
      have hp' := hp.lastSeq (some repr.seqNumber)
      have hck := checkAck_lastSeq hs hrst (hp.sendLinked hcap hs) hck (some repr.seqNumber)
      by_cases hsr : s.state = .synReceived
      · exact simulates_synReceived hp' hasm hsr hm hn hrst hck hacc hi
      · exact simulates_connected hp' hcap hasm hs hsr hm hn hrst hck hacc hi

/-- SEGMENT ARRIVES (§3.10.7), in every state. In CLOSED `accepts` takes no
segment. -/
theorem refines_process (hcap : s.txBuffer.capacity ≤ 2 ^ 30) (hasm : 0 < s.assembler.capacity)
    (h : s.Refines t) (ha : s.accepts src dst repr = true) (hr : repr.received = true) :
    Simulates t (processLabels cx src dst repr (s.process cx src dst repr).2)
      (s.process cx src dst repr).1 := by
  by_cases hs : s.synReceived = true
  · exact refines_process_synReceived hcap hasm h hs ha hr
  · cases hq : s.state with
    | listen => exact refines_process_listen hcap h hq ha hr
    | synSent => exact refines_process_synSent hcap h hq ha hr
    | closed => simp [accepts, hq] at ha
    | _ => simp [synReceived, hq] at hs

end Smollet.TCP.Socket
