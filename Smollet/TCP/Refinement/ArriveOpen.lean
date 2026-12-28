import Smollet.Spec.Arrive
import Smollet.TCP.Refinement.Calls

/-!
# SEGMENT ARRIVES in LISTEN and SYN-SENT refines the spec

RFC 9293 §3.10.7.2 and §3.10.7.3: `Socket.process`, from a socket in LISTEN
or SYN-SENT that refines a TCB, takes the spec's step for the segment, and
then the one that sends the reply, if there is one, to a TCB that the next
socket refines (`refines_process_listen`, `refines_process_synSent`).

In these states nothing is received, so `process` comes to one of four
outcomes: the socket as it was, with an RST or without; CLOSED; or the
connection a SYN starts, `takeSyn` of the socket `transition` makes.
`process_of_checkAck`, `process_of_transition` and `process_of_syn` compute
them, and the rest is to match each with a successor from
`Smollet.Spec.Arrive`.

The theorems bound what is sent, and do not say that a segment owed goes
(ADR 0017). That is how #123 was missed: the engine sent no RST for an
unacceptable ACK on a segment with PSH or FIN, and still refined the spec.
-/

set_option experimental.vcgen true

namespace Smollet.TCP.Socket

open Smollet.Storage Smollet.Wire Std.WP
open Smollet.Spec (kept Steps Tcb)
open Std.Net (IPAddr)

variable {s : Socket} {t : Tcb} {cx : Context} {src dst : IPAddr} {repr : TcpRepr}

/-! ## `process`, computed -/

/-- What `process` does with a SYN once `transition` has taken it. -/
def takeSyn (s : Socket) (cx : Context) (repr : TcpRepr) (all : Bool) : Socket :=
  (s.takeAck cx repr 0).updateTimers cx repr 0 all

/-- `takeSyn` takes the SYN's window, unscaled, and leaves every other field
the relation reads but SND.UNA and `remoteLastSeq` (`takeAck_syn`,
`takeAck_none`). -/
theorem takeSyn_frame (hc : repr.control = .syn) (all : Bool) :
    let r := s.takeSyn cx repr all
    r.closeQueued = s.closeQueued ∧ r.sndMax = s.sndMax ∧ r.remoteLastAck = s.remoteLastAck ∧
      r.advertisedEdge = s.advertisedEdge ∧ r.remoteSeqNo = s.remoteSeqNo ∧
      r.remoteWinLen = repr.windowLen.toNat ∧ r.sndWl1 = repr.seqNumber ∧
      r.sndWl2 = repr.ackNumber.getD s.localSeqNo ∧
      r.maxSndWnd = max s.maxSndWnd repr.windowLen.toNat := by
  have h1 : ∀ s' : Socket, let r := s'.updateTimers cx repr 0 all
      r.closeQueued = s'.closeQueued ∧ r.sndMax = s'.sndMax ∧
      r.remoteLastAck = s'.remoteLastAck ∧ r.advertisedEdge = s'.advertisedEdge ∧
      r.remoteSeqNo = s'.remoteSeqNo ∧ r.remoteWinLen = s'.remoteWinLen ∧
      r.sndWl1 = s'.sndWl1 ∧ r.sndWl2 = s'.sndWl2 ∧ r.maxSndWnd = s'.maxSndWnd := by
    intro s'
    generalize h : s'.updateTimers cx repr 0 all = r
    apply Id.of_run_eq_wp h
    vcgen [updateTimers] <;> simp_all +zetaDelta
  have h2 : let r := s.takeAck cx repr 0
      r.closeQueued = s.closeQueued ∧ r.sndMax = s.sndMax ∧ r.remoteLastAck = s.remoteLastAck ∧
      r.advertisedEdge = s.advertisedEdge ∧ r.remoteSeqNo = s.remoteSeqNo ∧
      r.remoteWinLen = repr.windowLen.toNat ∧ r.sndWl1 = repr.seqNumber ∧
      r.sndWl2 = repr.ackNumber.getD s.localSeqNo ∧
      r.maxSndWnd = max s.maxSndWnd repr.windowLen.toNat := by
    generalize h : s.takeAck cx repr 0 = r
    apply Id.of_run_eq_wp h
    vcgen [takeAck] <;> simp_all +zetaDelta [windowFresh]
  have h1 := h1 (s.takeAck cx repr 0)
  simp only [takeSyn] at h1 h2 ⊢
  simp only [h1, h2, and_self]

/-- The timers leave the send sequence alone. -/
theorem updateTimers_sending (n : Nat) (all : Bool) :
    (s.updateTimers cx repr n all).localSeqNo = s.localSeqNo ∧
      (s.updateTimers cx repr n all).remoteLastSeq = s.remoteLastSeq := by
  generalize h : s.updateTimers cx repr n all = r
  apply Id.of_run_eq_wp h
  vcgen [updateTimers] <;> simp_all +zetaDelta

/-- A SYN with no ACK leaves the send sequence alone. -/
theorem takeSyn_sending_none (ha : repr.ackNumber = none) (all : Bool) :
    (s.takeSyn cx repr all).localSeqNo = s.localSeqNo ∧
      (s.takeSyn cx repr all).remoteLastSeq = s.remoteLastSeq := by
  obtain ⟨h1, h2⟩ := updateTimers_sending (s := s.takeAck cx repr 0) (cx := cx) (repr := repr) 0 all
  obtain ⟨h3, h4⟩ := takeAck_none s cx repr 0 (currentAck_none ha)
  exact ⟨h1.trans h3, h2.trans h4⟩

/-- Before a connection exists there is no window to trim to: the text is
dropped. -/
theorem trimToWindow_open (hs : s.state = .listen ∨ s.state = .synSent) :
    s.trimToWindow cx src dst repr = .ok (s, .empty, 0) := by
  rcases hs with hs | hs <;> simp [trimToWindow, hs] <;> rfl

/-- An outcome `checkAck` throws is `process`'s. -/
theorem process_of_checkAck {o : Outcome} (h : s.checkAck cx src dst repr = .error o) :
    s.process cx src dst repr = o := by
  simp [process, processPhases, h, bind, Except.bind]

/-- In LISTEN and SYN-SENT, so is one `transition` throws, whatever became of
a FIN. -/
theorem process_of_transition {o : Outcome} (hs : s.state = .listen ∨ s.state = .synSent)
    (h : s.checkAck cx src dst repr = .ok ())
    (ht : ∀ c, c = repr.control.quashPsh ∨ repr.control = .fin ∧ c = .none →
      s.transition cx src dst repr c (s.ackedBy repr).ofFin = .error o) :
    s.process cx src dst repr = o := by
  simp only [process, processPhases, h, bind, Except.bind, trimToWindow_open hs]
  rw [ht]
  split
  · rename_i hf
    refine .inr ⟨?_, rfl⟩
    cases hc : repr.control <;> simp_all [Control.quashPsh]
  · exact .inl rfl

/-- A SYN that `transition` takes to `s'`: no text is received. -/
theorem process_of_syn {s' : Socket} (hs : s.state = .listen ∨ s.state = .synSent)
    (hc : repr.control = .syn) (h : s.checkAck cx src dst repr = .ok ())
    (h0 : (s.ackedBy repr).len = 0)
    (ht : s.transition cx src dst repr .syn (s.ackedBy repr).ofFin = .ok s') :
    s.process cx src dst repr = (s'.takeSyn cx repr (s.ackedBy repr).all, none) := by
  have hl : s.challengedInLastAck (s.ackedBy repr) = false := by
    rcases hs with hs | hs <;> simp [challengedInLastAck, hs]
  simp [process, processPhases, h, bind, Except.bind, trimToWindow_open hs, hc, Control.quashPsh,
    h0, ht, hl, takeSyn, receive, pure, Except.pure]

/-! ## LISTEN (§3.10.7.2) -/

/-- The peer's scale is within RFC 7323's 14, so the spec, which takes no
more, takes it as it is. -/
theorem ofRepr_scale (h : repr.received = true) :
    (Spec.Packet.ofRepr src dst repr).seg.scale = repr.windowScale.map (·.toNat) := by
  simp only [TcpRepr.received, Bool.and_eq_true] at h
  cases hw : repr.windowScale with
  | none => simp [Spec.Packet.ofRepr, Spec.Seg.ofRepr, Spec.Seg.scale, hw]
  | some w =>
    simp only [hw, Option.all_some, decide_eq_true_eq, UInt8.le_iff_toNat_le] at h
    simp only [Spec.Packet.ofRepr, Spec.Seg.ofRepr, Spec.Seg.scale, hw, Option.map_some,
      Option.some.injEq]
    exact Nat.min_eq_left h.1

/-- The peer's MSS is no more than the spec's send MSS (ADR 0021). -/
theorem takeMss_le_sendMssOf :
    (s.takeMss repr).remoteMss ≤
      Spec.Tcb.sendMssOf kept (Spec.Packet.ofRepr src dst repr).seg
        (Spec.Packet.ofRepr src dst repr).src.addr := by
  have hd : ∀ a : IPAddr, defaultMss ≤ Spec.defaultSendMss a := by
    intro a; cases a <;> simp [defaultMss, Spec.defaultSendMss]
  have hk : kept.contains .peerMssFloor = true := by decide
  rw [takeMss_remoteMss]
  simp only [Spec.Tcb.sendMssOf, hk, ite_true, Spec.Packet.ofRepr, Spec.Seg.ofRepr]
  cases repr.maxSegSize with
  | none => exact hd _
  | some m =>
    simp only
    split
    · exact hd _
    · exact Nat.le_refl _

/-- SEGMENT ARRIVES in LISTEN refines §3.10.7.2: a SYN starts a connection,
and any other segment the socket accepts is dropped. -/
theorem refines_process_listen (hcap : s.txBuffer.capacity ≤ 2 ^ 30) (h : s.Refines t)
    (hs : s.state = .listen) (ha : s.accepts src dst repr = true) (hr : repr.received = true) :
    Simulates t (processLabels cx src dst repr (s.process cx src dst repr).2)
      (s.process cx src dst repr).1 := by
  have hp := refines_iff.mp h
  have hts : t.state = .listen := by rw [hp.state, hs]; rfl
  have hi := (LStep.process (cx := cx) ha hr).invariants hcap hp.invariants
  have htu : s.tuple = none := by
    have := hp.tupleMatches
    simp only [tupleMatchesState, hs, Bool.and_eq_true, Option.isNone_iff_eq_none] at this
    exact this.1
  obtain ⟨hack, hrst⟩ : repr.ackNumber = none ∧ repr.control ≠ .rst := by
    simp only [accepts, hs, Bool.and_eq_true] at ha
    have := ha.1.2
    constructor
    · cases hk : repr.ackNumber <;> simp_all
    · intro hk; simp_all
  have hloc : t.localSocket = s.listenEndpoint.toSpec := by
    rw [(hp.endpoints (by simp [hs])).1, Socket.localSocket, htu]
  have hm : t.localSocket.matches (Spec.Packet.ofRepr src dst repr).dst = true := by
    simp only [accepts, htu, Bool.and_eq_true, beq_iff_eq] at ha
    rw [hloc]
    have h1 := ha.2.1.1
    have h2 := ha.2.2
    simp only [Spec.LocalSocket.matches, ListenEndpoint.toSpec, Spec.Packet.ofRepr, h2,
      Bool.and_eq_true, beq_self_eq_true, true_and]
    cases hl : s.listenEndpoint.addr <;> simp_all
  have hck : s.checkAck cx src dst repr = .ok () := by
    simp only [checkAck, hs, hack]
    rfl
  by_cases hsyn : repr.control = .syn
  · have h0 := ackedBy_none (s := s) hack
    have hpr := process_of_syn (cx := cx) (src := src) (dst := dst) (.inl hs) hsyn hck h0
      (by simp only [transition, hs]; rfl)
    rw [hpr] at hi ⊢
    refine .of_step ?_ (Spec.step_arrive_listen_syn (rs := kept) hts hm
      (by simp [Spec.Packet.ofRepr, Spec.Seg.ofRepr, hsyn]) hack
      (by simp [Spec.Packet.ofRepr, Spec.Seg.ofRepr, hsyn]))
    generalize hs1 : ({ (s.takeMss repr).takeSynOptions repr with
      tuple := some { localEp := { addr := dst, port := repr.dstPort },
                      remoteEp := { addr := src, port := repr.srcPort } }
      localSeqNo := cx.isn
      remoteSeqNo := repr.seqNumber.add 1
      remoteLastSeq := cx.isn
      sndMax := cx.isn
      maxSndWnd := 0
      remoteLastAck := none
      state := .synReceived
      timer := Timer.setForIdle cx.now ((s.takeMss repr).takeSynOptions repr).keepAlive } :
        Socket) = s1 at hi ⊢
    generalize (s.ackedBy repr).all = all at hi ⊢
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := takeSyn_frame (s := s1) (cx := cx) hsyn all
    obtain ⟨g1, g2⟩ := takeSyn_sending_none (s := s1) (cx := cx) hack all
    have hport : s.listenEndpoint.port = repr.dstPort := by
      simp only [accepts, htu, Bool.and_eq_true, beq_iff_eq] at ha
      exact ha.2.2.symm
    have hst : (s1.takeSyn cx repr all).state = .synReceived := by simp [takeSyn, ← hs1]
    have htp : (s1.takeSyn cx repr all).tuple =
        some { localEp := { addr := dst, port := repr.dstPort },
               remoteEp := { addr := src, port := repr.srcPort } } := by simp [takeSyn, ← hs1]
    have hrx : (s1.takeSyn cx repr all).rxBuffer = s.rxBuffer := by
      simp [takeSyn, ← hs1, takeSynOptions]
    have htx : (s1.takeSyn cx repr all).txBuffer = s.txBuffer := by
      simp [takeSyn, ← hs1, takeSynOptions]
    have has : (s1.takeSyn cx repr all).assembler = s.assembler := by
      simp [takeSyn, ← hs1, takeSynOptions]
    have hle : (s1.takeSyn cx repr all).listenEndpoint = s.listenEndpoint := by
      simp [takeSyn, ← hs1, takeSynOptions]
    have hms : (s1.takeSyn cx repr all).remoteMss = (s.takeMss repr).remoteMss := by
      simp [takeSyn, ← hs1, takeSynOptions]
    have hws : (s1.takeSyn cx repr all).remoteWinScale = repr.windowScale := by
      simp [takeSyn, ← hs1, takeSynOptions]
    have hsh : (s1.takeSyn cx repr all).remoteWinShift =
        if repr.windowScale.isNone then 0 else s.remoteWinShift := by
      simp [takeSyn, ← hs1, takeSynOptions]
    have hcq : s1.closeQueued = false := by
      have h1 := (hp.closeQueued (by simp [hs])).2
      have h2 : s1.closeQueued = s.closeQueued := by
        simp only [← hs1, takeSynOptions, takeMss]; repeat' split
        all_goals rfl
      rw [h2]; cases hq : s.closeQueued <;> simp_all
    have hlen := hp.receivedEarly (.inl hs)
    subst hs1
    generalize Socket.takeSyn _ cx repr all = r at *
    simp only at f1 f2 f3 f4 f5 f6 f7 f8 f9 g1 g2
    have hnxt : r.rcvNxt = repr.seqNumber.add 1 := by
      simp [rcvNxt, f5, hrx, hlen, SeqNum.add_zero]
    exact {
      state := by rw [hst]; rfl
      closeQueued := fun _ => by
        rw [f1, hcq]
        have := hp.closeQueued (by simp [hs])
        refine ⟨?_, by simp⟩
        simp only [Tcb.synInListen, this.1]
        cases hq : s.closeQueued <;> simp_all
      endpoints := fun _ => by
        simp [Tcb.synInListen, hst, htp, Socket.localSocket, hloc, ListenEndpoint.toSpec, hport,
          Endpoint.toSpec, Spec.Packet.ofRepr]
      origin := fun _ => by
        rw [origin, hle]
        exact hp.origin (.inl hs)
      synAcked := fun _ _ => by simp [Tcb.synInListen, synAcked, hst]
      iss := fun _ _ => g1.symm
      sndUna := fun _ _ => g1.symm
      sndNxt := fun _ _ => ⟨f2.symm, .inr (.inl (f2.trans g1.symm))⟩
      sending := fun _ _ => by simp [f2, g1, g2, SeqNum.sle_refl]
      sndWnd := .inr (.inr (by simp [synAcked, hst]))
      maxSndWnd := fun _ _ => by rw [f9]; exact (Nat.zero_max _).symm
      rcvNxt := fun _ _ => hnxt.symm
      rcvWnd := fun _ _ =>
        ⟨by simp [Tcb.synInListen, rcvWnd, hst, f3, hp.rcvWndListen hs], .inr (.inl f3)⟩
      rcvWndListen := fun hx => by simp [hst] at hx
      received := by rw [hrx]; exact hp.received
      receivedEarly := fun _ => by rw [hrx]; exact hlen
      held := fun _ => (hp.held (by simp [hs])).trans
        (heldOctets_congr has hp.assemblerFits (by simp [hrx])).symm
      sendQueue := fun _ => by rw [htx]; exact hp.sendQueue (by simp [hs])
      sndMss := fun _ => by rw [hms]; exact takeMss_le_sendMssOf
      scales := fun _ hx => by simp [synAcked, hst] at hx
      scaleOffered := fun hx => by simp [hst] at hx
      scalesOffered := fun _ => by
        refine ⟨by rw [hws]; exact ofRepr_scale hr, fun hx => ?_, fun _ hx => ?_⟩
        · rw [hws] at hx; simp [hsh, hx]
        · exact absurd (f2.trans g1.symm) hx
      timeWait := fun hx => by simp [hst] at hx
      owed := by simp [abortReset, htp, hst]
      invariants := hi }
  · have hpr : s.process cx src dst repr = (s, none) := by
      apply process_of_transition (.inl hs) hck
      intro c hc
      cases hk : repr.control <;> simp_all [Control.quashPsh, transition] <;>
        rcases hc with rfl | rfl <;> rfl
    rw [hpr]
    exact .of_same h (Spec.step_arrive_listen_other hts hm
      (by simp [Spec.Packet.ofRepr, Spec.Seg.ofRepr, hrst]) hack
      (by simp [Spec.Packet.ofRepr, Spec.Seg.ofRepr, hsyn]))

/-! ## SYN-SENT (§3.10.7.3) -/

/-- Nothing held is at RCV.NXT: the assembler keeps a hole before every
range. -/
theorem contiguous_heldOctets (h : s.assembler.wellFormed = true) :
    Spec.Tcb.contiguous s.heldOctets = ([], s.heldOctets) := by
  have h0 : s.heldOctets.head?.join = none := by
    simp only [heldOctets]
    generalize hz : (s.assembler.ranges.getLast?.map (·.2)).getD 0 = z
    cases z with
    | zero => simp
    | succ n =>
      rw [List.range_succ_eq_map]
      simp only [List.map_cons, List.head?_cons, Option.join_some]
      rw [ite_eq_right]
      intro hx
      obtain ⟨r, hr, hro⟩ := List.any_eq_true.mp hx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hro
      have : ∀ (cs : List Contig) (pos : Nat), cs.all (fun c => c.data > 0 && c.hole > 0) = true →
          ∀ r ∈ Assembler.ranges.go pos cs, 0 < r.1 := by
        intro cs
        induction cs with
        | nil => simp [Assembler.ranges.go]
        | cons c rest ih =>
          intro pos hc r hr
          simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hc
          simp only [Assembler.ranges.go, List.mem_cons] at hr
          rcases hr with rfl | hr
          · simp only; omega
          · exact ih _ hc.2 r hr
      simp only [Assembler.wellFormed, Bool.and_eq_true] at h
      have := this _ _ h.2 r hr
      omega
  cases hh : s.heldOctets with
  | nil => rfl
  | cons a rest =>
    simp only [hh, List.head?_cons, Option.join_some] at h0
    subst h0
    rfl

/-- `checkAck`'s test of an ACK in SYN-SENT is the spec's, though it asks for
ISS + 1 itself, where §3.10.7.3 gives bounds: SND.NXT is the ISS or the one
after it. -/
theorem badAck_eq (h : RelatedParts s t) (hs : s.state = .synSent) (a : SeqNum) :
    t.badAck a = !s.acksSyn a := by
  have hu := h.iss (by simp [hs]) (by simp [synAcked, hs])
  obtain ⟨hn, hx⟩ := h.sndNxt (by simp [hs]) (by simp [hs])
  have e := SeqNum.add_dist s.localSeqNo a
  have hd := SeqNum.dist_lt s.localSeqNo a
  generalize SeqNum.dist s.localSeqNo a = d at e hd
  subst e
  have hle : ∀ x y : SeqNum, SeqNum.sle x y = decide (SeqNum.dist x y ≤ 2 ^ 31) := fun x y => by
    rw [Bool.eq_iff_iff, SeqNum.sle_iff_dist]; simp
  simp only [Tcb.badAck, acksSyn, hu, hn, hle, SeqNum.slt_eq, bne, SeqNum.beq_eq]
  rw [Bool.eq_iff_iff]
  rcases hx with hx | hx | hx
  · simp [synAcked, hs] at hx
  · simp only [hx, SeqNum.dist_self]
    simp
    omega
  · simp only [hx, SeqNum.dist_add_self, SeqNum.dist_add_add, Bool.or_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false']
    omega

/-- The segments owed are not read in a state with a connection. -/
theorem RelatedParts.owedAny (h : RelatedParts s t) (hs : s.state ≠ .closed)
    (owed : List Spec.Packet) : RelatedParts s { t with owed } :=
  have : s.abortReset = [] := by simp only [abortReset]; split <;> simp [hs]
  { h with owed := by simp [this] }

/-- The RST that answers a segment is the one the spec owes. -/
theorem rstReply_toSpec {a : SeqNum} (ha : repr.ackNumber = some a) :
    (rstReply src dst repr).toSpec = (Spec.Packet.ofRepr src dst repr).resetFor a := by
  simp [rstReply, reply, Packet.toSpec, Spec.Packet.ofRepr, Spec.Packet.resetFor, Spec.Seg.ofRepr,
    ha]

/-- An RST in SYN-SENT that is taken: CLOSED. -/
theorem refines_deleted (h : RelatedParts s t) (hs : s.state = .synSent)
    (hi : ({ s with state := .closed, tuple := none } : Socket).invariants.all (·.2) = true) :
    RelatedParts { s with state := .closed, tuple := none } t.deleted :=
  relatedParts_closed rfl rfl rfl
    ((RingBuffer.contents_eq_nil h.rxWellFormed).mpr (h.received_nil (.inr (.inl hs)))).symm
    (by simp [abortReset]) hi

/-- A SYN in SYN-SENT that is taken: ESTABLISHED if it acknowledges ours, and
SYN-RECEIVED if not. -/
theorem refines_synSent_syn (h : RelatedParts s t) (hs : s.state = .synSent)
    (hr : repr.received = true) (hc : repr.control = .syn)
    (ha : ∀ a, repr.ackNumber = some a → s.acksSyn a = true)
    {s1 r : Socket} {all fin : Bool}
    (ht : s.transition cx src dst repr .syn fin = .ok s1) (hrs : r = s1.takeSyn cx repr all)
    (hi : r.invariants.all (·.2) = true) :
    RelatedParts r
      ({ t.synInSynSent kept (.ofRepr src dst repr) with
          state := if repr.ackNumber.isSome then .established else .synReceived
          sndUna := repr.ackNumber.getD t.iss, synAcked := repr.ackNumber.isSome,
          sendQueue := t.sendQueue }.takeWindow
        repr.windowLen.toNat repr.seqNumber (repr.ackNumber.getD t.iss)) := by
  have hc' : s.state ≠ .closed := by simp [hs]
  have hl : s.state ≠ .listen := by simp [hs]
  have hsa : s.synAcked = false := by simp [synAcked, hs]
  obtain ⟨tp, htu⟩ := h.tuple_isSome hc' hl
  obtain ⟨hn, hx⟩ := h.sndNxt hc' hl
  simp only [hsa, Bool.false_eq_true, false_or] at hx
  have hu := h.iss hc' hsa
  have hlen := h.received_nil (.inr (.inl hs))
  obtain ⟨hm1, hm2⟩ := takeMss_send s repr
  have hmm : (s.takeMss repr).sndMax = s.sndMax ∧ (s.takeMss repr).closeQueued = s.closeQueued := by
    simp only [takeMss]; repeat' split
    all_goals exact ⟨rfl, rfl⟩
  have hres : ((s.takeMss repr).takeSynOptions repr).resumeAfterSyn repr = s.sndMax := by
    simp only [resumeAfterSyn, takeSynOptions, hm1, hmm.1]
    cases hk : repr.ackNumber with
    | none =>
      rcases hx with hx | hx
      · simp [hx]
      · simp only [hx, Option.isNone_none, Bool.true_and, beq_iff_eq]
        split
        · rename_i h1; exact h1.symm
        · rfl
    | some a =>
      have := ha a hk
      simp only [acksSyn, Bool.and_eq_true, bne_iff_ne] at this
      rcases hx with hx | hx
      · exact absurd hx this.2
      · simp [hx]
  simp only [transition, hs, pure, Except.pure, Except.ok.injEq, hres] at ht
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := takeSyn_frame (s := s1) (cx := cx) hc all
  rw [← hrs] at f1 f2 f3 f4 f5 f6 f7 f8 f9
  have hst : r.state = if repr.ackNumber.isSome then .established else .synReceived := by
    simp [hrs, takeSyn, ← ht]
  have htp : r.tuple = s.tuple := by simp [hrs, takeSyn, ← ht, takeSynOptions]
  have hrx : r.rxBuffer = s.rxBuffer := by simp [hrs, takeSyn, ← ht, takeSynOptions]
  have htx : r.txBuffer = s.txBuffer := by simp [hrs, takeSyn, ← ht, takeSynOptions]
  have has : r.assembler = s.assembler := by simp [hrs, takeSyn, ← ht, takeSynOptions]
  have hle : r.listenEndpoint = s.listenEndpoint := by simp [hrs, takeSyn, ← ht, takeSynOptions]
  have hms : r.remoteMss = (s.takeMss repr).remoteMss := by
    simp [hrs, takeSyn, ← ht, takeSynOptions]
  have hws : r.remoteWinScale = repr.windowScale := by simp [hrs, takeSyn, ← ht, takeSynOptions]
  have hsh : r.remoteWinShift = if repr.windowScale.isNone then 0 else s.remoteWinShift := by
    simp [hrs, takeSyn, ← ht, takeSynOptions]
  have hs1 : s1.localSeqNo = s.localSeqNo ∧ s1.remoteLastSeq = s.sndMax ∧ s1.sndMax = s.sndMax ∧
      s1.closeQueued = s.closeQueued ∧ s1.remoteLastAck = some repr.seqNumber ∧
      s1.advertisedEdge = (repr.seqNumber.add 1).add s.remoteLastWin.toNat ∧
      s1.remoteSeqNo = repr.seqNumber.add 1 ∧ s1.maxSndWnd = s.maxSndWnd := by
    have hmw : (s.takeMss repr).maxSndWnd = s.maxSndWnd := by
      simp only [takeMss]; repeat' split
      all_goals rfl
    simp [← ht, takeSynOptions, hm1, hmm, hmw, takeMss_remoteLastWin]
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := hs1
  -- SND.UNA is what the SYN acknowledges, and nothing is left to resend.
  have hsend : r.localSeqNo = repr.ackNumber.getD s.localSeqNo ∧ r.remoteLastSeq = s.sndMax := by
    obtain ⟨u1, u2⟩ :=
      updateTimers_sending (s := s1.takeAck cx repr 0) (cx := cx) (repr := repr) 0 all
    rw [hrs, takeSyn, u1, u2]
    cases hk : repr.ackNumber with
    | none =>
      obtain ⟨v1, v2⟩ := takeAck_none s1 cx repr 0 (currentAck_none hk)
      exact ⟨v1.trans e1, v2.trans e2⟩
    | some a =>
      have hx' := ha a hk
      simp only [acksSyn, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hx'
      have ham : s.sndMax = a := by
        rcases hx with hx | hx
        · exact absurd hx hx'.2
        · rw [hx, hx'.1]
      obtain ⟨v1, v2⟩ := takeAck_some s1 cx repr 0 (a := a) (currentAck_some hk (by
        rw [e1, hx'.1, SeqNum.dist_add _ (by decide)]; decide))
      refine ⟨v1, v2.trans ?_⟩
      rw [e2, ham, SeqNum.slt_irrefl]; rfl
  obtain ⟨g1, g2⟩ := hsend
  rw [e1] at f8
  rw [e3] at f2
  rw [e4] at f1
  rw [e5] at f3
  rw [e6] at f4
  rw [e7] at f5
  rw [e8] at f9
  have hnxt : r.rcvNxt = repr.seqNumber.add 1 := by
    simp [rcvNxt, f5, hrx, hlen, SeqNum.add_zero]
  have hw16 := s.remoteLastWin.toNat_lt
  have hwnd : t.rcvWnd = s.remoteLastWin.toNat := by
    rw [(h.rcvWnd hc' hl).1]; simp [rcvWnd, hs]
  have hcl : r.state ≠ .closed := by rw [hst]; split <;> simp
  have hns : r.state ≠ .synSent := by rw [hst]; split <;> simp
  have hack : r.synAcked = repr.ackNumber.isSome := by
    simp only [synAcked, hst]; cases repr.ackNumber <;> simp
  have hcq : s.closeQueued = false := by
    have := (h.closeQueued hc').2
    cases hq : s.closeQueued <;> simp_all
  have hoff : repr.ackNumber.isSome = true → s.sndMax ≠ s.localSeqNo := by
    intro hk
    obtain ⟨a, hk⟩ := Option.isSome_iff_exists.mp hk
    have := ha a hk
    simp only [acksSyn, Bool.and_eq_true, bne_iff_ne] at this
    exact this.2
  have hps := ofRepr_scale (src := src) (dst := dst) hr
  exact {
    state := by rw [hst]; simp only [Tcb.takeWindow]; cases repr.ackNumber <;> rfl
    closeQueued := fun _ => by
      rw [f1, hcq]
      exact ⟨(h.closeQueued hc').1.trans hcq, by simp⟩
    endpoints := fun _ => by
      obtain ⟨h1, h2⟩ := h.endpoints hc'
      have hrl : r.state ≠ .listen := by rw [hst]; split <;> simp
      simp only [hl, ite_false] at h2
      simp only [Tcb.takeWindow, Tcb.synInSynSent, hrl, ite_false, Socket.localSocket, htp, hle]
      exact ⟨h1, h2⟩
    origin := fun _ => by
      rw [origin, hle]
      exact h.origin (.inr (.inl hs))
    synAcked := fun _ _ => hack.symm
    iss := fun _ hx => by
      rw [hack] at hx
      have : repr.ackNumber = none := by simpa using hx
      rw [g1, this]; exact hu
    sndUna := fun _ _ => by rw [g1, ← hu]; rfl
    sndNxt := fun _ _ => by
      refine ⟨hn.trans f2.symm, ?_⟩
      rw [hack, f2, g1]
      cases repr.ackNumber with
      | none => exact .inr hx
      | some a => exact .inl rfl
    sending := fun _ _ => by
      rw [f2, g1, g2]
      refine ⟨?_, SeqNum.sle_refl _⟩
      cases hk : repr.ackNumber with
      | none =>
        rcases hx with hx | hx
        · rw [hx]; exact SeqNum.sle_refl _
        · rw [hx]; exact SeqNum.sle_add _ (by decide)
      | some a =>
        have hx' := ha a hk
        simp only [acksSyn, Bool.and_eq_true, beq_iff_eq] at hx'
        rcases hx with hx | hx
        · exact absurd hx (hoff (by simp [hk]))
        · rw [hx, hx'.1]; exact SeqNum.sle_refl _
    sndWnd := ⟨f6.symm, f7.symm, by rw [f8, ← hu]; rfl⟩
    maxSndWnd := fun _ _ => by rw [f9, ← h.maxSndWnd hc' hl]; rfl
    rcvNxt := fun _ _ => hnxt.symm
    rcvWnd := fun _ _ => by
      refine ⟨?_, .inr (.inr ?_)⟩
      · simp only [Tcb.takeWindow, Tcb.synInSynSent, hwnd, rcvWnd, beq_iff_eq, hns, ite_false, f3,
          Option.isSome_some, ite_true, hnxt, f4]
        exact (SeqNum.dist_add _ (by omega)).symm
      · rw [hnxt, f4]; exact SeqNum.sle_add _ (by omega)
    rcvWndListen := fun hx => by rw [hst] at hx; split at hx <;> simp at hx
    received := by rw [hrx]; exact h.received
    receivedEarly := fun _ => by rw [hrx]; exact hlen
    held := fun _ => (h.held hc').trans
      (heldOctets_congr has h.assemblerFits (by simp [hrx])).symm
    sendQueue := fun _ => by rw [htx]; exact h.sendQueue hc'
    sndMss := fun _ => by rw [hms]; exact takeMss_le_sendMssOf
    scales := fun _ hx => by
      rw [hack] at hx
      have ho := h.scaleOffered hs (hoff hx)
      simp only [Tcb.sndShift, Tcb.rcvShift, Tcb.takeWindow, Tcb.synInSynSent, hps, ho, hws, hsh]
      cases repr.windowScale <;> simp
    scaleOffered := fun hx => absurd hx hns
    scalesOffered := fun hx => by
      refine ⟨by rw [hws]; exact hps, fun hx => ?_, fun hx hy => ?_⟩
      · rw [hws] at hx; simp [hsh, hx]
      · have hk : repr.ackNumber = none := by
          cases hk : repr.ackNumber <;> simp_all
        rw [hws] at hx
        rw [f2, g1, hk] at hy
        have : repr.windowScale.isNone = false := by cases hw : repr.windowScale <;> simp_all
        rw [hsh, this]
        exact h.scaleOffered hs hy
    timeWait := fun hx => by rw [hst] at hx; split at hx <;> simp at hx
    owed := by
      have : r.abortReset = [] := by simp only [abortReset]; split <;> simp [hcl]
      simp [this]
    invariants := hi }

/-- SEGMENT ARRIVES in SYN-SENT refines §3.10.7.3. -/
theorem refines_process_synSent (hcap : s.txBuffer.capacity ≤ 2 ^ 30) (h : s.Refines t)
    (hs : s.state = .synSent) (ha : s.accepts src dst repr = true) (hr : repr.received = true) :
    Simulates t (processLabels cx src dst repr (s.process cx src dst repr).2)
      (s.process cx src dst repr).1 := by
  have hp := refines_iff.mp h
  have hts : t.state = .synSent := by rw [hp.state, hs]; rfl
  have hc : s.state ≠ .closed := by simp [hs]
  have hl : s.state ≠ .listen := by simp [hs]
  have hi := (LStep.process (cx := cx) ha hr).invariants hcap hp.invariants
  have hb := badAck_eq hp hs
  obtain ⟨tp, htp⟩ := hp.tuple_isSome hc hl
  have hm : t.receives (.ofRepr src dst repr) = true := by
    obtain ⟨h1, h2⟩ := hp.endpoints hc
    simp only [accepts, htp, Bool.and_eq_true, beq_iff_eq] at ha
    obtain ⟨-, ⟨⟨h3, h4⟩, h5⟩, h6⟩ := ha
    simp only [hl, ite_false, htp, Option.map_some] at h2
    simp only [Socket.localSocket, htp] at h1
    simp [Tcb.receives, Tcb.localEndpoint, h1, h2, Endpoint.toSpec, Spec.Packet.ofRepr, h3, h4,
      h5, h6]
  -- An unacceptable ACK, with no RST, draws one.
  have reset : ∀ a, repr.ackNumber = some a → s.acksSyn a = false → repr.control ≠ .rst →
      s.checkAck cx src dst repr = .error (s, some (rstReply src dst repr)) →
      Simulates t (processLabels cx src dst repr (s.process cx src dst repr).2)
        (s.process cx src dst repr).1 := by
    intro a hk hx hrst hck
    rw [process_of_checkAck hck]
    obtain ⟨owed, ho⟩ := Spec.step_transmit_owed (rs := kept) (t := t) (now := cx.now)
      (p := (rstReply src dst repr).toSpec) (q := (Spec.Packet.ofRepr src dst repr).resetFor a)
      (by rw [rstReply_toSpec hk]; simp [Spec.Packet.pays])
    refine ⟨{ t with owed }, refines_iff.mpr (hp.owedAny hc owed), ?_⟩
    exact .cons (Spec.step_arrive_synSent_badAck hts hm hk (by rw [hb, hx]; rfl)
      (by simp [Spec.Packet.ofRepr, Spec.Seg.ofRepr, hrst])) (.single ho)
  -- A segment `checkAck` drops leaves both sides as they were.
  have dropped : s.process cx src dst repr = (s, none) →
      Spec.Step kept t (label cx.now (.arrive (.ofRepr src dst repr) cx.isn)) t →
      Simulates t (processLabels cx src dst repr (s.process cx src dst repr).2)
        (s.process cx src dst repr).1 := by
    intro hpr hst
    rw [hpr]
    exact .of_same h hst
  -- One `transition` drops: neither a SYN nor an RST.
  have other : repr.control ≠ .rst → repr.control ≠ .syn → s.checkAck cx src dst repr =
      .error (s, none) → (∀ a, repr.ackNumber = some a → s.acksSyn a = true) →
      Simulates t (processLabels cx src dst repr (s.process cx src dst repr).2)
        (s.process cx src dst repr).1 := fun hrst hsyn hck hx =>
    dropped (process_of_checkAck hck) (Spec.step_arrive_synSent_other hts hm
      (fun a hk => by rw [hb, hx a hk]; rfl)
      (by simp [Spec.Packet.ofRepr, Spec.Seg.ofRepr, hrst])
      (by simp [Spec.Packet.ofRepr, Spec.Seg.ofRepr, hsyn]))
  cases hk : repr.control with
  | none | psh | fin =>
    cases hak : repr.ackNumber with
    | none =>
      exact other (by simp [hk]) (by simp [hk]) (by simp only [checkAck, hs, hk, hak]; rfl)
        (by simp [hak])
    | some a =>
      cases hx : s.acksSyn a with
      | true =>
        exact other (by simp [hk]) (by simp [hk])
          (by simp only [checkAck, hs, hk, hak, hx, ite_true]; rfl) (by simp [hak, hx])
      | false =>
        exact reset a hak hx (by simp [hk])
          (by simp only [checkAck, hs, hk, hak, hx, Bool.false_eq_true, ite_false]; rfl)
  | rst =>
    have hrst : (Spec.Packet.ofRepr src dst repr).seg.rst = true := by
      simp [Spec.Packet.ofRepr, Spec.Seg.ofRepr, hk]
    cases hak : repr.ackNumber with
    | none =>
      exact dropped (process_of_checkAck (by simp only [checkAck, hs, hk, hak]; rfl))
        (Spec.step_arrive_synSent_rstNoAck hts hm hak hrst)
    | some a =>
      cases hx : s.acksSyn a with
      | false =>
        exact dropped (process_of_checkAck (by simp only [checkAck, hs, hk, hak, hx]; rfl))
          (Spec.step_arrive_synSent_badRst hts hm hak (by rw [hb, hx]; rfl) hrst)
      | true =>
        have hpr : s.process cx src dst repr =
            ({ s with state := .closed, tuple := none }, none) := by
          apply process_of_transition (.inr hs) (by simp only [checkAck, hs, hk, hak, hx]; rfl)
          intro c hc
          have : c = .rst := by simpa [hk, Control.quashPsh] using hc
          subst this
          simp only [transition, hs]; rfl
        rw [hpr] at hi ⊢
        exact .of_step (refines_deleted hp hs hi)
          (Spec.step_arrive_synSent_rst hts hm hak (by rw [hb, hx]; rfl) hrst)
  | syn =>
    have hsyn : (Spec.Packet.ofRepr src dst repr).seg.syn = true := by
      simp [Spec.Packet.ofRepr, Spec.Seg.ofRepr, hk]
    have hrst : (Spec.Packet.ofRepr src dst repr).seg.rst = false := by
      simp [Spec.Packet.ofRepr, Spec.Seg.ofRepr, hk]
    have hu : t.iss = s.localSeqNo := hp.iss hc (by simp [synAcked, hs])
    cases hak : repr.ackNumber with
    | none =>
      have hpr := process_of_syn (cx := cx) (src := src) (dst := dst) (.inr hs) hk
        (by simp only [checkAck, hs, hk, hak]; rfl) (ackedBy_none hak)
        (by simp only [transition, hs]; rfl)
      rw [hpr] at hi ⊢
      refine .of_step ?_ (Spec.step_arrive_synSent_syn (rs := kept) hts hm hak hrst hsyn)
      have := refines_synSent_syn (cx := cx) (src := src) (dst := dst) hp hs hr hk (by simp [hak])
        (fin := (s.ackedBy repr).ofFin) (by simp only [transition, hs]; rfl) rfl hi
      have h1 : t.synAcked = false := by rw [hp.synAcked hc hl]; simp [synAcked, hs]
      have h2 : t.sndUna = t.iss := (hp.sndUna hc hl).trans hu.symm
      refine Eq.mp (congrArg (RelatedParts _) ?_) this
      simp only [Tcb.synInSynSent, hak, h1, h2]
      rfl
    | some a =>
      cases hx : s.acksSyn a with
      | false =>
        exact reset a hak hx (by simp [hk])
          (by simp only [checkAck, hs, hk, hak, hx]; rfl)
      | true =>
        have hau : a = s.localSeqNo.add 1 := by
          simp only [acksSyn, Bool.and_eq_true, beq_iff_eq] at hx; exact hx.1
        have hpr := process_of_syn (cx := cx) (src := src) (dst := dst) (.inr hs) hk
          (by simp only [checkAck, hs, hk, hak, hx]; rfl)
          (ackedBy_syn (by simp [hs, sentFlags]) (by simp [hs, sentFlags]) (hau ▸ hak)).1
          (by simp only [transition, hs]; rfl)
        rw [hpr] at hi ⊢
        have hwf : s.assembler.wellFormed = true := (invariants_iff.mp hp.invariants).2.1
        refine .of_step ?_ (Spec.step_arrive_synSent_synAck (rs := kept) (by decide) hts hm hak
          (by rw [hb, hx]; rfl) hrst hsyn (by simp [Spec.Packet.ofRepr, Spec.Seg.ofRepr, hk])
          (by rw [hp.held hc]; exact contiguous_heldOctets hwf))
        have := refines_synSent_syn (cx := cx) (src := src) (dst := dst) hp hs hr hk
          (by intro b hb'; rw [hak] at hb'; cases hb'; exact hx)
          (fin := (s.ackedBy repr).ofFin) (by simp only [transition, hs]; rfl) rfl hi
        refine Eq.mp (congrArg (RelatedParts _) ?_) this
        simp only [Tcb.synInSynSent, hak, hu, hau, SeqNum.dist_self]
        rfl

end Smollet.TCP.Socket
