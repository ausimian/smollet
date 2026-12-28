import Smollet.Spec.Send
import Smollet.TCP.Invariants.QueuedData
import Smollet.TCP.Refinement.Reply
import Smollet.TCP.Refinement.Sent

/-!
# Sending refines the spec

`refines_dispatch` covers the segment `dispatch` sends, after the timers
(`refines_prepare`). `Built` is what `prepare` says of that segment. For each kind
of segment there is a theorem that the spec allows it: `emitSyn_mem`,
`emitSynAck_mem`, `emit_connected` for what goes once connected, and
`step_abortReset` for the RST of an abort. `RelatedParts.afterSend` says that the
relation holds once the segment has gone.
-/

set_option experimental.vcgen true

namespace Smollet.SeqNum

/-- The later of two numbers less than 2³¹ after `u`. -/
theorem dist_max {u a b : SeqNum} (ha : dist u a < 2 ^ 31) (hb : dist u b < 2 ^ 31) :
    dist u (a.max b) = Max.max (dist u a) (dist u b) := by
  have ea := add_dist u a
  have eb := add_dist u b
  generalize dist u a = x at ha ea ⊢
  generalize dist u b = y at hb eb ⊢
  subst ea eb
  simp only [SeqNum.max, sgt_eq, dist_add_add, decide_eq_true_eq]
  split <;> rw [dist_self_add] <;> omega

theorem eq_of_dist {u a b : SeqNum} (h : dist u a = dist u b) : a = b := by
  rw [← add_dist u a, h, add_dist]

/-- Order after `u` is the order of the distances. -/
theorem sle_of_dist {u a b : SeqNum} (h : dist u a ≤ dist u b) (hb : dist u b < 2 ^ 31) :
    sle a b = true := by
  have ea := add_dist u a
  have eb := add_dist u b
  generalize dist u a = x at h ea
  generalize dist u b = y at h hb eb
  subst ea eb
  rw [sle_iff_dist, dist_add_add]
  omega

end Smollet.SeqNum

namespace Smollet.TCP.Socket

open Smollet.Storage Std.WP
open Smollet.Spec (kept Steps Tcb)
open Smollet.Wire (Control)

variable {s : Socket} {t : Tcb} {cx : Context} {sent : Sent}

/-! ## What `afterSend` changes -/

/-- Just past the segment. -/
def Sent.last (sent : Sent) : SeqNum :=
  sent.packet.segment.seqNumber.add sent.packet.segment.segmentLen

/-- While there is a connection `afterSend` changes these fields alone. A close
timer is left running, and sending resumes where it was or after the segment. -/
theorem afterSend_eq (hc : s.state ≠ .closed) :
    ∃ tm ls rt pf ed, s.afterSend cx sent = { s with
        timer := tm, ackDelayTimer := .idle, pendingFastRetransmit := pf
        sndMax := s.sndMax.max sent.last, advertisedEdge := ed
        remoteLastAck := sent.packet.segment.ackNumber
        remoteLastWin := sent.packet.segment.windowLen, remoteLastSeq := ls, rtte := rt } ∧
      (ls = s.remoteLastSeq ∨ ls = s.remoteLastSeq.max sent.last) ∧
      ∀ e, s.timer = .close e → tm = .close e := by
  have hc' : (s.state == .closed) = false := by simpa using hc
  unfold afterSend
  simp only [Id.run, pure, hc']
  repeat' split
  all_goals first
    | (refine ⟨_, _, _, _, _, rfl, ?_, ?_⟩
       · first
           | exact Or.inl rfl
           | exact Or.inr rfl
       · intro e he
         simp only [he, Timer.rewindKeepAlive, Timer.rewindZeroWindowProbe, Timer.setForRetransmit])
    | contradiction

/-- After its RST an aborted socket has no peer. -/
theorem afterSend_closed (hc : s.state = .closed) (hp : sent.isZeroWindowProbe = false)
    (hk : sent.isKeepAlive = false) : (s.afterSend cx sent).tuple = none := by
  unfold afterSend
  simp only [Id.run, pure, hp, hk, hc, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  repeat' split
  all_goals rfl

/-- The TCB once a segment has gone: SND.NXT covers it, RCV.WND is what it
offered, and a SYN sets our window scale. -/
def sentTcb (t : Tcb) (s' : Socket) (o : Option Nat) : Tcb :=
  { t with sndNxt := s'.sndMax, rcvWnd := s'.rcvWnd, ourScale := o }

/-- The relation holds after a segment has gone. The window and the scale are the
SYN's business and the ACK's, so they are left to the caller. -/
theorem RelatedParts.afterSend (h : RelatedParts s t) (hcap : s.txBuffer.capacity ≤ 2 ^ 30)
    (hc : s.state ≠ .closed) (hl : s.state ≠ .listen)
    (hlast : SeqNum.dist s.localSeqNo sent.last < 2 ^ 31)
    (hopen : s.synAcked = true ∨ sent.last = s.localSeqNo.add 1)
    {o : Option Nat}
    (ho : s.synAcked = true ∧ o = t.ourScale ∨ s.state = .synSent ∧ o = some s.remoteWinShift.toNat ∨
      s.state = .synReceived ∧ (s.remoteWinScale.isSome = true → o = some s.remoteWinShift.toNat))
    (hi : (s.afterSend cx sent).invariants.all (·.2) = true) :
    RelatedParts (s.afterSend cx sent) (sentTcb t (s.afterSend cx sent) o) := by
  have hu := h.una_sle_sndMax hcap hc hl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, -⟩ := invariants_iff.mp h.invariants
  have h11 := (sentFitsQueue_iff s).mp h11
  simp only [hc, hl, false_or] at h11
  have hlen := Nat.le_trans (RingBuffer.len_le_capacity h.txWellFormed) hcap
  have hun : unackedControl s.state ≤ 2 := by cases s.state <;> decide
  have hm : SeqNum.dist s.localSeqNo s.sndMax < 2 ^ 31 := by omega
  obtain ⟨hs1, hs2⟩ := h.sending hc hl
  have hsm := SeqNum.dist_max hm hlast
  obtain ⟨tm, ls, rt, pf, ed, he, hls, htm⟩ := afterSend_eq (cx := cx) (sent := sent) hc
  rw [he] at hi ⊢
  refine { h with
    sndNxt := fun _ _ => ⟨rfl, ?_⟩
    sending := fun _ _ => ?_
    rcvWnd := fun _ _ => rfl
    rcvWndListen := fun hx => absurd hx hl
    scales := fun h1 h2 => ?_
    scaleOffered := fun hs _ => ?_
    scalesOffered := fun hs => ?_
    timeWait := fun hw => ?_
    owed := ?_
    invariants := hi }
  -- SND.NXT, before our SYN is acknowledged.
  · rcases hopen with hop | hop
    · exact Or.inl hop
    · rcases (h.sndNxt hc hl).2 with h2 | h2 | h2
      · exact Or.inl h2
      all_goals
        refine Or.inr (Or.inr (SeqNum.eq_of_dist (u := s.localSeqNo) ?_))
        change SeqNum.dist s.localSeqNo (s.sndMax.max sent.last) = _
        rw [hsm, hop, h2]
        simp only [SeqNum.dist_self, SeqNum.dist_self_add]
        omega
  -- Where sending resumes.
  · have hseq : SeqNum.dist s.localSeqNo s.remoteLastSeq ≤ SeqNum.dist s.localSeqNo s.sndMax := by
      obtain ⟨-, -, -, -, h5, -⟩ := invariants_iff.mp h.invariants
      have h5 := (sendSequence_iff (by omega)).mp h5
      obtain ⟨tp, htp⟩ := h.tuple_isSome hc hl
      simp only [SendBound, htp, reduceCtorEq, false_or] at h5
      have := controlAllowance_le s.state
      have e1 := SeqNum.add_dist s.localSeqNo s.remoteLastSeq
      have e2 := SeqNum.add_dist s.localSeqNo s.sndMax
      generalize SeqNum.dist s.localSeqNo s.remoteLastSeq = x at h5 e1 ⊢
      generalize SeqNum.dist s.localSeqNo s.sndMax = y at hm e2 ⊢
      rw [← e1, ← e2, SeqNum.sle_iff_dist, SeqNum.dist_add_add] at hs2
      omega
    change SeqNum.sle s.localSeqNo ls = true ∧ SeqNum.sle ls (s.sndMax.max sent.last) = true
    have hd : SeqNum.dist s.localSeqNo ls ≤ SeqNum.dist s.localSeqNo (s.sndMax.max sent.last) := by
      rw [hsm]
      rcases hls with rfl | rfl
      · omega
      · rw [SeqNum.dist_max (by omega) hlast]; omega
    have hb : SeqNum.dist s.localSeqNo (s.sndMax.max sent.last) < 2 ^ 31 := by rw [hsm]; omega
    exact ⟨(SeqNum.sle_iff_dist _ _).mpr (by omega), SeqNum.sle_of_dist hd hb⟩
  -- The window scale.
  · have := h.scales h1 h2
    rcases ho with ⟨-, rfl⟩ | ⟨hs, -⟩ | ⟨hs, -⟩
    · exact this
    · simp [synAcked, hs] at h2
    · simp [synAcked, hs] at h2
  · rcases ho with ⟨h2, -⟩ | ⟨-, h2⟩ | ⟨h2, -⟩
    · have hs : s.state = .synSent := hs
      simp [synAcked, hs] at h2
    · exact h2
    · exact absurd (h2.symm.trans hs) (by decide)
  · have hs : s.state = .synReceived := hs
    obtain ⟨h1, h2, -⟩ := h.scalesOffered hs
    refine ⟨h1, h2, fun hw _ => ?_⟩
    rcases ho with ⟨h2, -⟩ | ⟨h2, -⟩ | ⟨-, h2⟩
    · simp [synAcked, hs] at h2
    · exact absurd (h2.symm.trans hs) (by decide)
    · exact h2 hw
  · have := h.timeWait hw
    cases ht : s.timer <;> simp only [ht] at this
    rw [htm _ ht]
    exact this
  · intro p hp
    simp only [abortReset] at hp
    split at hp <;> simp_all

/-! ## The segment, as the spec sees it -/

theorem step_emit {p : Spec.Packet} {t' : Tcb} (hs : t.sends p = true)
    (he : t' ∈ t.emit kept p.seg) : Spec.Step kept t (label cx.now (.transmit p)) t' := by
  simp only [Spec.Step, label, Spec.next, Tcb.transmit, hs, ↓reduceIte]
  exact List.mem_append_right _ he

/-- SND.NXT after a SYN, sent before or not. -/
theorem sndMax_syn (hn : s.sndMax = s.localSeqNo ∨ s.sndMax = s.localSeqNo.add 1) :
    s.sndMax.max (s.localSeqNo.add 1) = s.localSeqNo.add 1 := by
  refine SeqNum.eq_of_dist (u := s.localSeqNo) ?_
  have h1 : SeqNum.dist s.localSeqNo (s.localSeqNo.add 1) = 1 := SeqNum.dist_add _ (by decide)
  rcases hn with hn | hn <;> rw [hn, SeqNum.dist_max] <;> simp only [h1, SeqNum.dist_self] <;> decide

/-- Our SYN. -/
theorem emitSyn_mem (h : RelatedParts s t) (hs : s.state = .synSent) {seg : Wire.TcpRepr}
    (ho : Opening s seg) (hw : s.remoteLastWin.toNat ≤ seg.windowLen.toNat) :
    { t with sndNxt := s.localSeqNo.add 1, rcvWnd := seg.windowLen.toNat,
             ourScale := some s.remoteWinShift.toNat } ∈ t.emit kept (.ofRepr seg) := by
  have hc : s.state ≠ .closed := by simp [hs]
  have hl : s.state ≠ .listen := by simp [hs]
  simp only [Opening, hs] at ho
  obtain ⟨h1, h2, h3, -, h5, h6⟩ := ho
  have hts : t.state = .synSent := by rw [h.state, hs]; rfl
  have hiss := h.iss hc (by simp [synAcked, hs])
  have hrw : t.rcvWnd = s.remoteLastWin.toNat := by rw [h.rcvWnd hc hl]; simp [rcvWnd, hs]
  have h14 := h.roomOk.shift
  have hempty : ByteArray.empty.toList = [] := by rw [ByteArray.toList_eq_bytes]; rfl
  have hfirst : (t.sndNxt == t.iss || some s.remoteWinShift.toNat == t.ourScale) = true := by
    rw [(h.sndNxt hc hl).1, hiss]
    by_cases hn : s.sndMax = s.localSeqNo
    · simp [hn]
    · simp [h.scaleOffered hs hn]
  rw [hiss] at hfirst
  simp [Tcb.emit, Spec.Seg.ofRepr, hts, h1, Tcb.emitSyn, h2, h3, h5, h6, hempty, hiss, hrw, h14,
    Nat.max_eq_right hw, -Bool.or_eq_true, hfirst]

theorem sat16_eq (n : Nat) : (sat16 n).toNat = min n 65535 := by
  simp only [sat16, Nat.toUInt16_eq, UInt16.toNat_ofNat']
  omega

/-- Our SYN,ACK. -/
theorem emitSynAck_mem (h : RelatedParts s t) (hs : s.state = .synReceived) {seg : Wire.TcpRepr}
    (ho : Opening s seg) :
    { t with sndNxt := s.localSeqNo.add 1, rcvWnd := max s.room seg.windowLen.toNat
             ourScale := if t.peerScale.isSome then some s.remoteWinShift.toNat else t.ourScale } ∈
      t.emit kept (.ofRepr seg) := by
  have hc : s.state ≠ .closed := by simp [hs]
  have hl : s.state ≠ .listen := by simp [hs]
  simp only [Opening, hs] at ho
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ho
  have hts : t.state = .synReceived := by rw [h.state, hs]; rfl
  have hack : t.synAcked = false := by rw [h.synAcked hc hl]; simp [synAcked, hs]
  have hiss := h.iss hc (by simp [synAcked, hs])
  have hrw : t.rcvWnd = s.room := by rw [h.rcvWnd hc hl, rcvWnd_eq (by simp [hs])]
  have hrn := h.rcvNxt hc hl
  have h14 := h.roomOk.shift
  have hroom := h.roomOk.window
  have hempty : ByteArray.empty.toList = [] := by rw [ByteArray.toList_eq_bytes]; rfl
  obtain ⟨p1, p2, p3⟩ := h.scalesOffered hs
  have hsn := (h.sndNxt hc hl).1
  have hw : seg.windowLen.toNat = 65535 ∨
      seg.windowLen.toNat ≠ 65535 ∧ ¬seg.windowLen.toNat + 1 ≤ s.room := by
    rw [h4, sat16_eq]; omega
  have hfirst : s.remoteWinScale.isSome = true →
      (t.sndNxt == s.localSeqNo || some s.remoteWinShift.toNat == t.ourScale) = true := by
    intro hsc
    rw [hsn]
    by_cases hn : s.sndMax = s.localSeqNo
    · simp [hn]
    · simp [p3 hsc hn]
  cases hsc : s.remoteWinScale with
  | none =>
    rw [hsc] at p1 h5
    rcases hw with hw | ⟨hw, hw'⟩ <;>
      simp [Tcb.emit, Spec.Seg.ofRepr, hts, h1, Tcb.emitSynAck, h2, h3, h5, h6, hempty, hiss, hrw,
        hack, hrn, p1, hw, Tcb.advertise]
    omega
  | some w =>
    rw [hsc] at p1 h5
    have hfirst := hfirst (by simp [hsc])
    rcases hw with hw | ⟨hw, hw'⟩ <;>
      simp [Tcb.emit, Spec.Seg.ofRepr, hts, h1, Tcb.emitSynAck, h2, h3, h5, h6, hempty, hiss, hrw,
        hack, hrn, p1, hw, Tcb.advertise, h14, -Bool.or_eq_true, hfirst]
    omega

/-- The RST an aborted socket owes. -/
theorem step_abortReset (h : RelatedParts s t) (hs : s.state = .closed) {tp : Tuple}
    (ht : s.tuple = some tp) {p : Packet} (ho : Opening s p.segment)
    (hp : p.src = tp.localEp.addr ∧ p.dst = tp.remoteEp.addr ∧
      p.segment.srcPort = tp.localEp.port ∧ p.segment.dstPort = tp.remoteEp.port) :
    ∃ owed, Spec.Step kept t (label cx.now (.transmit p.toSpec)) { t with owed } := by
  simp only [Opening, hs] at ho
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ho
  obtain ⟨a1, a2, a3, a4⟩ := hp
  have hempty : ByteArray.empty.toList = [] := by rw [ByteArray.toList_eq_bytes]; rfl
  have hmem := h.owed _ (by simp only [abortReset, ht, hs, beq_self_eq_true, ↓reduceIte]
                            exact List.mem_singleton_self _)
  have hf : (t.owed.find? (Spec.Packet.pays p.toSpec)).isSome = true := by
    rw [List.find?_isSome]
    refine ⟨_, hmem, ?_⟩
    simp [Spec.Packet.pays, Packet.toSpec, Spec.Packet.ofRepr, Spec.Seg.ofRepr, Endpoint.toSpec,
      h1, h2, h3, h4, h5, h6, a1, a2, a3, a4, hempty]
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hf
  refine ⟨t.owed.erase q, ?_⟩
  simp only [Spec.Step, label, Spec.next, Tcb.transmit, hq]
  exact List.mem_append_left _ (List.mem_singleton_self _)

/-! ## Once connected -/

/-- What `prepare` says of a segment, but for its addresses. -/
structure Built (s : Socket) (now : Instant) (sent : Sent) : Prop where
  opening : Opening s sent.packet.segment
  text : s.sendsQueuedData sent = true
  mss : sent.isKeepAlive = true ∨ sent.packet.segment.payload.size ≤ s.remoteMss
  probe : sent.isZeroWindowProbe = false ∨
    sent.packet.segment.control ≠ .fin ∧ sent.packet.segment.payload.size ≤ 1 ∧
      s.timer.shouldZeroWindowProbe now = true ∧ s.state ≠ .closed
  keepAlive : sent.isKeepAlive = false ∨
    sent.packet.segment.control ≠ .fin ∧ sent.packet.segment.payload.size = 1 ∧
      sent.packet.segment.seqNumber = s.ackSeq.sub 1 ∧ s.sndMax = s.localSeqNo
  start : sent.isKeepAlive = true ∨ sent.packet.segment.seqNumber = s.localSeqNo ∨
    sent.packet.segment.seqNumber = s.remoteLastSeq ∨ sent.packet.segment.seqNumber = s.sndMax
  ackAlone : sent.isKeepAlive = true ∨ sent.packet.segment.isEmpty = false ∨
    sent.packet.segment.seqNumber = s.ackSeq
  fin : sent.packet.segment.control ≠ .fin ∨
    s.wantsFin = true ∧ sent.isKeepAlive = false ∧
      (sent.packet.segment.seqNumber = s.localSeqNo ∧
          0 + sent.packet.segment.payload.size = s.txBuffer.len ∨
        sent.packet.segment.seqNumber = s.remoteLastSeq ∧
          s.flightSize + sent.packet.segment.payload.size = s.txBuffer.len) ∧
      (s.finMayGo = true ∨
        sent.packet.segment.payload.size = 0 ∧ s.timer.shouldZeroWindowProbe now = true)

theorem prepare_built (hcap : s.txBuffer.capacity ≤ 2 ^ 30) (hbuf : s.buffersWellFormed)
    (h : (s.prepare cx).2 = some sent) : Built (s.prepare cx).1 cx.now sent where
  opening := prepare_opening s cx sent h
  text := prepare_sendsQueuedData hcap hbuf (Prod.ext rfl h)
  mss := prepare_text_le_mss s cx sent h
  probe := prepare_probe s cx sent h
  keepAlive := prepare_keepAlive s cx sent h
  start := prepare_seq s cx sent h
  ackAlone := prepare_ackAlone s cx sent h
  fin := prepare_fin s cx sent h

/-- Where SND.NXT, `una` and the end of sending lie, as distances from SND.UNA. -/
theorem RelatedParts.sent_bounds (h : RelatedParts s t) (hcap : s.txBuffer.capacity ≤ 2 ^ 30)
    (hc : s.state ≠ .closed) (hl : s.state ≠ .listen) :
    s.txBuffer.len ≤ 2 ^ 30 ∧ SeqNum.dist s.localSeqNo s.sndMax ≤ s.txBuffer.len + 2 ∧
      SeqNum.dist s.localSeqNo s.remoteLastSeq ≤ SeqNum.dist s.localSeqNo s.sndMax := by
  have hlen := Nat.le_trans (RingBuffer.len_le_capacity h.txWellFormed) hcap
  obtain ⟨-, -, -, -, h5, -, -, -, -, -, h11, -⟩ := invariants_iff.mp h.invariants
  have h11 := (sentFitsQueue_iff s).mp h11
  simp only [hc, hl, false_or] at h11
  have hun : unackedControl s.state ≤ 2 := by cases s.state <;> decide
  refine ⟨hlen, by omega, ?_⟩
  have hs2 := (h.sending hc hl).2
  have h5 := (sendSequence_iff (by omega)).mp h5
  obtain ⟨tp, htp⟩ := h.tuple_isSome hc hl
  simp only [SendBound, htp, reduceCtorEq, false_or] at h5
  have := controlAllowance_le s.state
  have e1 := SeqNum.add_dist s.localSeqNo s.remoteLastSeq
  have e2 := SeqNum.add_dist s.localSeqNo s.sndMax
  generalize SeqNum.dist s.localSeqNo s.remoteLastSeq = x at h5 e1 ⊢
  generalize SeqNum.dist s.localSeqNo s.sndMax = y at h11 e2 ⊢
  rw [← e1, ← e2, SeqNum.sle_iff_dist, SeqNum.dist_add_add] at hs2
  omega

/-- Every segment sent once connected is one the spec allows. -/
theorem emit_connected (h : RelatedParts s t) (hcap : s.txBuffer.capacity ≤ 2 ^ 30)
    (hsr : s.synReceived = true) (hsa : s.synAcked = true) {now : Instant}
    (b : Built s now sent) :
    SeqNum.dist s.localSeqNo sent.last < 2 ^ 31 ∧
      { t with
        sndNxt := s.sndMax.max sent.last
        rcvWnd := max s.room (sent.packet.segment.windowLen.toNat <<< s.remoteWinShift.toNat) } ∈
        t.emit kept (.ofRepr sent.packet.segment) := by
  obtain ⟨hc, hl, hss⟩ := ne_of_synReceived hsr
  have hnr : s.state ≠ .synReceived := by intro hs; simp [synAcked, hs] at hsa
  obtain ⟨hlen, hm, hrl⟩ := h.sent_bounds hcap hc hl
  obtain ⟨ho1, ho2, ho3, ho4, ho5, ho6⟩ :
      sent.packet.segment.control ≠ .syn ∧ sent.packet.segment.control ≠ .rst ∧
        sent.packet.segment.ackNumber = some s.rcvNxt ∧
        sent.packet.segment.windowLen = s.scaledWindow ∧
        sent.packet.segment.maxSegSize = none ∧ sent.packet.segment.windowScale = none := by
    have := b.opening
    cases hs : s.state <;> simp_all [Opening]
  have hsync : t.state.synchronized = true := by
    rw [h.state]; cases hs : s.state <;> simp_all [State.toSpec, Spec.State.synchronized]
  have hemit : t.emit kept (.ofRepr sent.packet.segment) =
      t.emitAck kept (.ofRepr sent.packet.segment) := by
    have h1 := h.state
    simp only [Tcb.emit, Spec.Seg.ofRepr]
    cases hs : s.state <;> simp_all [State.toSpec]
  have hrw : t.rcvWnd = s.room := by rw [h.rcvWnd hc hl, rcvWnd_eq hss]
  have hshift := (h.scales hsr hsa).2
  have hadv : ¬(Spec.Seg.ofRepr sent.packet.segment).wnd.toNat <<< t.rcvShift + 2 ^ t.rcvShift ≤
      t.rcvWnd := by
    have := h.roomOk.lt_offer
    simp only [Spec.Seg.ofRepr, hshift, hrw, ho4]
    omega
  have hnxt := (h.sndNxt hc hl).1
  have huna := h.sndUna hc hl
  have hsyn : t.synAcked = true := by rw [h.synAcked hc hl, hsa]
  have hack : (Spec.Seg.ofRepr sent.packet.segment).ack = some t.rcvNxt := by
    rw [h.rcvNxt hc hl]; exact ho3
  have hwn : max s.room (sent.packet.segment.windowLen.toNat <<< s.remoteWinShift.toNat) =
      max t.rcvWnd ((Spec.Seg.ofRepr sent.packet.segment).wnd.toNat <<< t.rcvShift) := by
    rw [hrw, hshift]; rfl
  have htl : (Spec.Seg.ofRepr sent.packet.segment).text = sent.packet.segment.payload.bytes :=
    ByteArray.toList_eq_bytes _
  have htn : (Spec.Seg.ofRepr sent.packet.segment).text.length =
      sent.packet.segment.payload.size := by rw [htl, ByteArray.length_bytes]
  have hcl : sent.packet.segment.control.len =
      if (Spec.Seg.ofRepr sent.packet.segment).fin = true then 1 else 0 := by
    have : ∀ c : Control, c ≠ .syn → c ≠ .rst → c.len = if (c == .fin) = true then 1 else 0 := by
      intro c; cases c <;> simp [Control.len]
    exact this _ ho1 ho2
  rw [hemit]
  by_cases hka : sent.isKeepAlive = true
  -- A keep-alive.
  · obtain ⟨k1, k2, k3, k4⟩ := b.keepAlive.resolve_left (by simp [hka])
    have hfin : (Spec.Seg.ofRepr sent.packet.segment).fin = false := by
      simpa [Spec.Seg.ofRepr] using k1
    have hseq : s.ackSeq = s.sndMax := by
      have h1 : SeqNum.dist s.localSeqNo (s.localSeqNo.add 1) = 1 :=
        SeqNum.dist_add _ (by decide)
      have : s.localSeqNo ≠ s.localSeqNo.add 1 := fun he => by
        rw [← he, SeqNum.dist_self] at h1; omega
      simp [ackSeq, probeOutstanding, k4, this]
    have hlast : sent.last = s.sndMax := by
      simp only [Sent.last, Wire.TcpRepr.segmentLen, k2, hcl, hfin, k3, hseq]
      exact add_pred_succ _
    have hmx : s.sndMax.max sent.last = t.sndNxt := by
      rw [hlast, hnxt]; simp [SeqNum.max]
    refine ⟨by rw [hlast, k4, SeqNum.dist_self]; decide, ?_⟩
    rw [hmx, hwn]
    refine Tcb.mem_emitAck_keepAlive hack ho5 ho6 hsync hfin ?_ (by omega) ?_ hadv rfl
    · rw [hnxt, ← hseq]; exact k3
    · rw [hnxt, huna, k4]
  have hnka : sent.isKeepAlive = false := by simpa using hka
  by_cases hem : sent.packet.segment.isEmpty = true
  -- An ACK alone.
  · have hseq := (b.ackAlone.resolve_left hka).resolve_left (by simp [hem])
    simp only [Wire.TcpRepr.isEmpty, Bool.and_eq_true] at hem
    have hsz : sent.packet.segment.payload.size = 0 := by
      simpa [ByteArray.isEmpty] using hem.1
    have hfin : (Spec.Seg.ofRepr sent.packet.segment).fin = false := by
      simp only [Spec.Seg.ofRepr]
      cases hq : sent.packet.segment.control <;> simp_all
    have hlast : sent.last = s.ackSeq := by
      simp only [Sent.last, Wire.TcpRepr.segmentLen, hsz, hcl, hfin, hseq]
      exact SeqNum.add_zero _
    have hok := h.ackSeq_ok hsr
    have hd : SeqNum.dist s.localSeqNo s.ackSeq ≤ SeqNum.dist s.localSeqNo s.sndMax := by
      rcases hok with he | ⟨-, -, -, -, he, -⟩
      · rw [he]; exact Nat.le_refl _
      · rw [he, SeqNum.dist_self]; exact Nat.zero_le _
    have hmx : s.sndMax.max sent.last = t.sndNxt := by
      rw [hlast, hnxt]
      refine SeqNum.eq_of_dist (u := s.localSeqNo) ?_
      rw [SeqNum.dist_max (by omega) (by omega)]; omega
    rw [hmx, hlast, hwn]
    refine ⟨by omega, Tcb.mem_emitAck hack ho5 ho6 ?_ hfin ?_ ?_⟩
    · rw [← List.length_eq_zero_iff, htn, hsz]
    · rw [hnxt, huna]
      change sent.packet.segment.seqNumber = _ ∨ _ ∧ _ ∧ _ ∧ _ ∧ sent.packet.segment.seqNumber = _ ∧ _
      rw [hseq]; exact hok
    · simp [Tcb.advertise, hadv]
  -- Text or a FIN.
  · have hwnd : t.sndWnd = some s.remoteWinLen := by
      have := h.sndWnd
      split at this
      · rename_i w heq; rw [heq, this.1]
      · simp_all
    have hzwp : s.timer.shouldZeroWindowProbe now = true → s.remoteWinLen = 0 := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h18⟩ :=
        invariants_iff.mp h.invariants
      intro hz
      cases ht : s.timer <;>
        simp_all [Timer.shouldZeroWindowProbe, probeTimerMatchesWindow, Timer.isZeroWindowProbe]
    -- Where it starts.
    have hstart := b.start.resolve_left hka
    have hoff : SeqNum.dist s.localSeqNo sent.packet.segment.seqNumber ≤
        SeqNum.dist s.localSeqNo s.sndMax := by
      rcases hstart with he | he | he <;> rw [he]
      · rw [SeqNum.dist_self]; exact Nat.zero_le _
      · exact hrl
      · exact Nat.le_refl _
    have hsome : sent.packet.segment.payload.size ≠ 0 ∨
        (Spec.Seg.ofRepr sent.packet.segment).fin = true := by
      simp only [Spec.Seg.ofRepr]
      simp only [Wire.TcpRepr.isEmpty, ByteArray.isEmpty] at hem
      cases hq : sent.packet.segment.control <;> simp_all
    have hfin : (Spec.Seg.ofRepr sent.packet.segment).fin = true →
        s.wantsFin = true ∧
          SeqNum.dist s.localSeqNo sent.packet.segment.seqNumber +
            sent.packet.segment.payload.size = s.txBuffer.len ∧
          (s.finMayGo = true ∨ sent.packet.segment.payload.size = 0 ∧
            s.timer.shouldZeroWindowProbe now = true) := by
      intro hf
      have hf : sent.packet.segment.control = .fin := by simpa [Spec.Seg.ofRepr] using hf
      obtain ⟨f1, -, f2, f3⟩ := b.fin.resolve_left (by simp [hf])
      refine ⟨f1, ?_, f3⟩
      rcases f2 with ⟨he, f2⟩ | ⟨he, f2⟩
      · rw [he, SeqNum.dist_self]; exact f2
      · rw [he]; exact f2
    -- The text is what is queued there, inside the window or sent before.
    have htext : sent.packet.segment.payload.size ≠ 0 →
        sent.packet.segment.payload = s.txBuffer.readAllocated
            (SeqNum.dist s.localSeqNo sent.packet.segment.seqNumber)
            sent.packet.segment.payload.size ∧
          SeqNum.dist s.localSeqNo sent.packet.segment.seqNumber +
            sent.packet.segment.payload.size ≤ s.txBuffer.len ∧
          (sent.isZeroWindowProbe = true ∨
            SeqNum.dist s.localSeqNo sent.packet.segment.seqNumber +
              sent.packet.segment.payload.size ≤ s.remoteWinLen ∨
            SeqNum.dist s.localSeqNo sent.packet.segment.seqNumber +
              sent.packet.segment.payload.size ≤ SeqNum.dist s.localSeqNo s.sndMax) := by
      intro hne
      have hq := b.text
      have hne' : sent.packet.segment.payload.isEmpty = false := by
        simpa [ByteArray.isEmpty] using hne
      have hsy : (sent.packet.segment.control == Control.syn) = false := by simpa using ho1
      simp only [sendsQueuedData, hnka, hne', hsy, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        SeqNum.add_zero, SeqNum.diff, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hq
      obtain ⟨⟨⟨-, q1⟩, q2⟩, q3⟩ := hq
      refine ⟨q1, q2, ?_⟩
      rcases q3 with (q3 | q3) | ⟨-, q3⟩
      · exact .inl q3
      · exact .inr (.inl q3)
      · refine .inr (.inr (Nat.le_trans q3 ?_))
        unfold sentLen
        split
        · exact Nat.le_refl _
        · exact Nat.zero_le _
    have hseq : sent.packet.segment.seqNumber =
        s.localSeqNo.add (SeqNum.dist s.localSeqNo sent.packet.segment.seqNumber) :=
      SeqNum.eq_add_dist _ _
    generalize hoe : SeqNum.dist s.localSeqNo sent.packet.segment.seqNumber = off at *
    generalize hne : sent.packet.segment.payload.size = n at *
    have hend : off + n ≤ s.txBuffer.len := by
      by_cases hn : n = 0
      · rcases hsome with hs | hs
        · exact absurd hn hs
        · exact Nat.le_of_eq (hfin hs).2.1
      · exact (htext hn).2.1
    have hlast : sent.last = s.localSeqNo.add
        (off + (n + if (Spec.Seg.ofRepr sent.packet.segment).fin = true then 1 else 0)) := by
      simp only [Sent.last, Wire.TcpRepr.segmentLen, hne, hcl]
      rw [hseq, SeqNum.add_add]
    have hwin : off + (n + if (Spec.Seg.ofRepr sent.packet.segment).fin = true then 1 else 0) ≤
          SeqNum.dist s.localSeqNo s.sndMax ∨
        off + (n + if (Spec.Seg.ofRepr sent.packet.segment).fin = true then 1 else 0) ≤
          s.remoteWinLen ∨
        s.remoteWinLen = 0 ∧
          n + (if (Spec.Seg.ofRepr sent.packet.segment).fin = true then 1 else 0) = 1 ∧
          off = SeqNum.dist s.localSeqNo s.sndMax := by
      by_cases hf : (Spec.Seg.ofRepr sent.packet.segment).fin = true
      · obtain ⟨-, f1, f2⟩ := hfin hf
        simp only [hf, ↓reduceIte]
        rcases f2 with f2 | ⟨f2, f3⟩
        · simp only [finMayGo, Bool.or_eq_true, decide_eq_true_eq] at f2
          rcases f2 with f2 | f2
          · omega
          · have e := SeqNum.add_dist s.localSeqNo s.sndMax
            rw [← e, SeqNum.sgt_eq, SeqNum.dist_add_add, decide_eq_true_eq] at f2
            omega
        · have := hzwp f3
          omega
      · simp only [hf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hn : n ≠ 0 := hsome.resolve_right hf
        rcases (htext hn).2.2 with q | q | q
        · obtain ⟨-, p1, p2, -⟩ := b.probe.resolve_left (by simp [q])
          have := hzwp p2
          omega
        · exact .inr (.inl q)
        · exact .inl q
    generalize hle : (n + if (Spec.Seg.ofRepr sent.packet.segment).fin = true then 1 else 0) = l
      at hlast hwin
    have hl1 : l ≤ n + 1 := by rw [← hle]; split <;> omega
    have hdl : SeqNum.dist s.localSeqNo sent.last = off + l := by
      rw [hlast, SeqNum.dist_add _ (by omega)]
    have hmx : s.sndMax.max sent.last =
        t.sndUna.add (max (SeqNum.dist t.sndUna t.sndNxt) (off + l)) := by
      refine SeqNum.eq_of_dist (u := s.localSeqNo) ?_
      rw [SeqNum.dist_max (by omega) (by omega), hdl, huna, hnxt, SeqNum.dist_add _ (by omega)]
    have hq := h.sendQueue hc
    have hql : t.sendQueue.length = s.txBuffer.len := by
      rw [hq]; exact RingBuffer.length_contents h.txWellFormed
    refine ⟨by omega, ?_⟩
    rw [hmx, ← hle, ← htn]
    refine Tcb.mem_emitAck_text hack ho5 ho6 hsync hsyn ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hwnd ?_ hadv hwn
    all_goals try rw [huna]
    all_goals try rw [hnxt]
    · exact hseq
    · exact hoff
    · omega
    · rw [htn, hq, htl]
      by_cases hn : n = 0
      · subst hn
        rw [List.take_zero, ← List.length_eq_zero_iff, ByteArray.length_bytes, hne]
      · rw [(htext hn).1, RingBuffer.bytes_readAllocated h.txWellFormed hend]
    · rw [htn, hql]; exact hend
    · rw [htn]; exact hsome
    · intro hf
      obtain ⟨f1, f2, -⟩ := hfin hf
      refine ⟨?_, by rw [htn, hql]; exact f2⟩
      rw [h.state]
      cases hs : s.state <;> simp_all [wantsFin, State.toSpec, Spec.State.finQueued]
    · rw [htn]
      exact Nat.le_trans (hne ▸ b.mss.resolve_left hka) (h.sndMss hsr)
    · rw [htn, hle]; exact hwin

/-! ## After it has gone -/

theorem afterSend_window_frame :
    (s.afterSend cx sent).remoteWinLen = s.remoteWinLen ∧
      (s.afterSend cx sent).sndWl1 = s.sndWl1 ∧ (s.afterSend cx sent).sndWl2 = s.sndWl2 ∧
      (s.afterSend cx sent).remoteLastWin = sent.packet.segment.windowLen := by
  unfold afterSend
  simp only [Id.run, pure]
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl, rfl⟩

/-- Once its RST has gone, a closed socket owes nothing. -/
theorem relatedParts_afterReset (h : RelatedParts s t) (hs : s.state = .closed)
    (ht : (s.afterSend cx sent).tuple = none) {owed : List Spec.Packet}
    (hi : (s.afterSend cx sent).invariants.all (·.2) = true) :
    RelatedParts (s.afterSend cx sent) { t with owed } := by
  obtain ⟨h1, h2, h3, -⟩ := s.afterSend_window_frame (cx := cx) (sent := sent)
  have h4 : (s.afterSend cx sent).state = .closed := by rw [afterSend_state, hs]
  refine { toLinked := ?_, invariants := hi }
  constructor <;> try (intro hx; first | exact absurd h4 hx | (rw [h4] at hx; simp at hx; done))
  · exact h.state.trans (by rw [hs, h4])
  · have := h.sndWnd
    rw [h1, h2, h3, h4]
    split at this <;> simp_all
  · exact h.received.trans (by rw [afterSend_rxBuffer])
  · intro hx; simp [synReceived, hs] at hx
  · intro hx; simp [synReceived, hs] at hx
  · intro p hp; simp [abortReset, ht] at hp

/-- RCV.WND once an ACK of RCV.NXT has gone with a window of `k`. -/
theorem rcvWnd_afterSend (hr : RoomOk s) (hss : s.state ≠ .synSent)
    (ha : sent.packet.segment.ackNumber = some s.rcvNxt) {k : Nat} (hk : k < 2 ^ 31)
    (hke : k = if sent.packet.segment.control == .syn then sent.packet.segment.windowLen.toNat
      else sent.packet.segment.windowLen.toNat <<< s.remoteWinShift.toNat) :
    (s.afterSend cx sent).rcvWnd = max s.room k := by
  obtain ⟨h1, h2, h3⟩ := afterSend_receiveSide (s := s) (cx := cx) (sent := sent)
  rw [rcvWnd_eq (by rw [afterSend_state]; exact hss)]
  refine room_ack (h1.trans ha) ?_ ?_ hk hr.small hr.window
  · rw [h3 _ ha, hke]
  · simp only [rcvNxt, h2, afterSend_rxBuffer]

/-! ## `dispatch` -/

/-- A segment that `prepare` builds refines the spec's transmit once it has gone. -/
theorem simulates_transmit (h : RelatedParts s t) (hcap : s.txBuffer.capacity ≤ 2 ^ 30)
    (b : Built s cx.now sent) {tp : Tuple} (ht : s.tuple = some tp)
    (hp : sent.packet.src = tp.localEp.addr ∧ sent.packet.dst = tp.remoteEp.addr ∧
      sent.packet.segment.srcPort = tp.localEp.port ∧
      sent.packet.segment.dstPort = tp.remoteEp.port)
    (hi : (s.afterSend cx sent).invariants.all (·.2) = true) :
    ∃ t', RelatedParts (s.afterSend cx sent) t' ∧
      Spec.Step kept t (label cx.now (.transmit sent.packet.toSpec)) t' := by
  by_cases hc : s.state = .closed
  -- The RST of an abort.
  · have ho := b.opening
    have hk : sent.isKeepAlive = false := by
      refine b.keepAlive.resolve_right fun hk => ?_
      simp only [Opening, hc] at ho
      have := hk.2.1
      rw [ho.2.2.2.2.2] at this
      exact absurd this (by decide)
    have hz : sent.isZeroWindowProbe = false := b.probe.resolve_right fun hz => hz.2.2.2 hc
    obtain ⟨owed, hstep⟩ := step_abortReset (cx := cx) h hc ht ho hp
    exact ⟨_, relatedParts_afterReset h hc (afterSend_closed hc hz hk) hi, hstep⟩
  have hl : s.state ≠ .listen := by
    intro hl
    have := b.opening
    simp [Opening, hl] at this
  have hsends : t.sends sent.packet.toSpec = true := by
    obtain ⟨h1, h2⟩ := h.endpoints hc
    obtain ⟨a1, a2, a3, a4⟩ := hp
    simp only [hl, ↓reduceIte, ht, Option.map_some, Socket.localSocket] at h1 h2
    simp [Tcb.sends, Tcb.localEndpoint, h1, h2, Packet.toSpec, Spec.Packet.ofRepr,
      Endpoint.toSpec, a1, a2, a3, a4]
  by_cases hss : s.state = .synSent
  -- Our SYN.
  · have ho := b.opening
    simp only [Opening, hss] at ho
    obtain ⟨o1, o2, -, o4, -, o6⟩ := ho
    have hlast : sent.last = s.localSeqNo.add 1 := by
      simp [Sent.last, Wire.TcpRepr.segmentLen, o1, o2, o6, Control.len]
    have hw : s.remoteLastWin.toNat ≤ sent.packet.segment.windowLen.toNat := by
      obtain ⟨-, -, -, h4, -⟩ := invariants_iff.mp h.invariants
      have := ((advertisedFitsBuffer_iff s).mp h4).1 hss
      have := s.remoteLastWin.toNat_lt
      rw [o4, sat16_eq]; omega
    have hn : s.sndMax = s.localSeqNo ∨ s.sndMax = s.localSeqNo.add 1 :=
      (h.sndNxt hc hl).2.resolve_left (by simp [synAcked, hss])
    refine ⟨_, h.afterSend hcap hc hl (by rw [hlast, SeqNum.dist_add _ (by decide)]; decide)
      (.inr hlast) (.inr (.inl ⟨hss, rfl⟩)) hi, step_emit hsends ?_⟩
    have e1 : (s.afterSend cx sent).sndMax = s.localSeqNo.add 1 :=
      afterSend_sndMax.1.trans ((congrArg _ hlast).trans (sndMax_syn hn))
    have e2 : (s.afterSend cx sent).rcvWnd = sent.packet.segment.windowLen.toNat := by
      simp only [rcvWnd, afterSend_state, hss, beq_self_eq_true, ↓reduceIte,
        afterSend_window_frame.2.2.2]
    rw [sentTcb, e1, e2]
    exact emitSyn_mem h hss b.opening hw
  by_cases hsr : s.state = .synReceived
  -- Our SYN,ACK.
  · have ho := b.opening
    simp only [Opening, hsr] at ho
    obtain ⟨o1, o2, o3, -, -, o6⟩ := ho
    have hlast : sent.last = s.localSeqNo.add 1 := by
      simp [Sent.last, Wire.TcpRepr.segmentLen, o1, o2, o6, Control.len]
    have hn : s.sndMax = s.localSeqNo ∨ s.sndMax = s.localSeqNo.add 1 :=
      (h.sndNxt hc hl).2.resolve_left (by simp [synAcked, hsr])
    have hsc : s.remoteWinScale.isSome = true →
        (if t.peerScale.isSome then some s.remoteWinShift.toNat else t.ourScale) =
          some s.remoteWinShift.toNat := by
      intro hsc
      rw [(h.scalesOffered hsr).1, Option.isSome_map, hsc, ite_eq_left rfl]
    refine ⟨_, h.afterSend hcap hc hl (by rw [hlast, SeqNum.dist_add _ (by decide)]; decide)
      (.inr hlast) (.inr (.inr ⟨hsr, hsc⟩)) hi, step_emit hsends ?_⟩
    have e1 : (s.afterSend cx sent).sndMax = s.localSeqNo.add 1 :=
      afterSend_sndMax.1.trans ((congrArg _ hlast).trans (sndMax_syn hn))
    have e2 := rcvWnd_afterSend (cx := cx) h.roomOk hss o3
      (Nat.lt_trans sent.packet.segment.windowLen.toNat_lt (by decide)) (by simp [o1])
    rw [sentTcb, e1, e2]
    exact emitSynAck_mem h hsr b.opening
  -- Once connected.
  have hsr' : s.synReceived = true := by cases hs : s.state <;> simp_all [synReceived]
  have hsa : s.synAcked = true := by cases hs : s.state <;> simp_all [synAcked]
  obtain ⟨hlast, hmem⟩ := emit_connected h hcap hsr' hsa b
  refine ⟨_, h.afterSend hcap hc hl hlast (.inl hsa) (.inl ⟨hsa, rfl⟩) hi, step_emit hsends ?_⟩
  have ho : sent.packet.segment.control ≠ .syn ∧
      sent.packet.segment.ackNumber = some s.rcvNxt ∧
      sent.packet.segment.windowLen = s.scaledWindow := by
    have := b.opening
    cases hs : s.state <;> simp_all [Opening]
  have hk : sent.packet.segment.windowLen.toNat <<< s.remoteWinShift.toNat < 2 ^ 31 := by
    rw [ho.2.2]
    refine Nat.lt_of_le_of_lt (scaled_le_scaled _ _) (Nat.lt_of_le_of_lt ?_
      (show 0xFFFF <<< 14 < 2 ^ 31 by decide))
    simp only [Nat.shiftLeft_eq]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (UInt8.le_iff_toNat_le.mp h.roomOk.shift))
  have e1 : (s.afterSend cx sent).sndMax = s.sndMax.max sent.last := afterSend_sndMax.1
  have e2 := rcvWnd_afterSend (cx := cx) h.roomOk hss ho.2.1 hk (by simp [ho.1])
  rw [sentTcb, e1, e2]
  exact hmem

/-- What `dispatch` does refines the spec: the timers, then the segment it sends, if
there is one. -/
theorem refines_dispatch (hcap : s.txBuffer.capacity ≤ 2 ^ 30) (h : s.Refines t) :
    Simulates t (s.dispatchLabels cx) (s.dispatch cx).1 := by
  obtain ⟨u, hu, hsteps⟩ := refines_prepare (cx := cx) hcap h
  have hi := (LStep.dispatch (cx := cx)).invariants hcap (refines_iff.mp h).invariants
  have hbuf : s.buffersWellFormed = true := (invariants_iff.mp (refines_iff.mp h).invariants).1
  have hpre : (s.prepare cx).1.txBuffer.capacity ≤ 2 ^ 30 := by
    rw [s.prepare_txBuffer_capacity cx]; exact hcap
  cases hp : (s.prepare cx).2 with
  | none =>
    have he : s.dispatch cx = ((s.prepare cx).1, none) := by
      unfold dispatch
      rw [show s.prepare cx = ((s.prepare cx).1, none) from Prod.ext rfl hp]
    simp only [dispatchLabels, he, Option.toList_none, List.map_nil, List.append_nil]
    exact ⟨u, hu, hsteps⟩
  | some sent =>
    have he : s.dispatch cx = ((s.prepare cx).1.afterSend cx sent, some sent.packet) := by
      unfold dispatch
      rw [show s.prepare cx = ((s.prepare cx).1, some sent) from Prod.ext rfl hp]
    rw [he] at hi
    obtain ⟨tp, ht, ht'⟩ := prepare_isSome hp
    obtain ⟨t', hr', hstep⟩ := simulates_transmit (refines_iff.mp hu) hpre
      (prepare_built hcap hbuf hp) ht' (prepare_addressed ht sent hp) hi
    simp only [dispatchLabels, he, Option.toList_some, List.map_cons, List.map_nil]
    exact ⟨t', refines_iff.mpr hr', hsteps.append (.single hstep)⟩

end Smollet.TCP.Socket
