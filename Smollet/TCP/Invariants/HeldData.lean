import Smollet.TCP.Invariants.ReceiveWindow
import Smollet.TCP.Invariants.SentQueue

/-!
# Held data lies before the window's edge

Every step keeps what is left of the window advertised to what an ACK can offer
(`windowFitsScale`), and the data held out of order before the window's right
edge until the peer's FIN (`heldBeforeEdge`). An ACK leaves as much of the
window as there was, or what it offers if that is more. Queuing data takes the
same off what is left and off what is held.

Every step also keeps `passiveOpenAcked`, on what a passive open has sent before
ESTABLISHED.
-/

set_option experimental.vcgen true

namespace Smollet.TCP.Socket

open Smollet.Storage Smollet.Wire Std.WP SeqNum
open Std.Net (IPAddr)

/-! ## The two invariants, in terms of `room` -/

/-- `windowFitsScale` and `heldBeforeEdge`, in terms of `room`. -/
def Held (s : Socket) : Prop :=
  s.room ≤ 0xFFFF <<< s.remoteWinShift.toNat ∧
    (s.rxFinReceived = true ∨ Assembler.reach s.assembler.contigs ≤ s.room)

theorem windowFitsScale_iff (s : Socket) :
    s.windowFitsScale ↔ s.room ≤ 0xFFFF <<< s.remoteWinShift.toNat := by
  unfold windowFitsScale room
  generalize s.receiveWindow = w
  obtain ⟨start, edge⟩ := w
  dsimp only
  split <;> simp_all

theorem heldBeforeEdge_iff (s : Socket) :
    s.heldBeforeEdge ↔
      (s.rxFinReceived = true ∨ Assembler.reach s.assembler.contigs ≤ s.room) := by
  unfold heldBeforeEdge room Assembler.reach
  generalize s.receiveWindow = w
  obtain ⟨start, edge⟩ := w
  simp only [Bool.or_eq_true, decide_eq_true_eq]

/-- What is left depends on RCV.NXT, the edge and whether an ACK has gone. -/
theorem room_congr' {s t : Socket} (hn : t.rcvNxt = s.rcvNxt)
    (ha : t.remoteLastAck = s.remoteLastAck) (he : t.advertisedEdge = s.advertisedEdge) :
    t.room = s.room := by
  unfold rcvNxt at hn
  unfold room receiveWindow
  rw [hn, ha, he]

theorem Held.congr {s t : Socket} (h : Held s) (hn : t.rcvNxt = s.rcvNxt)
    (ha : t.remoteLastAck = s.remoteLastAck) (he : t.advertisedEdge = s.advertisedEdge)
    (hw : t.remoteWinShift = s.remoteWinShift) (hf : t.rxFinReceived = s.rxFinReceived)
    (hasm : t.assembler = s.assembler) : Held t := by
  unfold Held at h ⊢
  rw [room_congr' hn ha he, hw, hf, hasm]
  exact h

/-- With no ACK sent and nothing held there is nothing to keep. -/
theorem Held.of_none {t : Socket} (ha : t.remoteLastAck = none)
    (hasm : t.assembler.contigs = []) : Held t := by
  unfold Held
  rw [room_none ha, hasm]
  exact ⟨Nat.zero_le _, Or.inr (Nat.le_refl 0)⟩

/-- What is left is under 2³⁰ bytes, as the edge is that close to the last
ACK. -/
theorem room_le {s : Socket} (h : s.receiveSequence) : s.room ≤ 2 ^ 30 := by
  cases hla : s.remoteLastAck with
  | none => rw [room_none hla]; exact Nat.zero_le _
  | some a =>
    rw [room_measured h hla]
    simp only [receiveSequence, hla, Bool.and_eq_true, decide_eq_true_eq] at h
    omega

/-- After an ACK of RCV.NXT, what is left of the window is what was left, or
what the ACK offers if that is more. -/
theorem room_ack {s t : Socket} {a : SeqNum} {k : Nat} (ha : t.remoteLastAck = some a)
    (he : t.advertisedEdge = s.edgeAfter s.rcvNxt k) (hn : t.rcvNxt = s.rcvNxt)
    (hk : k < 2 ^ 31) (h30 : s.room ≤ 2 ^ 30) (hwin : s.room ≤ s.rxBuffer.window) :
    t.room = max s.room k := by
  have hadd : ∀ x : SeqNum, (if slt x (x.add k) then dist x (x.add k) else 0) = k := by
    intro x
    simp only [slt_iff_dist, dist_self_add, Nat.mod_eq_of_lt (show k < 2 ^ 32 by omega)]
    split <;> omega
  rw [room_some ha, he, hn]
  unfold edgeAfter
  cases hla : s.remoteLastAck with
  | none =>
    rw [room_none hla]
    simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, ite_false, hadd]
    omega
  | some b =>
    rw [room_some hla] at h30 hwin ⊢
    simp only [slt_iff_dist] at h30 hwin
    simp only [Option.isSome_some, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    split
    · simp only [slt_iff_dist]
      split <;> omega
    · rw [hadd]
      simp only [slt_iff_dist]
      by_cases hd : 0 < s.rcvNxt.dist s.advertisedEdge ∧ s.rcvNxt.dist s.advertisedEdge ≤ 2 ^ 31
      · rw [ite_eq_left hd] at h30 hwin ⊢
        omega
      · rw [ite_eq_right hd]
        omega

/-- An ACK of RCV.NXT keeps both: it only adds to what is left, and by no more
than it can offer. -/
theorem Held.ack {s t : Socket} {a : SeqNum} {k : Nat} (h : Held s)
    (h30 : s.room ≤ 2 ^ 30) (hwin : s.room ≤ s.rxBuffer.window)
    (hshift : s.remoteWinShift ≤ 14) (ha : t.remoteLastAck = some a)
    (he : t.advertisedEdge = s.edgeAfter s.rcvNxt k) (hn : t.rcvNxt = s.rcvNxt)
    (hk : k ≤ 0xFFFF <<< s.remoteWinShift.toNat) (hw : t.remoteWinShift = s.remoteWinShift)
    (hf : t.rxFinReceived = s.rxFinReceived) (hasm : t.assembler = s.assembler) : Held t := by
  have h14 : 0xFFFF <<< s.remoteWinShift.toNat ≤ 0xFFFF <<< 14 := by
    simp only [Nat.shiftLeft_eq]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (by simpa [UInt8.le_iff_toNat_le] using hshift))
  have hroom := room_ack ha he hn (by omega) h30 hwin
  unfold Held at h ⊢
  rw [hroom, hw, hf, hasm]
  exact ⟨Nat.max_le.mpr ⟨h.1, hk⟩, h.2.imp_right fun h => Nat.le_trans h (Nat.le_max_left _ _)⟩

section
variable {s : Socket} {cx : Context} {src dst : IPAddr} {repr : TcpRepr}

/-- An unscaled window is one the shift can offer. -/
theorem le_scaled (w : UInt16) (k : Nat) : w.toNat ≤ 0xFFFF <<< k := by
  have := w.toNat_lt
  rw [Nat.shiftLeft_eq]
  exact Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos k))

theorem scaled_le_scaled (w : UInt16) (k : Nat) : w.toNat <<< k ≤ 0xFFFF <<< k := by
  have := w.toNat_lt
  simp only [Nat.shiftLeft_eq]
  exact Nat.mul_le_mul_right _ (by omega)

theorem ackReply_held (h : Held s) (h30 : s.room ≤ 2 ^ 30)
    (hwin : s.room ≤ s.rxBuffer.window) (hshift : s.remoteWinShift ≤ 14) :
    Held (s.ackReply cx src dst repr).1 := by
  rw [ackReply_fst]
  exact h.ack h30 hwin hshift rfl rfl rfl (scaled_le_scaled _ _) rfl rfl rfl

theorem challengeAckReply_held (h : Held s) (h30 : s.room ≤ 2 ^ 30)
    (hwin : s.room ≤ s.rxBuffer.window) (hshift : s.remoteWinShift ≤ 14) :
    Held (s.challengeAckReply cx src dst repr).1 := by
  rw [challengeAckReply_fst]
  split
  · exact h
  · have hroom := room_congr (s := s)
      (t := { s with challengeAckTimer := cx.now + Duration.ofMillis 1000 }) rfl rfl rfl rfl
    have hh : Held { s with challengeAckTimer := cx.now + Duration.ofMillis 1000 } :=
      h.congr (by simp only [rcvNxt]) rfl rfl rfl rfl rfl
    exact ackReply_held hh (by rw [hroom]; exact h30)
      (by rw [hroom]; exact hwin) hshift

theorem leaveSynReceived_held (h : Held s) : Held s.leaveSynReceived :=
  h.congr (by simp [rcvNxt]) (by simp) (by simp) (by simp) (by simp) (by simp)

theorem Ends.held {t : Socket} (he : Ends s cx src dst repr t) (h : Held s)
    (h30 : s.room ≤ 2 ^ 30) (hwin : s.room ≤ s.rxBuffer.window)
    (hshift : s.remoteWinShift ≤ 14) : Held t := by
  cases he with
  | drop => exact h
  | challenge => exact challengeAckReply_held h h30 hwin hshift
  | ack => exact ackReply_held h h30 hwin hshift
  | @challengeTimeWait e =>
    have hroom := room_congr (s := s) (t := { s with timer := .close e }) rfl rfl rfl rfl
    have hh : Held { s with timer := .close e } := h.congr rfl rfl rfl rfl rfl rfl
    exact challengeAckReply_held hh (by rw [hroom]; exact h30)
      (by rw [hroom]; exact hwin) hshift
  | @ackTimeWait e =>
    have hroom := room_congr (s := s) (t := { s with timer := .close e }) rfl rfl rfl rfl
    have hh : Held { s with timer := .close e } := h.congr rfl rfl rfl rfl rfl rfl
    exact ackReply_held hh (by rw [hroom]; exact h30)
      (by rw [hroom]; exact hwin) hshift
  | leave => exact leaveSynReceived_held h
  | closed => exact h.congr rfl rfl rfl rfl rfl rfl

/-! ## `process` -/

/-- `n` bytes of text `off` past RCV.NXT, and what is held, lie before the
edge, or one past it if the segment's FIN has just been taken. -/
def TextFits (s : Socket) (off n : Nat) : Prop :=
  n = 0 ∨ off + n ≤ s.rxBuffer.window ∧
    max (Assembler.reach s.assembler.contigs) (off + n) ≤
      s.room + (if s.rxFinReceived then 1 else 0)

/-- Before the peer's SYN there is no text, and nothing is held. -/
def Unopened (s : Socket) (n : Nat) : Prop :=
  s.state = .listen ∨ s.state = .synSent → n = 0 ∧ s.assembler.contigs = []

theorem transition_held {t : Socket} {c : Control} {f : Bool} {off n : Nat}
    (hrs : s.receiveSequence) (h : Held s) (hu : Unopened s n)
    (hfit : n = 0 ∨ s.rxFinReceived = false ∧ off + n ≤ s.room ∧
      off + n ≤ s.rxBuffer.window) (ht : s.transition cx src dst repr c f = .ok t) :
    Held t ∧ TextFits t off n := by
  -- The receive side is untouched.
  have hsame : ∀ t : Socket, t.rxBuffer = s.rxBuffer → t.remoteSeqNo = s.remoteSeqNo →
      t.remoteLastAck = s.remoteLastAck → t.advertisedEdge = s.advertisedEdge →
      t.remoteWinShift = s.remoteWinShift → t.rxFinReceived = s.rxFinReceived →
      t.assembler = s.assembler → Held t ∧ TextFits t off n := by
    intro t hr hn ha he hw hf hasm
    refine ⟨h.congr (by rw [rcvNxt, rcvNxt, hr, hn]) ha he hw hf hasm,
      hfit.imp_right fun ⟨hnf, hle, hwin⟩ => ?_⟩
    rw [room_congr hr hn ha he, hr, hf, hasm, hnf]
    exact ⟨hwin, Nat.max_le.mpr ⟨h.2.resolve_left (by simp [hnf]), hle⟩⟩
  -- The peer's FIN is taken.
  have hfin : ∀ t : Socket, t.rxBuffer = s.rxBuffer → t.remoteSeqNo = s.remoteSeqNo.add 1 →
      t.remoteLastAck = s.remoteLastAck → t.advertisedEdge = s.advertisedEdge →
      t.remoteWinShift = s.remoteWinShift → t.rxFinReceived = true →
      t.assembler = s.assembler → Held t ∧ TextFits t off n := by
    intro t hr hn ha he hw hf hasm
    have hroom := room_advance (m := 1) hrs ha he
      (by simp only [rcvNxt, hn, hr, add_add, Nat.add_comm]) (by decide)
    refine ⟨⟨by rw [hroom, hw]; exact Nat.le_trans (Nat.sub_le _ _) h.1, Or.inl hf⟩,
      hfit.imp_right fun ⟨hnf, hle, hwin⟩ => ?_⟩
    have := h.2.resolve_left (by simp [hnf])
    rw [hroom, hr, hf, hasm]
    exact ⟨hwin, by simp only [ite_true]; omega⟩
  unfold transition at ht
  dsimp only at ht
  split at ht
  all_goals first
    | (cases ht; done)
    | cases ht
  all_goals first
    | exact hsame _ rfl rfl rfl rfl rfl rfl rfl
    | exact hfin _ rfl rfl rfl rfl rfl rfl rfl
    | (split
       all_goals first
         | exact hsame _ rfl rfl rfl rfl rfl rfl rfl
         | exact hfin _ rfl rfl rfl rfl rfl rfl rfl)
    | skip
  -- The peer's SYN, in LISTEN.
  · obtain ⟨hz, hasm⟩ := hu (Or.inl ‹_›)
    exact ⟨.of_none rfl (by simpa [takeSynOptions] using hasm), Or.inl hz⟩
  -- The peer's SYN, in SYN-SENT.
  · obtain ⟨hz, hasm⟩ := hu (Or.inr ‹_›)
    refine ⟨⟨?_, Or.inr ?_⟩, Or.inl hz⟩
    · have hlen : s.rxBuffer.len = 0 := by
        have := hrs
        simp only [receiveSequence, ‹s.state = .synSent›, Bool.and_eq_true] at this
        simpa using this.1
      refine Nat.le_trans (room_le_of_ack (k := s.remoteLastWin.toNat) rfl ?_) (le_scaled _ _)
      simp only [takeSynOptions, takeMss_remoteLastWin, rcvNxt, takeMss_rxBuffer, hlen,
        SeqNum.add_zero]
    · have : (s.takeMss repr).assembler.contigs = [] := by simpa using hasm
      simp only [takeSynOptions, this, Assembler.reach_nil, Nat.zero_le]

theorem receive_held {p : ByteArray} {off : Nat} (hrs : s.receiveSequence)
    (hshift : s.remoteWinShift ≤ 14) (hwin : s.room ≤ s.rxBuffer.window) (h : Held s)
    (hfit : TextFits s off p.size) : Held (s.receive cx src dst repr p off).1 := by
  have h30 := room_le hrs
  unfold receive
  split
  · exact h
  rename_i hsize
  simp only [beq_iff_eq] at hsize
  obtain ⟨hoff, hle⟩ := hfit.resolve_left hsize
  split
  · exact ackReply_held h h30 hwin hshift
  rename_i assembler n hok
  have hreach := Assembler.addThenRemoveFront_reach hok
  have hrx := RingBuffer.len_writeUnallocated s.rxBuffer off p
  have hcap := RingBuffer.capacity_writeUnallocated s.rxBuffer off p
  -- The text queued takes as much off what is left as off what is held.
  have key : ∀ u : Socket, u.rxBuffer = (if n != 0 then
        (s.rxBuffer.writeUnallocated off p).1.enqueueUnallocated n
        else (s.rxBuffer.writeUnallocated off p).1) →
      u.assembler = assembler → u.remoteSeqNo = s.remoteSeqNo →
      u.remoteLastAck = s.remoteLastAck → u.advertisedEdge = s.advertisedEdge →
      u.remoteWinShift = s.remoteWinShift → u.rxFinReceived = s.rxFinReceived →
      Held u ∧ Held (u.ackReply cx src dst repr).1 := by
    intro u hr hasm hn ha he hw hf
    have hlen : u.rxBuffer.len = s.rxBuffer.len + min n s.rxBuffer.window := by
      rw [hr]
      split
      · simp only [RingBuffer.len_enqueueUnallocated, RingBuffer.window, hrx, hcap]
      · simp_all
    have hcap' : u.rxBuffer.capacity = s.rxBuffer.capacity := by
      rw [hr]
      split <;> simp [hcap]
    have hn' : u.rcvNxt = s.rcvNxt.add (min n s.rxBuffer.window) := by
      simp only [rcvNxt, hn, hlen, add_add]
    have hone : (if s.rxFinReceived then 1 else 0) ≤ 1 := by split <;> decide
    have hroom := room_advance hrs ha he hn' (by omega)
    have hh : Held u := by
      refine ⟨by rw [hroom, hw]; exact Nat.le_trans (Nat.sub_le _ _) h.1, ?_⟩
      cases hfin : s.rxFinReceived with
      | true => exact Or.inl (hf.trans hfin)
      | false =>
        simp only [hfin, Bool.false_eq_true, ite_false] at hle
        right
        rw [hasm, hroom]
        omega
    refine ⟨hh, ackReply_held hh (by omega) ?_ (hw ▸ hshift)⟩
    simp only [RingBuffer.window] at hwin hroom ⊢
    omega
  dsimp only
  generalize (if n != 0 then (s.rxBuffer.writeUnallocated off p).1.enqueueUnallocated n
    else (s.rxBuffer.writeUnallocated off p).1) = rx at key ⊢
  repeat' split
  all_goals first
    | (with_reducible refine (key _ ?_ ?_ ?_ ?_ ?_ ?_ ?_).2 <;> rfl)
    | (refine (key _ ?_ ?_ ?_ ?_ ?_ ?_ ?_).1 <;> rfl)

theorem process_held (hr : repr.received) (hw : s.remoteWinShift ≤ 14)
    (hf : s.finMatchesState) (hrs : s.receiveSequence) (hadv : s.advertisedFitsBuffer)
    (hn : NoneHeld s) (h : Held s) : Held (s.process cx src dst repr).1 := by
  simp only [TcpRepr.received, Bool.and_eq_true, decide_eq_true_eq] at hr
  have hwin := ((advertisedFitsBuffer_iff s).mp hadv).2
  apply process_cases (fun o => Held o.1)
  · exact fun o ho => (checkAck_ends ho).held h (room_le hrs) hwin hw
  · exact fun _ o ho => (trimToWindow_ends ho).held h (room_le hrs) hwin hw
  · intro _ s' p off ho
    have hbytes := trimToWindow_fits (cx := cx) (src := src) (dst := dst) hr.2 hrs hadv
    have hkeeps := trimToWindow_keeps (cx := cx) (src := src) (dst := dst) hw hr.2 hrs
    rw [ho] at hbytes hkeeps
    replace hbytes := hbytes.2
    replace hkeeps := hkeeps.2
    obtain ⟨⟨last, rfl⟩, hp⟩ := trimToWindow_ok ho
    clear ho
    -- `trimToWindow` leaves the receive side alone.
    have hs : ∀ s' : Socket, s' = { s with localRxLastSeq := last } →
        s'.receiveSequence ∧ s'.finMatchesState ∧ s'.advertisedFitsBuffer ∧ NoneHeld s' ∧
        Held s' ∧ s'.remoteWinShift ≤ 14 ∧ RecvFits s' off p.size ∧
        Unopened s' p.size ∧
        (p.size = 0 ∨ s'.rxFinReceived = false ∧ off + p.size ≤ s'.room ∧
          off + p.size ≤ s'.rxBuffer.window) := by
      rintro _ rfl
      refine ⟨hrs, hf, advertisedFits_congr hadv (Or.inr ⟨rfl, rfl⟩) rfl rfl rfl rfl, hn,
        h.congr rfl rfl rfl rfl rfl rfl, hw, hkeeps, fun hst => ⟨by rw [hp hst]; rfl, hn ?_⟩,
        hbytes.imp_right fun hb => ⟨hb.1, hb.2, Nat.le_trans hb.2 hwin⟩⟩
      rcases hst with hst | hst <;> exact hst ▸ rfl
    obtain ⟨hrs', hf', hadv', hn', h', hw', hrecv, hu, hfit⟩ := hs _ rfl
    clear hs hbytes hkeeps hp
    generalize { s with localRxLastSeq := last } = s' at *
    split
    · rename_i hx
      exact (transition_ends hx).held h' (room_le hrs')
        ((advertisedFitsBuffer_iff s').mp hadv').2 hw'
    · rename_i t hx
      have ht := transition_held hrs' h' hu hfit hx
      have hk := transition_receiveSequence (cx := cx) (src := src) (dst := dst) (repr := repr)
        (control := s'.takenControl repr p off) (ackOfFin := (s'.ackedBy repr).ofFin)
        hrs' hf' hrecv
      have hk' := transition_remoteWinShift (cx := cx) (src := src) (dst := dst) (repr := repr)
        (control := s'.takenControl repr p off) (ackOfFin := (s'.ackedBy repr).ofFin) hw'
      have hk'' := transition_fits (cx := cx) (src := src) (dst := dst) (repr := repr)
        (control := s'.takenControl repr p off) (ackOfFin := (s'.ackedBy repr).ofFin)
        hrs' hadv'
      rw [hx] at hk hk' hk''
      simp only [TransitionKeeps, OkShift, TransFits] at hk hk' hk''
      dsimp only
      have hroom := ((advertisedFitsBuffer_iff _).mp
        (takeAck_updateTimers_advertisedFits t cx repr (n := (s'.ackedBy repr).len)
          (all := (s'.ackedBy repr).all) hk''.1)).2
      have f₁ := t.takeAck_receiveFrame cx repr (s'.ackedBy repr).len
      have f₂ := (t.takeAck cx repr (s'.ackedBy repr).len).updateTimers_receiveFrame cx repr
        (s'.ackedBy repr).len (s'.ackedBy repr).all
      have hheld : Held ((t.takeAck cx repr (s'.ackedBy repr).len).updateTimers cx repr
          (s'.ackedBy repr).len (s'.ackedBy repr).all) :=
        ht.1.congr (by simp only [rcvNxt, updateTimers_rxBuffer, takeAck_rxBuffer, f₂, f₁])
          (by rw [f₂.1, f₁.1]) (by rw [f₂.2.1, f₁.2.1]) (by simp) (by simp) (by simp)
      split
      · exact challengeAckReply_held hheld (room_le (by simpa using hk.1)) hroom (by simpa using hk')
      split
      · exact ackReply_held hheld (room_le (by simpa using hk.1)) hroom (by simpa using hk')
      · refine receive_held (by simpa using hk.1) (by simpa using hk') hroom hheld ?_
        have := ht.2
        unfold TextFits at this ⊢
        rwa [room_congr (s := t) (by simp) (by rw [f₂.2.2, f₁.2.2]) (by rw [f₂.1, f₁.1])
          (by rw [f₂.2.1, f₁.2.1]), updateTimers_rxBuffer, takeAck_rxBuffer,
          updateTimers_assembler, takeAck_assembler, updateTimers_rxFinReceived,
          takeAck_rxFinReceived]

end

/-! ## `prepare` and `dispatch` -/

/-- `prepare` resets the socket, or leaves alone what these invariants are
about, but for closing it. -/
theorem prepare_heldFrame (s : Socket) (cx : Context) :
    (∃ t : Socket, (s.prepare cx).1 = t.reset) ∨
      ((s.prepare cx).1.state = .closed ∨ (s.prepare cx).1.state = s.state) ∧
      (s.prepare cx).1.rcvNxt = s.rcvNxt ∧
      (s.prepare cx).1.remoteLastAck = s.remoteLastAck ∧
      (s.prepare cx).1.advertisedEdge = s.advertisedEdge ∧
      (s.prepare cx).1.remoteWinShift = s.remoteWinShift ∧
      (s.prepare cx).1.rxFinReceived = s.rxFinReceived ∧
      (s.prepare cx).1.assembler = s.assembler ∧
      (s.prepare cx).1.listenEndpoint = s.listenEndpoint ∧
      (s.prepare cx).1.localSeqNo = s.localSeqNo ∧
      (s.prepare cx).1.sndMax = s.sndMax := by
  have hst := s.runTimers_state cx.now
  have hle : (s.runTimers cx.now).listenEndpoint = s.listenEndpoint := runTimers_listenEndpoint
  have hun : (s.runTimers cx.now).localSeqNo = s.localSeqNo := runTimers_localSeqNo
  generalize hr : s.prepare cx = r
  apply Id.of_run_eq_wp hr
  vcgen [prepare]
  all_goals first
    | exact Or.inl ⟨_, rfl⟩
    | (simp +zetaDelta only [rcvNxt, runTimers_remoteLastAck, runTimers_advertisedEdge,
        runTimers_remoteSeqNo, runTimers_rxBuffer, runTimers_assembler, runTimers_remoteWinShift,
        runTimers_rxFinReceived, hle, hun, runTimers_sndMax, and_true]
       rcases hst with h | h <;> simp only [h, true_or, or_true])

/-- Only our SYN in SYN-SENT carries no ACK. -/
theorem prepare_noAck (s : Socket) (cx : Context) :
    ∀ sent, (s.prepare cx).2 = some sent →
      sent.packet.segment.ackNumber.isSome ∨ (s.prepare cx).1.state = .synSent := by
  generalize hr : s.prepare cx = r
  apply Id.of_run_eq_wp hr
  vcgen [prepare]
  all_goals (rename_i hsent; cases hsent)
  all_goals simp +zetaDelta only [Option.isSome_some, true_or]
  all_goals (right; simpa using ‹(_ == State.synSent) = true›)

theorem prepare_held {s : Socket} {cx : Context} (h : Held s) : Held (s.prepare cx).1 := by
  rcases s.prepare_heldFrame cx with ⟨t, ht⟩ | ⟨-, hn, ha, he, hw, hf, hasm, -⟩
  · rw [ht]
    exact .of_none rfl rfl
  · exact h.congr hn ha he hw hf hasm

theorem afterSend_receiveSide {s : Socket} {cx : Context} {sent : Sent} :
    (s.afterSend cx sent).remoteLastAck = sent.packet.segment.ackNumber ∧
      (s.afterSend cx sent).remoteSeqNo = s.remoteSeqNo ∧
      ∀ a, sent.packet.segment.ackNumber = some a → (s.afterSend cx sent).advertisedEdge =
        s.edgeAfter a (if sent.packet.segment.control == .syn
          then sent.packet.segment.windowLen.toNat
          else sent.packet.segment.windowLen.toNat <<< s.remoteWinShift.toNat) := by
  unfold afterSend
  simp only [Id.run, pure]
  refine ⟨?_, ?_, fun a ha => ?_⟩
  · repeat' split
    all_goals rfl
  · repeat' split
    all_goals rfl
  · simp only [ha]
    repeat' split
    all_goals rfl

theorem dispatch_held {s : Socket} {cx : Context} (hshift : s.remoteWinShift ≤ 14)
    (hrs : s.receiveSequence) (hadv : s.advertisedFitsBuffer) (hn : NoneHeld s) (h : Held s) :
    Held (s.dispatch cx).1 := by
  have hp := prepare_held (cx := cx) h
  have hpn := prepare_noneHeld (cx := cx) hn
  have hrs' := prepare_receiveSequence (cx := cx) hrs
  have hadv' := (prepare_fits (cx := cx) hadv).1
  have hsent := s.prepare_sent cx
  have hno := s.prepare_noAck cx
  unfold dispatch
  split
  · rename_i p sent heq
    rw [heq] at hp hpn hrs' hadv' hsent hno
    obtain ⟨hw, hack⟩ := hsent sent rfl
    replace hno := hno sent rfl
    dsimp only at hp hpn hrs' hadv' hw hack hno ⊢
    have hroom := ((advertisedFitsBuffer_iff p).mp hadv').2
    rcases hack with hk | hk
    · refine .of_none ?_ ?_
      · rw [afterSend_receiveSide.1, hk]
      · rw [afterSend_assembler]
        exact hpn (by rw [hno.resolve_left (by simp [hk])]; rfl)
    · refine hp.ack (a := p.rcvNxt) (room_le hrs') hroom (by rw [hw]; exact hshift)
        (by rw [afterSend_receiveSide.1, hk]) (afterSend_receiveSide.2.2 _ hk) ?_ ?_
        (by simp) (by simp) (by simp)
      · rw [rcvNxt, rcvNxt, afterSend_rxBuffer, afterSend_receiveSide.2.1]
      · split
        · exact le_scaled _ _
        · exact scaled_le_scaled _ _
  · rename_i p heq
    rw [heq] at hp
    exact hp

/-! ## A passive open before ESTABLISHED -/

/-- `passiveOpenAcked`, as a proposition. -/
def PassiveOk (s : Socket) : Prop :=
  s.listenEndpoint.port = 0 ∨ s.state ≠ .synSent ∧ (s.state = .synReceived →
    if s.sndMax = s.localSeqNo then s.remoteLastAck = none
    else s.remoteLastAck = some s.rcvNxt)

theorem passiveOpenAcked_iff (s : Socket) : s.passiveOpenAcked ↔ PassiveOk s := by
  unfold passiveOpenAcked PassiveOk
  rw [Bool.or_eq_true, beq_iff_eq]
  refine or_congr Iff.rfl ?_
  cases s.state <;> simp

theorem PassiveOk.congr {s t : Socket} (h : PassiveOk s)
    (hs : t.state = s.state ∨ t.state ≠ .synSent ∧ t.state ≠ .synReceived)
    (hl : t.listenEndpoint = s.listenEndpoint) (hm : t.sndMax = s.sndMax)
    (hu : t.localSeqNo = s.localSeqNo) (ha : t.remoteLastAck = s.remoteLastAck)
    (hn : t.rcvNxt = s.rcvNxt) : PassiveOk t := by
  unfold PassiveOk at h ⊢
  rw [hl, hm, hu, ha, hn]
  refine h.imp_right fun h => ?_
  rcases hs with hs | hs
  · rwa [hs]
  · exact ⟨hs.1, fun h' => absurd h' hs.2⟩

theorem PassiveOk.of_late {t : Socket} (h₁ : t.state ≠ .synSent) (h₂ : t.state ≠ .synReceived) :
    PassiveOk t := Or.inr ⟨h₁, fun h => absurd h h₂⟩

section
variable {s : Socket} {cx : Context} {src dst : IPAddr} {repr : TcpRepr}

theorem leaveSynReceived_passiveOk : PassiveOk s.leaveSynReceived := by
  unfold leaveSynReceived
  split <;> exact .of_late (by simp) (by simp)

/-- An ACK of RCV.NXT goes once our SYN has, in SYN-RECEIVED. -/
theorem ackReply_passiveOk (h : PassiveOk s)
    (hgone : s.state = .synReceived → s.sndMax ≠ s.localSeqNo) :
    PassiveOk (s.ackReply cx src dst repr).1 := by
  rw [ackReply_fst]
  refine h.imp_right fun h => ⟨h.1, fun hs => ?_⟩
  rw [ite_eq_right (hgone hs)]
  rfl

theorem challengeAckReply_passiveOk (h : PassiveOk s)
    (hgone : s.state = .synReceived → s.sndMax ≠ s.localSeqNo) :
    PassiveOk (s.challengeAckReply cx src dst repr).1 := by
  rw [challengeAckReply_fst]
  split
  · exact h
  · exact ackReply_passiveOk (h.congr (.inl rfl) rfl rfl rfl rfl (by simp only [rcvNxt])) hgone

theorem Ends.passiveOk {t : Socket} (he : Ends s cx src dst repr t) (h : PassiveOk s)
    (hgone : s.state = .synReceived → s.sndMax ≠ s.localSeqNo) : PassiveOk t := by
  cases he with
  | drop => exact h
  | challenge => exact challengeAckReply_passiveOk h hgone
  | ack => exact ackReply_passiveOk h hgone
  | challengeTimeWait hs =>
    refine .of_late ?_ ?_ <;>
      (rw [challengeAckReply_fst]; split <;> simp [ackReply_fst, hs])
  | ackTimeWait hs => refine .of_late ?_ ?_ <;> simp [ackReply_fst, hs]
  | leave => exact leaveSynReceived_passiveOk
  | closed => exact .of_late (by simp) (by simp)

/-- Before our SYN goes, `checkAck` lets an RST alone through in SYN-RECEIVED,
and answers nothing with an ACK. -/
theorem checkAck_unsent (hs : s.state = .synReceived) (hm : s.sndMax = s.localSeqNo) :
    match s.checkAck cx src dst repr with
    | .ok _ => repr.control = .rst
    | .error o => o.1 = s ∨ o.1 = s.leaveSynReceived := by
  have hno : ∀ a, s.acksSyn a = false := by intro a; simp [acksSyn, hm]
  unfold checkAck
  rw [hs]
  cases hc : repr.control <;> cases ha : repr.ackNumber <;>
    simp [hno, hm, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]

/-- An RST outside the window is dropped, before our SYN goes as after. -/
theorem trimToWindow_rst {o : Outcome} (hs : s.state = .synReceived)
    (hc : repr.control = .rst) (h : s.trimToWindow cx src dst repr = .error o) : o.1 = s := by
  unfold trimToWindow at h
  simp only [hs, hc] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; rfl)
    | simp_all

/-- `transition` reaches SYN-RECEIVED on a passive open from LISTEN alone, with
nothing sent, and never SYN-SENT. -/
theorem transition_passiveOk {t : Socket} {c : Control} {f : Bool} (h : PassiveOk s)
    (ht : s.transition cx src dst repr c f = .ok t) :
    t.listenEndpoint.port = 0 ∨ t.state ≠ .synSent ∧ (t.state = .synReceived →
      s.state = .listen ∧ t.sndMax = t.localSeqNo ∧ t.remoteLastAck = none) := by
  unfold transition at ht
  dsimp only at ht
  split at ht
  all_goals first
    | (cases ht; done)
    | cases ht
  all_goals first
    | exact Or.inr ⟨State.noConfusion, fun _ => ⟨‹_›, rfl, rfl⟩⟩
    | exact .inr ⟨State.noConfusion, State.noConfusion⟩
    | (refine Or.inl ?_
       have := h.resolve_right fun h' => h'.1 ‹_›
       simpa [takeSynOptions] using this)
    | (refine Or.inr ?_
       try split
       all_goals first
         | exact ⟨State.noConfusion, State.noConfusion⟩
         | simp [*])

theorem process_passiveOk (h : PassiveOk s) : PassiveOk (s.process cx src dst repr).1 := by
  by_cases hun : s.state = .synReceived ∧ s.sndMax = s.localSeqNo
  · have hcheck := checkAck_unsent (cx := cx) (src := src) (dst := dst) (repr := repr)
      hun.1 hun.2
    apply process_cases (fun o => PassiveOk o.1)
    · intro o ho
      rw [ho] at hcheck
      rcases hcheck with hc | hc <;> rw [hc]
      · exact h
      · exact leaveSynReceived_passiveOk
    · intro ho o ho'
      rw [ho] at hcheck
      rw [trimToWindow_rst hun.1 hcheck ho']
      exact h
    · intro ho s' p off ho'
      rw [ho] at hcheck
      obtain ⟨⟨last, rfl⟩, -⟩ := trimToWindow_ok ho'
      rw [takenControl_rst hcheck]
      simp only [transition, hun.1, throw, throwThe, MonadExceptOf.throw]
      exact leaveSynReceived_passiveOk
  · have hgone : s.state = .synReceived → s.sndMax ≠ s.localSeqNo := fun hs hm => hun ⟨hs, hm⟩
    apply process_cases (fun o => PassiveOk o.1)
    · exact fun o ho => (checkAck_ends ho).passiveOk h hgone
    · exact fun _ o ho => (trimToWindow_ends ho).passiveOk h hgone
    · intro hc s' p off ho
      obtain ⟨⟨last, rfl⟩, hp⟩ := trimToWindow_ok ho
      -- In LISTEN only a segment with no ACK goes on.
      have hack : s.state = .listen → repr.control ≠ .rst → repr.ackNumber = none := by
        intro hs hr
        unfold checkAck at hc
        rw [hs] at hc
        cases ha : repr.ackNumber with
        | none => rfl
        | some a =>
          cases hr' : repr.control <;>
            simp_all [throw, throwThe, MonadExceptOf.throw]
      have hs' : ∀ s' : Socket, s' = { s with localRxLastSeq := last } →
          s'.state = s.state ∧ PassiveOk s' := by
        rintro _ rfl
        exact ⟨rfl, h.congr (.inl rfl) rfl rfl rfl rfl rfl⟩
      obtain ⟨hst, h'⟩ := hs' _ rfl
      replace hgone : ({ s with localRxLastSeq := last } : Socket).state = .synReceived →
        ({ s with localRxLastSeq := last } : Socket).sndMax ≠
          ({ s with localRxLastSeq := last } : Socket).localSeqNo := hgone
      clear hs' ho
      generalize { s with localRxLastSeq := last } = s' at *
      split
      · rename_i hx
        exact (transition_ends hx).passiveOk h' hgone
      · rename_i t hx
        have ht := transition_passiveOk h' hx
        dsimp only
        generalize hu : (t.takeAck cx repr (s'.ackedBy repr).len).updateTimers cx repr
          (s'.ackedBy repr).len (s'.ackedBy repr).all = u
        have hus : u.state = t.state := by rw [← hu]; simp
        have hul : u.listenEndpoint = t.listenEndpoint := by rw [← hu]; simp
        by_cases hsyn : t.state = .synReceived ∧ t.listenEndpoint.port ≠ 0
        · obtain ⟨hl, hm, hla⟩ := (ht.resolve_left hsyn.2).2 hsyn.1
          have hnr : repr.control ≠ .rst := by
            intro hr
            rw [takenControl_rst hr] at hx
            simp [transition, hl, throw, throwThe, MonadExceptOf.throw] at hx
          have hnone := hack (hst ▸ hl) hnr
          have hcl : s'.challengedInLastAck (s'.ackedBy repr) = false := by
            simp [challengedInLastAck, hl]
          -- A SYN brought it here, and so no FIN.
          have hgap : s'.finAfterGap repr p off = false := by
            cases hg : s'.finAfterGap repr p off with
            | false => rfl
            | true =>
              simp only [finAfterGap, Bool.and_eq_true, beq_iff_eq] at hg
              simp only [takenControl, hg.1.1.1, Control.quashPsh] at hx
              split at hx <;> simp [transition, hl, throw, throwThe, MonadExceptOf.throw] at hx
          rw [hcl, hgap, hp (Or.inl (hst ▸ hl)), receive_empty]
          simp only [Bool.false_eq_true, ite_false]
          refine Or.inr ⟨by rw [hus, hsyn.1]; exact nofun, fun _ => ?_⟩
          have h1 : u.sndMax = t.sndMax := by rw [← hu, updateTimers_sndMax.1, takeAck_sndMax]
          have h2 : u.localSeqNo = t.localSeqNo := by
            rw [← hu, updateTimers_sndMax.2.1, (takeAck_none t cx repr _ (currentAck_none hnone)).1]
          have h3 : u.remoteLastAck = none := by
            rw [← hu, (updateTimers_receiveFrame ..).1, (takeAck_receiveFrame ..).1, hla]
          rw [ite_eq_left (by rw [h1, h2, hm])]
          exact h3
        · -- Any other state it reaches is a later one.
          have hpass : ∀ v : Socket, v.state = u.state → v.listenEndpoint = u.listenEndpoint →
              PassiveOk v := by
            intro v hv hv'
            by_cases hport : t.listenEndpoint.port = 0
            · exact Or.inl (by rw [hv', hul, hport])
            · exact .of_late (by rw [hv, hus]; exact (ht.resolve_left hport).1)
                (by rw [hv, hus]; exact fun h => hsyn ⟨h, hport⟩)
          split
          · refine hpass _ ?_ ?_ <;> (rw [challengeAckReply_fst]; split <;> rfl)
          split
          · exact hpass _ rfl rfl
          · exact hpass _ (by simp) (by simp)

end

theorem ne_synReceived {a b : State} (h : a = b) (hb : b ≠ .synReceived) :
    a ≠ .synReceived := h ▸ hb

/-- In SYN-RECEIVED only our SYN goes, at SND.UNA and with an ACK. -/
theorem prepare_synReceived (s : Socket) (cx : Context) :
    ∀ sent, (s.prepare cx).2 = some sent → (s.prepare cx).1.state ≠ .synReceived ∨
      sent.packet.segment.seqNumber.add sent.packet.segment.segmentLen =
        (s.prepare cx).1.localSeqNo.add 1 := by
  generalize hr : s.prepare cx = r
  apply Id.of_run_eq_wp hr
  vcgen [prepare]
  all_goals (rename_i hsent; cases hsent)
  -- Any other state.
  all_goals try first
    | with_reducible exact Or.inl (ne_synReceived ‹_ = State.closed› (by decide))
    | with_reducible exact Or.inl (ne_synReceived ‹_ = State.listen› (by decide))
    | with_reducible exact Or.inl (ne_synReceived ‹_ = State.synSent› (by decide))
    | with_reducible exact Or.inl (ne_synReceived ‹_ = State.established› (by decide))
    | with_reducible exact Or.inl (ne_synReceived ‹_ = State.finWait1› (by decide))
    | with_reducible exact Or.inl (ne_synReceived ‹_ = State.finWait2› (by decide))
    | with_reducible exact Or.inl (ne_synReceived ‹_ = State.closeWait› (by decide))
    | with_reducible exact Or.inl (ne_synReceived ‹_ = State.closing› (by decide))
    | with_reducible exact Or.inl (ne_synReceived ‹_ = State.lastAck› (by decide))
    | with_reducible exact Or.inl (ne_synReceived ‹_ = State.timeWait› (by decide))
  -- Our SYN is no keep-alive.
  all_goals simp_all +zetaDelta [TcpRepr.isEmpty, TcpRepr.segmentLen, Control.len]

theorem prepare_passiveOk {s : Socket} {cx : Context} (h : PassiveOk s) :
    PassiveOk (s.prepare cx).1 := by
  rcases s.prepare_heldFrame cx with ⟨t, ht⟩ | ⟨hs, hn, ha, -, -, -, -, hl, hu, hm⟩
  · rw [ht]
    exact .of_late (by simp [Socket.reset]) (by simp [Socket.reset])
  · refine h.congr (hs.symm.imp_right fun hs => ?_) hl hm hu ha hn
    rw [hs]
    exact ⟨nofun, nofun⟩

theorem dispatch_passiveOk {s : Socket} {cx : Context} (hb : SentOk s) (h : PassiveOk s) :
    PassiveOk (s.dispatch cx).1 := by
  have hp := prepare_passiveOk (cx := cx) h
  have hb' := prepare_sentOk (cx := cx) hb
  have hsent := s.prepare_sent cx
  have hno := s.prepare_noAck cx
  have hsyn := s.prepare_synReceived cx
  unfold dispatch
  split
  · rename_i p sent heq
    rw [heq] at hp hb' hsent hno hsyn
    replace hsent := (hsent sent rfl).2
    replace hno := hno sent rfl
    replace hsyn := hsyn sent rfl
    dsimp only at hp hb' hsent hno hsyn ⊢
    refine (show _ ∨ _ from hp).imp (fun h => by rw [afterSend_listenEndpoint]; exact h) fun h => ?_
    rw [afterSend_state]
    refine ⟨h.1, fun hs => ?_⟩
    -- What was sent moves SND.NXT one past our SYN.
    have hmax : (p.afterSend cx sent).sndMax ≠ (p.afterSend cx sent).localSeqNo := by
      rw [afterSend_sndMax.1, afterSend_sndMax.2.1, hsyn.resolve_left (absurd hs)]
      have hd : dist p.localSeqNo p.sndMax ≤ 1 := by
        have := hb'.1
        have hz := hb'.2 (by rw [hs]; rfl)
        simpa [hs, hz, unackedControl, sentFlags] using this
      have := eq_add_dist p.localSeqNo p.sndMax
      have h1 : p.localSeqNo.add 1 ≠ p.localSeqNo := by
        intro h'
        have := dist_self_add p.localSeqNo 1
        rw [h', dist_self] at this
        omega
      intro h'
      unfold SeqNum.max at h'
      split at h'
      · rename_i hgt
        rw [h', sgt_eq, dist_add_self] at hgt
        simp at hgt
      · exact h1 h'
    rw [ite_eq_right hmax, afterSend_receiveSide.1]
    rcases hsent with hk | hk
    · exact absurd (hno.resolve_left (by simp [hk])) (by simp [hs])
    · rw [hk, rcvNxt, rcvNxt, afterSend_rxBuffer, afterSend_receiveSide.2.1]
  · rename_i p heq
    rw [heq] at hp
    exact hp

/-! ## Every step -/

/-- Every step keeps `Held`, on what the other invariants say of the receive
side. -/
theorem Step.held {s s' : Socket} (h : Step s s') (hw : s.windowScalesInRange)
    (hf : s.finMatchesState) (hrs : s.receiveSequence) (hadv : s.advertisedFitsBuffer)
    (hn : NoneHeld s) (hh : Held s) : Held s' := by
  simp only [Socket.windowScalesInRange, Bool.and_eq_true, decide_eq_true_eq] at hw
  replace hw := hw.1
  -- What `recv` takes off the buffer moves RCV.NXT nowhere.
  have hdeq : ∀ (t : Socket) (k : Nat), t.remoteSeqNo = s.remoteSeqNo.add k →
      t.rxBuffer.len + k = s.rxBuffer.len → t.rcvNxt = s.rcvNxt := by
    intro t k h₁ h₂
    simp only [rcvNxt, h₁, add_add, ← h₂, Nat.add_comm]
  cases h with
  | process _ hr => exact process_held hr hw hf hrs hadv hn hh
  | prepare => exact prepare_held hh
  | dispatch => exact dispatch_held hw hrs hadv hn hh
  | listen h => obtain ⟨_, rfl⟩ := listen_ok h; exact .of_none rfl rfl
  | connect h => obtain ⟨_, rfl⟩ := connect_ok h; exact .of_none rfl rfl
  | sendSlice h => obtain ⟨_, _, rfl⟩ := sendSlice_ok h; exact hh.congr rfl rfl rfl rfl rfl rfl
  | recv h =>
    obtain ⟨_, rfl⟩ := recv_ok h
    exact hh.congr (hdeq _ _ rfl (RingBuffer.len_dequeueMany ..)) rfl rfl rfl rfl rfl
  | recvSlice h =>
    rw [recvSlice_ok h]
    exact hh.congr (hdeq _ _ rfl (RingBuffer.len_dequeueSlice ..)) rfl rfl rfl rfl rfl
  | reset => exact .of_none rfl rfl
  | close =>
    simp only [Socket.close]
    split <;> exact hh.congr rfl rfl rfl rfl rfl rfl
  | abort => exact hh.congr rfl rfl rfl rfl rfl rfl
  | setKeepAlive => simp only [Socket.setKeepAlive]; split <;> exact hh
  | setHopLimit => simp only [Socket.setHopLimit]; split <;> exact hh
  | setCongestionControl => rename_i c; cases c <;> exact hh
  | _ => exact hh

theorem Step.passiveOk {s s' : Socket} (h : Step s s') (hb : SentOk s) (hp : PassiveOk s) :
    PassiveOk s' := by
  have hlate : ∀ t : Socket, t.state = .closed ∨ t.state = .listen → PassiveOk t := by
    intro t ht
    exact .of_late (by rcases ht with ht | ht <;> simp [ht])
      (by rcases ht with ht | ht <;> simp [ht])
  have hdeq : ∀ (t : Socket) (k : Nat), t.remoteSeqNo = s.remoteSeqNo.add k →
      t.rxBuffer.len + k = s.rxBuffer.len → t.rcvNxt = s.rcvNxt := by
    intro t k h₁ h₂
    simp only [rcvNxt, h₁, add_add, ← h₂, Nat.add_comm]
  cases h with
  | process => exact process_passiveOk hp
  | prepare => exact prepare_passiveOk hp
  | dispatch => exact dispatch_passiveOk hb hp
  | listen h => obtain ⟨_, rfl⟩ := listen_ok h; exact hlate _ (.inr rfl)
  | connect h => obtain ⟨_, rfl⟩ := connect_ok h; exact Or.inl rfl
  | sendSlice h =>
    obtain ⟨_, _, rfl⟩ := sendSlice_ok h
    exact hp.congr (.inl rfl) rfl rfl rfl rfl rfl
  | recv h =>
    obtain ⟨_, rfl⟩ := recv_ok h
    exact hp.congr (.inl rfl) rfl rfl rfl rfl (hdeq _ _ rfl (RingBuffer.len_dequeueMany ..))
  | recvSlice h =>
    rw [recvSlice_ok h]
    exact hp.congr (.inl rfl) rfl rfl rfl rfl (hdeq _ _ rfl (RingBuffer.len_dequeueSlice ..))
  | reset => exact hlate _ (.inl rfl)
  | close =>
    simp only [Socket.close]
    split
    all_goals first
      | exact hp
      | exact hp.congr (.inl rfl) rfl rfl rfl rfl rfl
      | exact .of_late State.noConfusion State.noConfusion
  | abort => exact hlate _ (.inl rfl)
  | setKeepAlive => simp only [Socket.setKeepAlive]; split <;> exact hp
  | setHopLimit => simp only [Socket.setHopLimit]; split <;> exact hp
  | setCongestionControl => rename_i c; cases c <;> exact hp
  | bind hs => exact hlate _ (.inl hs)
  | _ => exact hp

/-- Every step keeps what is left of the window within what an ACK can offer,
while the window scales are in range, the receive side's invariants hold and
nothing is held before ESTABLISHED. -/
theorem Step.windowFitsScale {s s' : Socket} (h : Step s s') (hw : s.windowScalesInRange)
    (hf : s.finMatchesState) (hrs : s.receiveSequence) (hadv : s.advertisedFitsBuffer)
    (hq : s.queuesMatchState) (hh : s.heldBeforeEdge) (hs : s.windowFitsScale) :
    s'.windowFitsScale :=
  (windowFitsScale_iff s').mpr (h.held hw hf hrs hadv ((queuesMatchState_iff' s).mp hq).2
    ⟨(windowFitsScale_iff s).mp hs, (heldBeforeEdge_iff s).mp hh⟩).1

/-- Every step keeps the data held out of order before the window's right edge,
until the peer's FIN, on the assumptions of `Step.windowFitsScale`. -/
theorem Step.heldBeforeEdge {s s' : Socket} (h : Step s s') (hw : s.windowScalesInRange)
    (hf : s.finMatchesState) (hrs : s.receiveSequence) (hadv : s.advertisedFitsBuffer)
    (hq : s.queuesMatchState) (hs : s.windowFitsScale) (hh : s.heldBeforeEdge) :
    s'.heldBeforeEdge :=
  (heldBeforeEdge_iff s').mpr (h.held hw hf hrs hadv ((queuesMatchState_iff' s).mp hq).2
    ⟨(windowFitsScale_iff s).mp hs, (heldBeforeEdge_iff s).mp hh⟩).2

/-- Every step keeps what a passive open has sent before ESTABLISHED, while what
was sent fits the queue. -/
theorem Step.passiveOpenAcked {s s' : Socket} (h : Step s s') (hn : s.sentFitsQueue)
    (hq : s.queuesMatchState) (hp : s.passiveOpenAcked) : s'.passiveOpenAcked :=
  (passiveOpenAcked_iff s').mpr (h.passiveOk
    ⟨(sentFitsQueue_iff s).mp hn, ((queuesMatchState_iff' s).mp hq).1⟩
    ((passiveOpenAcked_iff s).mp hp))

theorem new_windowFitsScale (rx tx : Nat) : (new rx tx).windowFitsScale :=
  (windowFitsScale_iff _).mpr (Held.of_none rfl rfl).1

theorem new_heldBeforeEdge (rx tx : Nat) : (new rx tx).heldBeforeEdge :=
  (heldBeforeEdge_iff _).mpr (Held.of_none rfl rfl).2

theorem new_passiveOpenAcked (rx tx : Nat) : (new rx tx).passiveOpenAcked := rfl

end Smollet.TCP.Socket
