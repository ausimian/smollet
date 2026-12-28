import Smollet.TCP.Invariants.ReceiveSequence

/-!
# The receive window fits the buffer

Every step keeps the window advertised within the receive buffer's free
space (`advertisedFitsBuffer`), and the out-of-order data the assembler holds
within it too (`assemblerFitsWindow`).

What is left of the window, from RCV.NXT to the right edge (`room`), is set
afresh by each ACK to at most the free space (`ackReply`, `afterSend`), and
by the peer's SYN|ACK in SYN-SENT to the window our SYN carried. Between ACKs
RCV.NXT moves only by data queued in order, which takes as much off the free
space as off the room, and by the peer's FIN. `trimToWindow` keeps data inside
the room, so the assembler, which ends where the furthest data does, stays
within the free space too.
-/

set_option experimental.vcgen true

namespace Smollet.TCP.Socket

open Smollet.Storage Smollet.Wire Std.WP SeqNum
open Std.Net (IPAddr)

/-! ## What is left of the window -/

/-- What is left of the window advertised: from RCV.NXT to its furthest right
edge, while the edge is ahead. -/
def room (s : Socket) : Nat :=
  let (start, edge) := s.receiveWindow
  if SeqNum.slt start edge then edge.diff start else 0

theorem advertisedFitsBuffer_eq (s : Socket) :
    s.advertisedFitsBuffer =
      ((s.state != .synSent || decide (s.remoteLastWin.toNat ≤ s.rxBuffer.window)) &&
        decide (s.room ≤ s.rxBuffer.window)) := by
  unfold advertisedFitsBuffer room
  generalize s.receiveWindow = w
  obtain ⟨start, edge⟩ := w
  dsimp only
  congr 1
  split <;> simp_all

theorem advertisedFitsBuffer_iff (s : Socket) :
    s.advertisedFitsBuffer ↔
      (s.state = .synSent → s.remoteLastWin.toNat ≤ s.rxBuffer.window) ∧
        s.room ≤ s.rxBuffer.window := by
  rw [advertisedFitsBuffer_eq]
  by_cases h : s.state = .synSent <;> simp [h]

theorem room_none {s : Socket} (h : s.remoteLastAck = none) : s.room = 0 := by
  simp [room, receiveWindow, h, slt_irrefl]

theorem room_some {s : Socket} {a : SeqNum} (h : s.remoteLastAck = some a) :
    s.room = if SeqNum.slt s.rcvNxt s.advertisedEdge then dist s.rcvNxt s.advertisedEdge
      else 0 := by
  simp only [room, receiveWindow, h, rcvNxt, SeqNum.diff, SeqNum.max]
  split
  · -- The edge is behind RCV.NXT.
    rename_i hgt
    have : slt (s.remoteSeqNo.add s.rxBuffer.len) s.advertisedEdge = false := by
      simp only [sgt_eq, slt_eq, decide_eq_true_eq, decide_eq_false_iff_not] at hgt ⊢
      omega
    simp [this, slt_irrefl]
  · rfl

/-- Just after an ACK of RCV.NXT with a window of `k`, the room is at most
`k`. -/
theorem room_le_of_ack {s : Socket} {a : SeqNum} {k : Nat} (h : s.remoteLastAck = some a)
    (he : s.advertisedEdge = s.rcvNxt.add k) : s.room ≤ k := by
  rw [room_some h, he]
  split
  · rw [dist_self_add]
    exact Nat.mod_le _ _
  · exact Nat.zero_le _

/-- Measured from the last ACK `a`, the room is the edge's distance less
RCV.NXT's. -/
theorem room_measured {s : Socket} {a : SeqNum} (h : s.receiveSequence)
    (ha : s.remoteLastAck = some a) :
    s.room = a.dist s.advertisedEdge - a.dist s.rcvNxt := by
  simp only [receiveSequence, ha, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨-, he, hr⟩ := h
  rw [room_some ha]
  have hr' : a.dist s.rcvNxt ≤ a.dist s.advertisedEdge + 1 := by split at hr <;> omega
  clear hr
  rw [← add_dist a s.rcvNxt, ← add_dist a s.advertisedEdge]
  simp only [slt_eq, dist_add_add, dist_self_add]
  generalize a.dist s.rcvNxt = r at *
  generalize a.dist s.advertisedEdge = e at *
  have hr'' : r % 2 ^ 32 = r := Nat.mod_eq_of_lt (by omega)
  have he' : e % 2 ^ 32 = e := Nat.mod_eq_of_lt (by omega)
  simp only [hr'', he']
  split <;> rename_i hs <;> simp only [decide_eq_true_eq] at hs <;> omega

/-! ## The window advertised -/

theorem sat16_le (n : Nat) : (sat16 n).toNat ≤ n := by
  simp only [sat16, Nat.toUInt16_eq, UInt16.toNat_ofNat']
  omega

theorem scaledWindow_le (s : Socket) : s.scaledWindow.toNat ≤ s.rxBuffer.window :=
  Nat.le_trans (sat16_le _) (Nat.shiftRight_le _ _)

theorem scaledWindow_shift_le (s : Socket) :
    s.scaledWindow.toNat <<< s.remoteWinShift.toNat ≤ s.rxBuffer.window := by
  have h := sat16_le (s.rxBuffer.window >>> s.remoteWinShift.toNat)
  unfold scaledWindow
  generalize s.remoteWinShift.toNat = k at *
  rw [Nat.shiftLeft_eq]
  calc (sat16 (s.rxBuffer.window >>> k)).toNat * 2 ^ k
      ≤ (s.rxBuffer.window >>> k) * 2 ^ k := Nat.mul_le_mul_right _ h
    _ ≤ s.rxBuffer.window := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_mul_le_self _ _

/-! ## Moving RCV.NXT and the edge -/

/-- A socket whose receive side is `s`'s has its room. -/
theorem room_congr {s t : Socket} (hr : t.rxBuffer = s.rxBuffer)
    (hn : t.remoteSeqNo = s.remoteSeqNo) (ha : t.remoteLastAck = s.remoteLastAck)
    (he : t.advertisedEdge = s.advertisedEdge) : t.room = s.room := by
  unfold room receiveWindow
  rw [hr, hn, ha, he]

/-- A socket whose receive side is `s`'s keeps the invariant, if it is not
in SYN-SENT or has `s`'s state and SYN window. -/
theorem advertisedFits_congr {s t : Socket} (h : s.advertisedFitsBuffer)
    (hs : t.state ≠ .synSent ∨ t.state = s.state ∧ t.remoteLastWin = s.remoteLastWin)
    (hr : t.rxBuffer = s.rxBuffer) (hn : t.remoteSeqNo = s.remoteSeqNo)
    (ha : t.remoteLastAck = s.remoteLastAck) (he : t.advertisedEdge = s.advertisedEdge) :
    t.advertisedFitsBuffer := by
  rw [advertisedFitsBuffer_iff] at h ⊢
  rw [room_congr hr hn ha he, hr]
  refine ⟨fun hst => ?_, h.2⟩
  rcases hs with hs | ⟨hs, hw⟩
  · exact absurd hst hs
  · rw [hw]
    exact h.1 (hs ▸ hst)

/-- RCV.NXT moving `m` on, the edge staying, takes `m` off the room. -/
theorem room_advance {s t : Socket} {m : Nat} (h : s.receiveSequence)
    (ha : t.remoteLastAck = s.remoteLastAck) (he : t.advertisedEdge = s.advertisedEdge)
    (hn : t.rcvNxt = s.rcvNxt.add m) (hm : m ≤ 2 ^ 30 + 1) : t.room = s.room - m := by
  cases hla : s.remoteLastAck with
  | none => rw [room_none (ha.trans hla), room_none hla, Nat.zero_sub]
  | some a =>
    rw [room_measured h hla, room_some (ha.trans hla), hn, he]
    simp only [receiveSequence, hla, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨-, he', hr⟩ := h
    have hr' : a.dist s.rcvNxt ≤ a.dist s.advertisedEdge + 1 := by split at hr <;> omega
    clear hr
    rw [← add_dist a s.rcvNxt, ← add_dist a s.advertisedEdge]
    simp only [slt_eq, dist_add_add, dist_self_add, add_add]
    generalize a.dist s.rcvNxt = r at *
    generalize a.dist s.advertisedEdge = e at *
    have hr'' : r % 2 ^ 32 = r := Nat.mod_eq_of_lt (by omega)
    have he'' : e % 2 ^ 32 = e := Nat.mod_eq_of_lt (by omega)
    have hrm : (r + m) % 2 ^ 32 = r + m := Nat.mod_eq_of_lt (by omega)
    simp only [hr'', he'', hrm]
    split <;> rename_i hs <;> simp only [decide_eq_true_eq] at hs <;> omega

/-! ## Trimming to the window -/

/-- Distances between numbers measured from one base, all under 2³². -/
theorem dist_at (w : SeqNum) {p q : Nat} (hp : p < 2 ^ 32) (hq : q < 2 ^ 32) :
    dist (w.add p) (w.add q) = if p ≤ q then q - p else 2 ^ 32 + q - p := by
  rw [dist_add_add, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq]
  split
  · rw [show q + 2 ^ 32 - p = (q - p) + 2 ^ 32 by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [show q + 2 ^ 32 - p = 2 ^ 32 + q - p by omega]
    exact Nat.mod_eq_of_lt (by omega)

/-- Data `trimToWindow` keeps from a segment `y` past the window's start `w`
with `n` bytes, in a window of `d`, ends by the edge, whatever its offset in
the window. -/
theorem trim_within (w : SeqNum) {d y n : Nat} (hd : d ≤ 2 ^ 30) (hy : y < 2 ^ 32)
    (hn : n ≤ 0xFFFF) (h : segmentInWindow (w.add y) ((w.add y).add n) w (w.add d)) :
    dist w (w.max (w.add y)) +
      (dist (w.add y) ((w.add d).min ((w.add y).add n)) -
        dist (w.add y) (w.max (w.add y))) ≤ d := by
  -- Everything measured from `w`.
  have hw : w = w.add 0 := (add_zero w).symm
  generalize hz : dist w ((w.add y).add n) = z
  have hz' : (w.add y).add n = w.add z := by rw [← hz, add_dist]
  have hzv : z = (y + n) % 2 ^ 32 := by rw [← hz, add_add, dist_self_add]
  have hzl : z < 2 ^ 32 := by rw [hzv]; exact Nat.mod_lt _ (by decide)
  rw [hz'] at h ⊢
  clear hz hz'
  rw [hw] at h ⊢
  have h0 : (0 : Nat) < 2 ^ 32 := by decide
  have hdl : d < 2 ^ 32 := by omega
  have hm : 2 ^ 32 - 1 < 2 ^ 32 := by decide
  have hz1 : z ≤ 2 ^ 32 - 1 := by omega
  simp only [segmentInWindow, SeqNum.max, SeqNum.min, SeqNum.sle, slt_eq, sgt_eq, beq_eq,
    sub_one, add_add, Nat.zero_add] at h ⊢
  simp only [apply_ite (SeqNum.dist (w.add 0)), apply_ite (SeqNum.dist (w.add y))]
  simp only [dist_at w h0 hy, dist_at w hy h0, dist_at w hy hzl, dist_at w hzl h0,
    dist_at w h0 hdl, dist_at w hzl hdl, dist_at w hdl hzl, dist_at w hy hdl, dist_at w hdl hy,
    dist_at w hzl hm, dist_at w h0 h0, dist_at w hy hy]
    at h ⊢
  simp only [Nat.zero_le, ite_true, Nat.sub_zero, Nat.le_zero, Nat.zero_sub, hz1,
    Nat.add_zero] at h ⊢
  by_cases c1 : y = 0 <;> by_cases c2 : y ≤ z <;> by_cases c3 : d ≤ y <;> by_cases c4 : z = 0 <;>
    by_cases c5 : z ≤ d <;> by_cases c6 : d ≤ z <;>
    simp [c1, c2, c3, c4, c5, c6] at h ⊢
  all_goals (repeat' split) <;> (try split at h) <;> omega

/-! ## ACKs -/

section
variable {s : Socket} {cx : Context} {src dst : IPAddr} {repr : TcpRepr}

/-- An ACK sets the room to the window it advertises, which fits. -/
theorem ackReply_advertisedFits (s : Socket) (cx : Context) (src dst : IPAddr)
    (repr : TcpRepr) : (s.ackReply cx src dst repr).1.advertisedFitsBuffer := by
  obtain ⟨k, hk, -, hle⟩ := s.edgeAfter_eq (s.remoteSeqNo.add s.rxBuffer.len)
    (s.scaledWindow.toNat <<< s.remoteWinShift.toNat)
  have hwin := scaledWindow_shift_le s
  rw [advertisedFitsBuffer_iff, ackReply_fst]
  exact ⟨fun _ => scaledWindow_le s, Nat.le_trans (room_le_of_ack rfl hk)
    (show k ≤ s.rxBuffer.window by omega)⟩

theorem leaveSynReceived_advertisedFits (h : s.advertisedFitsBuffer) :
    s.leaveSynReceived.advertisedFitsBuffer :=
  advertisedFits_congr h (.inl s.leaveSynReceived_state_ne) (by simp) (by simp) (by simp) (by simp)

theorem challengeAckReply_advertisedFits (h : s.advertisedFitsBuffer) :
    (s.challengeAckReply cx src dst repr).1.advertisedFitsBuffer := by
  rw [challengeAckReply_fst]
  split
  · exact h
  · exact ackReply_advertisedFits ..

theorem challengeAckReply_rx :
    (s.challengeAckReply cx src dst repr).1.rxBuffer = s.rxBuffer ∧
      (s.challengeAckReply cx src dst repr).1.assembler = s.assembler := by
  rw [challengeAckReply_fst]
  split <;> exact ⟨rfl, rfl⟩

end

/-! ## Trimming a segment -/

/-- What `trimToWindow` must keep: the invariant and the receive buffer and
assembler if it ends processing, and otherwise the socket, with data that
fits the receive buffer's free space. -/
def TrimFits (s : Socket) (seq : SeqNum) : Except Outcome (Socket × ByteArray × Nat) → Prop
  | .ok (s', p, off) => (s' = s ∨ s' = { s with localRxLastSeq := some seq }) ∧
      (p.size = 0 ∨ s.rxFinReceived = false ∧ off + p.size ≤ s.room)
  | .error o => o.1.advertisedFitsBuffer ∧ o.1.rxBuffer = s.rxBuffer ∧
      o.1.assembler = s.assembler

theorem trimToWindow_fits {s : Socket} {cx : Context} {src dst : IPAddr} {repr : TcpRepr}
    (hn : repr.payload.size ≤ 0xFFFF) (h : s.receiveSequence) (hadv : s.advertisedFitsBuffer) :
    TrimFits s repr.seqNumber (s.trimToWindow cx src dst repr) := by
  unfold trimToWindow
  split
  · exact ⟨Or.inl rfl, Or.inl (by simp)⟩
  · exact ⟨Or.inl rfl, Or.inl (by simp)⟩
  rename_i hl hs
  dsimp only
  split
  · -- An RST keeps no text.
    split
    · exact ⟨Or.inr rfl, Or.inl (by simp)⟩
    · exact ⟨hadv, rfl, rfl⟩
  split
  · rename_i hin
    simp only [TrimFits, pure, Except.pure]
    refine ⟨by simp, ?_⟩
    -- After the peer's FIN the text is ignored.
    split
    · exact Or.inl (by simp)
    rename_i hfin
    rw [laterFinLen_eq_zero hfin, SeqNum.add_zero] at hin
    unfold receiveWindow at hin ⊢
    revert hin
    cases hla : s.remoteLastAck with
    | none =>
      intro hin
      have := trim_empty _ _ hn (by simpa [finAlone] using hin)
      exact Or.inl (by simp [ByteArray.size_extract, this])
    | some a =>
      intro hin
      rw [room_measured h hla]
      simp only [receiveSequence, hla, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨-, he, hr⟩ := h
      simp only [hfin, Bool.false_eq_true, ite_false, Nat.add_zero] at hr
      simp only [rcvNxt] at he hr ⊢
      dsimp only at hin ⊢
      rw [max_edge a he hr] at hin ⊢
      rcases Bool.or_eq_true_iff.mp hin with hin | hin
      case inr =>
        -- Only the FIN is new: no text is kept.
        simp only [finAlone, Bool.and_eq_true, beq_iff_eq] at hin
        have := trim_old a _ _ _ he hr hn hin.2
        simp only [SeqNum.diff, ByteArray.size_extract]
        exact Or.inl (by omega)
      refine Or.inr ⟨by simpa using hfin, ?_⟩
      generalize s.remoteSeqNo.add s.rxBuffer.len = w at *
      have hd : dist w s.advertisedEdge = a.dist s.advertisedEdge - a.dist w := by
        rw [← add_dist a w, ← add_dist a s.advertisedEdge, dist_at a (dist_lt _ _) (dist_lt _ _)]
        simp only [dist_self_add, Nat.mod_eq_of_lt (dist_lt _ _), hr, ↓reduceIte]
      rw [eq_add_dist w s.advertisedEdge, eq_add_dist w repr.seqNumber] at hin
      have := trim_within w (d := dist w s.advertisedEdge) (y := dist w repr.seqNumber)
        (by omega) (dist_lt _ _) hn hin
      rw [← eq_add_dist w s.advertisedEdge, ← eq_add_dist w repr.seqNumber] at this
      simp only [SeqNum.diff, ByteArray.size_extract]
      have := Nat.min_le_left (dist repr.seqNumber (s.advertisedEdge.min
        (repr.seqNumber.add repr.payload.size))) repr.payload.size
      omega
  · repeat' split
    all_goals simp only [TrimFits, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
    all_goals refine ⟨?_, ?_, ?_⟩
    all_goals first
      | trivial
      | with_reducible rfl
      | with_reducible exact hadv
      | with_reducible exact challengeAckReply_advertisedFits hadv
      | with_reducible exact ackReply_advertisedFits ..
      | with_reducible exact challengeAckReply_rx.1
      | with_reducible exact challengeAckReply_rx.2
      | exact challengeAckReply_advertisedFits
          (advertisedFits_congr hadv (Or.inr ⟨rfl, rfl⟩) rfl rfl rfl rfl)
      | exact challengeAckReply_rx.1
      | exact challengeAckReply_rx.2

/-! ## Receiving data -/

theorem assemblerFitsWindow_iff (s : Socket) :
    s.assemblerFitsWindow ↔ Assembler.reach s.assembler.contigs ≤ s.rxBuffer.window := by
  simp [assemblerFitsWindow, Assembler.reach]

theorem receive_fits {s : Socket} {cx : Context} {src dst : IPAddr} {repr : TcpRepr}
    {payload : ByteArray} {offset : Nat} (h : s.receiveSequence)
    (hfit : RecvFits s offset payload.size) (hadv : s.advertisedFitsBuffer)
    (hbytes : payload.size = 0 ∨ offset + payload.size ≤ s.rxBuffer.window) :
    (s.receive cx src dst repr payload offset).1.advertisedFitsBuffer ∧
      (s.assemblerFitsWindow → (s.receive cx src dst repr payload offset).1.assemblerFitsWindow) := by
  unfold receive
  split
  · exact ⟨hadv, id⟩
  rename_i hsize
  simp only [beq_iff_eq] at hsize
  replace hbytes := hbytes.resolve_left hsize
  rcases hfit with hz | ⟨hss, -, hfit⟩
  · exact absurd hz hsize
  split
  · exact ⟨ackReply_advertisedFits .., id⟩
  rename_i assembler contigLen hok
  have hreach := Assembler.addThenRemoveFront_reach hok
  have hrx := RingBuffer.len_writeUnallocated s.rxBuffer offset payload
  have hcap := RingBuffer.capacity_writeUnallocated s.rxBuffer offset payload
  have hmax : max (Assembler.reach s.assembler.contigs) (offset + payload.size) ≤
      s.rxBuffer.window → Assembler.reach assembler.contigs + contigLen ≤ s.rxBuffer.window :=
    fun hm => Nat.le_trans hreach hm
  have hroom := ((advertisedFitsBuffer_iff s).mp hadv).2
  dsimp only
  repeat' split
  all_goals
    refine ⟨?_, fun hasm => ?_⟩
    -- The assembler: what it holds, and what it queued, fit the free space.
    case' refine_2 =>
      rw [assemblerFitsWindow_iff] at hasm ⊢
      have := hmax (Nat.max_le.mpr ⟨hasm, hbytes⟩)
      simp only [ackReply_fst, RingBuffer.window, RingBuffer.len_enqueueUnallocated,
        RingBuffer.capacity_enqueueUnallocated, hrx, hcap] at this hbytes ⊢
      clear hfit h hadv hreach hmax hroom
      omega
    -- An ACK sets the room afresh.
    first
      | with_reducible exact ackReply_advertisedFits ..
      | skip
  all_goals
    rename_i hc
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc
    simp only [Assembler.isEmpty, List.isEmpty_iff] at hc
    obtain ⟨rfl, rfl⟩ := Assembler.addThenRemoveFront_empty hc.2
      (Nat.pos_of_ne_zero hsize) hok hc.1
    -- The data was queued, all of it.
    first
      | (exfalso; exact hsize (by simpa using ‹¬(payload.size != 0) = true›))
      | skip
  all_goals
    obtain ⟨a, hla, hle⟩ := hfit.resolve_left (by simp)
    have he : a.dist s.advertisedEdge ≤ 2 ^ 30 := by
      simp only [receiveSequence, hla, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.2.1
    clear hfit
    rw [advertisedFitsBuffer_iff]
    refine ⟨fun hst => absurd hst hss,
      Nat.le_trans (Nat.le_of_eq (room_advance (m := payload.size) h rfl rfl ?_ ?_)) ?_⟩
    · have hw : (s.rxBuffer.writeUnallocated 0 payload).1.window = s.rxBuffer.window := by
        simp only [RingBuffer.window, hrx, hcap]
      have hδ : min payload.size (s.rxBuffer.writeUnallocated 0 payload).1.window =
          payload.size := by
        rw [hw]
        omega
      simp only [rcvNxt, RingBuffer.len_enqueueUnallocated, hδ, hrx, add_add]
    · split at hle <;> omega
    · simp only [RingBuffer.window, RingBuffer.len_enqueueUnallocated,
        RingBuffer.capacity_enqueueUnallocated, hrx, hcap] at hroom hbytes ⊢
      omega

/-! ## Transitions -/

/-- Taking the peer's FIN, RCV.NXT one on, keeps the invariant. -/
theorem advertisedFits_fin {s t : Socket} (h : s.receiveSequence) (hadv : s.advertisedFitsBuffer)
    (hs : t.state ≠ .synSent) (hr : t.rxBuffer = s.rxBuffer)
    (hn : t.remoteSeqNo = s.remoteSeqNo.add 1) (ha : t.remoteLastAck = s.remoteLastAck)
    (he : t.advertisedEdge = s.advertisedEdge) : t.advertisedFitsBuffer := by
  rw [advertisedFitsBuffer_iff] at hadv ⊢
  refine ⟨fun hst => absurd hst hs, ?_⟩
  have := room_advance (m := 1) h ha he (by simp only [rcvNxt, hn, hr, add_add, Nat.add_comm])
    (by decide)
  rw [hr]
  omega

/-- With nothing advertised, nothing is left of a window. -/
theorem advertisedFits_of_none {t : Socket} (hs : t.state ≠ .synSent)
    (ha : t.remoteLastAck = none) : t.advertisedFitsBuffer := by
  rw [advertisedFitsBuffer_iff, room_none ha]
  exact ⟨fun hst => absurd hst hs, Nat.zero_le _⟩

/-- The peer's SYN in SYN-SENT: our SYN's window runs on from RCV.NXT, with
nothing yet received. -/
theorem advertisedFits_synAck {s t : Socket} {x : SeqNum} (h : s.receiveSequence)
    (hadv : s.advertisedFitsBuffer) (hst : s.state = .synSent) (hs : t.state ≠ .synSent)
    (hr : t.rxBuffer = s.rxBuffer) (ha : t.remoteLastAck = some x)
    (he : t.advertisedEdge = t.remoteSeqNo.add s.remoteLastWin.toNat) :
    t.advertisedFitsBuffer := by
  have hlen : s.rxBuffer.len = 0 := by
    simp only [receiveSequence, hst, bne_self_eq_false, Bool.false_or, Bool.and_eq_true,
      beq_iff_eq] at h
    exact h.1
  rw [advertisedFitsBuffer_iff] at hadv ⊢
  refine ⟨fun h' => absurd h' hs, ?_⟩
  have := room_le_of_ack (k := s.remoteLastWin.toNat) ha
    (by rw [he, rcvNxt, hr, hlen, add_zero])
  rw [hr]
  exact Nat.le_trans this (hadv.1 hst)

/-- What a phase keeps of the receive side: the invariant, and the receive
buffer and the assembler, untouched. -/
def RxKeeps (s t : Socket) : Prop :=
  t.advertisedFitsBuffer ∧ t.rxBuffer = s.rxBuffer ∧ t.assembler = s.assembler

/-- What `transition` keeps, whether it goes on or ends processing. -/
def TransFits (s : Socket) : Except Outcome Socket → Prop
  | .ok t => RxKeeps s t
  | .error o => RxKeeps s o.1

section
variable {s : Socket} {repr : TcpRepr}

theorem takeMss_remoteLastWin : (s.takeMss repr).remoteLastWin = s.remoteLastWin := by
  unfold takeMss
  split <;> (try split) <;> rfl

theorem takeMss_receiveSide : (s.takeMss repr).remoteSeqNo = s.remoteSeqNo ∧
    (s.takeMss repr).remoteLastAck = s.remoteLastAck ∧
    (s.takeMss repr).advertisedEdge = s.advertisedEdge := by
  unfold takeMss
  split <;> (try split) <;> exact ⟨rfl, rfl, rfl⟩

end

theorem transition_fits {s : Socket} {cx : Context} {src dst : IPAddr} {repr : TcpRepr}
    {control : Control} {ackOfFin : Bool} (h : s.receiveSequence)
    (hadv : s.advertisedFitsBuffer) :
    TransFits s (s.transition cx src dst repr control ackOfFin) := by
  unfold transition
  split
  all_goals simp only [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  all_goals (repeat' split)
  all_goals simp only [TransFits, RxKeeps]
  all_goals refine ⟨?_, ?_, ?_⟩
  all_goals first
    | exact True.intro
    | with_reducible rfl
    | with_reducible exact hadv
    | with_reducible exact leaveSynReceived_advertisedFits hadv
    | (simp only [leaveSynReceived_rxBuffer, leaveSynReceived_assembler]; done)
    | exact advertisedFits_congr hadv (Or.inl (by simp)) (by with_reducible rfl)
        (by with_reducible rfl) (by with_reducible rfl) (by with_reducible rfl)
    | exact advertisedFits_fin h hadv (by simp) (by with_reducible rfl) (by with_reducible rfl)
        (by with_reducible rfl) (by with_reducible rfl)
    | (simp only [takeSynOptions, takeMss_rxBuffer, takeMss_assembler]; done)
    | exact advertisedFits_of_none (by simp) (by with_reducible rfl)
    | exact advertisedFits_synAck h hadv ‹_› (by simp) (by simp [takeSynOptions])
        (by with_reducible rfl) (by simp [takeSynOptions, takeMss_remoteLastWin])

/-! ## `process` -/

theorem RxKeeps.fits {s t : Socket} (h : RxKeeps s t) :
    t.advertisedFitsBuffer ∧ (s.assemblerFitsWindow → t.assemblerFitsWindow) := by
  obtain ⟨ha, hr, hasm⟩ := h
  refine ⟨ha, fun h' => ?_⟩
  unfold assemblerFitsWindow at h' ⊢
  rw [hr, hasm]
  exact h'

/-- What `checkAck` must keep: the receive side, if it ends processing. -/
def CheckFits (s : Socket) : Except Outcome Unit → Prop
  | .ok _ => True
  | .error o => RxKeeps s o.1

theorem checkAck_fits {s : Socket} {cx : Context} {src dst : IPAddr} {repr : TcpRepr}
    (hadv : s.advertisedFitsBuffer) : CheckFits s (s.checkAck cx src dst repr) := by
  unfold checkAck
  dsimp only
  repeat' split
  all_goals simp only [CheckFits, RxKeeps, throw, throwThe, MonadExceptOf.throw, pure,
    Except.pure]
  all_goals first
    | trivial
    | with_reducible exact ⟨leaveSynReceived_advertisedFits hadv, leaveSynReceived_rxBuffer _,
        leaveSynReceived_assembler _⟩
    | exact ⟨hadv, rfl, rfl⟩
    | exact ⟨challengeAckReply_advertisedFits hadv, challengeAckReply_rx⟩

section
variable (s : Socket) (cx : Context) (repr : TcpRepr)

theorem takeAck_remoteLastWin (n : Nat) :
    (s.takeAck cx repr n).remoteLastWin = s.remoteLastWin := by
  generalize h : s.takeAck cx repr n = r'
  apply Id.of_run_eq_wp h
  vcgen [takeAck] <;> simp_all +zetaDelta

theorem updateTimers_remoteLastWin (n : Nat) (all : Bool) :
    (s.updateTimers cx repr n all).remoteLastWin = s.remoteLastWin := by
  generalize h : s.updateTimers cx repr n all = r'
  apply Id.of_run_eq_wp h
  vcgen [updateTimers] <;> simp_all +zetaDelta

theorem takeAck_updateTimers_advertisedFits {n : Nat} {all : Bool}
    (h : s.advertisedFitsBuffer) :
    ((s.takeAck cx repr n).updateTimers cx repr n all).advertisedFitsBuffer := by
  have h₁ := s.takeAck_receiveFrame cx repr n
  have h₂ := (s.takeAck cx repr n).updateTimers_receiveFrame cx repr n all
  exact advertisedFits_congr h
    (Or.inr ⟨by simp, by rw [updateTimers_remoteLastWin, takeAck_remoteLastWin]⟩)
    (by simp) (by rw [h₂.2.2, h₁.2.2]) (by rw [h₂.1, h₁.1]) (by rw [h₂.2.1, h₁.2.1])

theorem takeAck_updateTimers_keeps {t : Socket} {n : Nat} {all : Bool} (h : RxKeeps s t) :
    RxKeeps s ((t.takeAck cx repr n).updateTimers cx repr n all) :=
  ⟨takeAck_updateTimers_advertisedFits _ _ _ h.1,
    by rw [updateTimers_rxBuffer, takeAck_rxBuffer]; exact h.2.1,
    by rw [updateTimers_assembler, takeAck_assembler]; exact h.2.2⟩

end

theorem challengeAckReply_keeps {s t : Socket} {cx : Context} {src dst : IPAddr}
    {repr : TcpRepr} (h : RxKeeps s t) : RxKeeps s (t.challengeAckReply cx src dst repr).1 :=
  ⟨challengeAckReply_advertisedFits h.1, challengeAckReply_rx.1.trans h.2.1,
    challengeAckReply_rx.2.trans h.2.2⟩

theorem ackReply_keeps {s t : Socket} {cx : Context} {src dst : IPAddr}
    {repr : TcpRepr} (h : RxKeeps s t) : RxKeeps s (t.ackReply cx src dst repr).1 :=
  ⟨ackReply_advertisedFits .., h.2.1, h.2.2⟩

theorem process_fits {s : Socket} {cx : Context} {src dst : IPAddr} {repr : TcpRepr}
    (hr : repr.received) (hw : s.remoteWinShift ≤ 14) (hf : s.finMatchesState)
    (h : s.receiveSequence) (hadv : s.advertisedFitsBuffer) :
    (s.process cx src dst repr).1.advertisedFitsBuffer ∧
      (s.assemblerFitsWindow → (s.process cx src dst repr).1.assemblerFitsWindow) := by
  simp only [TcpRepr.received, Bool.and_eq_true, decide_eq_true_eq] at hr
  have hc := checkAck_fits (cx := cx) (src := src) (dst := dst) (repr := repr) hadv
  have ht := trimToWindow_keeps (cx := cx) (src := src) (dst := dst) hw hr.2 h
  have ht' := trimToWindow_fits (cx := cx) (src := src) (dst := dst) hr.2 h hadv
  unfold process processPhases
  revert hc ht ht'
  cases s.checkAck cx src dst repr with
  | error o => intro hc _ _; exact RxKeeps.fits hc
  | ok _ =>
    intro _
    cases s.trimToWindow cx src dst repr with
    | error o => intro _ ht'; exact RxKeeps.fits ht'
    | ok r =>
      obtain ⟨s', p, off⟩ := r
      intro ⟨hs', hfit⟩ ⟨_, hbytes⟩
      replace hbytes : p.size = 0 ∨ off + p.size ≤ s.rxBuffer.window :=
        hbytes.imp_right fun hb => Nat.le_trans hb.2 ((advertisedFitsBuffer_iff s).mp hadv).2
      have hkeep : s'.receiveSequence ∧ s'.finMatchesState ∧ s'.remoteWinShift ≤ 14 ∧
          RecvFits s' off p.size ∧ s'.advertisedFitsBuffer ∧ s'.rxBuffer = s.rxBuffer ∧
          s'.assembler = s.assembler := by
        rcases hs' with rfl | rfl
        · exact ⟨h, hf, hw, hfit, hadv, rfl, rfl⟩
        · exact ⟨h, hf, hw, hfit, advertisedFits_congr hadv (Or.inr ⟨rfl, rfl⟩) rfl rfl rfl rfl,
            rfl, rfl⟩
      clear hs' hfit
      obtain ⟨h', hf', hw', hfit, hadv', hrx, hasm⟩ := hkeep
      rw [← hrx] at hbytes
      have key : ∀ c T, s'.transition cx src dst repr c (s'.ackedBy repr).ofFin = T →
          TransitionKeeps off p.size T ∧ OkShift T ∧ TransFits s' T := by
        intro c T hT
        subst hT
        exact ⟨transition_receiveSequence h' hf' hfit, transition_remoteWinShift hw',
          transition_fits h' hadv'⟩
      have hs : ∀ t, RxKeeps s' t → t.advertisedFitsBuffer ∧
          (s.assemblerFitsWindow → t.assemblerFitsWindow) := by
        intro t ht
        refine ⟨ht.1, fun h'' => ?_⟩
        unfold assemblerFitsWindow at h'' ⊢
        rw [ht.2.1, ht.2.2, hrx, hasm]
        exact h''
      simp only [bind, Except.bind, pure, Except.pure]
      split
      all_goals
        rename_i heq
        split at heq
        all_goals
          rename_i htr
          obtain ⟨hk, hk', hk''⟩ := key _ _ htr
          -- The challenge ACK in LAST-ACK, the ACK of a FIN after a gap, or on to
          -- `receive`.
          try split at heq
          all_goals try split at heq
          all_goals cases heq
      all_goals simp only [TransitionKeeps, OkShift, TransFits] at hk hk' hk''
      all_goals first
        | exact hs _ hk''
        | with_reducible exact hs _ (challengeAckReply_keeps (takeAck_updateTimers_keeps _ _ _ hk''))
        | with_reducible exact hs _ (ackReply_keeps (takeAck_updateTimers_keeps _ _ _ hk''))
        | skip
      all_goals
        obtain ⟨hka, hkb, hkc⟩ := hk''
        refine (fun hres => ⟨hres.1, fun has => hres.2 ?_⟩) (receive_fits
          (by simpa using hk.1) (by simpa using hk.2)
          (takeAck_updateTimers_advertisedFits _ _ _ hka) ?_)
        · simpa only [takeAck_rxBuffer, updateTimers_rxBuffer, hkb] using hbytes
        · unfold assemblerFitsWindow at has ⊢
          simp only [takeAck_assembler, updateTimers_assembler, takeAck_rxBuffer,
            updateTimers_rxBuffer, hkb, hkc, hrx, hasm]
          exact has

/-! ## Sending -/

theorem runTimers_remoteLastWin (s : Socket) (now : Instant) :
    (s.runTimers now).remoteLastWin = s.remoteLastWin := by
  unfold runTimers
  simp only [Id.run, pure]
  repeat' split
  all_goals rfl

theorem reset_fits (s : Socket) : s.reset.advertisedFitsBuffer ∧ s.reset.assemblerFitsWindow := by
  refine ⟨advertisedFits_of_none (by simp [Socket.reset]) rfl, ?_⟩
  simp [assemblerFitsWindow, Socket.reset, Assembler.clear]

/-- `prepare` resets the socket, or leaves its receive side alone, but for
closing it. -/
theorem prepare_rxFrame (s : Socket) (cx : Context) :
    (∃ t : Socket, (s.prepare cx).1 = t.reset) ∨
      ((s.prepare cx).1.state = .closed ∨ (s.prepare cx).1.state = s.state) ∧
      (s.prepare cx).1.remoteLastWin = s.remoteLastWin ∧
      (s.prepare cx).1.remoteLastAck = s.remoteLastAck ∧
      (s.prepare cx).1.advertisedEdge = s.advertisedEdge ∧
      (s.prepare cx).1.remoteSeqNo = s.remoteSeqNo ∧
      (s.prepare cx).1.rxBuffer = s.rxBuffer ∧
      (s.prepare cx).1.assembler = s.assembler := by
  have hst := s.runTimers_state cx.now
  have hw := s.runTimers_remoteLastWin cx.now
  generalize hr : s.prepare cx = r
  apply Id.of_run_eq_wp hr
  vcgen [prepare]
  all_goals first
    | exact Or.inl ⟨_, rfl⟩
    | (simp +zetaDelta only [runTimers_remoteLastAck, runTimers_advertisedEdge,
        runTimers_remoteSeqNo, runTimers_rxBuffer, runTimers_assembler, hw, and_true]
       rcases hst with h | h <;> simp only [h, true_or, or_true])

theorem prepare_fits {s : Socket} {cx : Context} (hadv : s.advertisedFitsBuffer) :
    (s.prepare cx).1.advertisedFitsBuffer ∧
      (s.assemblerFitsWindow → (s.prepare cx).1.assemblerFitsWindow) := by
  rcases s.prepare_rxFrame cx with ⟨t, h⟩ | ⟨hs, hw, ha, he, hn, hr, hasm⟩
  · rw [h]
    exact ⟨(reset_fits t).1, fun _ => (reset_fits t).2⟩
  · refine ⟨advertisedFits_congr hadv ?_ hr hn ha he, fun h' => ?_⟩
    · rcases hs with hs | hs
      · exact Or.inl (by simp [hs])
      · exact Or.inr ⟨hs, hw⟩
    · unfold assemblerFitsWindow at h' ⊢
      rw [hr, hasm]
      exact h'

/-- The window a segment `prepare` builds advertises fits the receive
buffer, scaled unless it is a SYN's. -/
def WindowFits (p : Socket) (repr : TcpRepr) : Prop :=
  repr.windowLen.toNat ≤ p.rxBuffer.window ∧
    (repr.control ≠ .syn → repr.windowLen.toNat <<< p.remoteWinShift.toNat ≤ p.rxBuffer.window)

theorem prepare_window (s : Socket) (cx : Context) :
    ∀ sent, (s.prepare cx).2 = some sent → WindowFits (s.prepare cx).1 sent.packet.segment := by
  generalize hr : s.prepare cx = r
  apply Id.of_run_eq_wp hr
  vcgen [prepare]
  all_goals (rename_i hsent; cases hsent)
  all_goals unfold WindowFits
  all_goals first
    | with_reducible exact ⟨scaledWindow_le _, fun _ => scaledWindow_shift_le _⟩
    | with_reducible exact ⟨sat16_le _, fun h => absurd rfl h⟩

/-- An ACK of RCV.NXT never moves the edge left: it leaves as much room as
there was, or the window it advertises if that is more (RFC 7323 §2.4). -/
theorem edgeAfter_rcvNxt {s : Socket} (h : s.receiveSequence) (hadv : s.advertisedFitsBuffer)
    (win : Nat) : s.edgeAfter s.rcvNxt win = s.rcvNxt.add (max s.room win) := by
  rw [advertisedFitsBuffer_iff] at hadv
  cases hla : s.remoteLastAck with
  | none => simp [edgeAfter, hla, room_none hla]
  | some a =>
    have hroom := room_measured h hla
    simp only [receiveSequence, hla, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨-, he, hr⟩ := h
    have hr' : a.dist s.rcvNxt ≤ a.dist s.advertisedEdge + 1 := by split at hr <;> omega
    have hd : s.rcvNxt.dist s.advertisedEdge =
        if a.dist s.rcvNxt ≤ a.dist s.advertisedEdge then s.room else 2 ^ 32 - 1 := by
      have := dist_at a (dist_lt a s.rcvNxt) (dist_lt a s.advertisedEdge)
      rw [add_dist, add_dist] at this
      rw [this]
      split <;> omega
    have hedge := eq_add_dist s.rcvNxt s.advertisedEdge
    unfold edgeAfter
    simp only [hla, Option.isSome_some, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    split <;> rename_i hc
    · have hle : a.dist s.rcvNxt ≤ a.dist s.advertisedEdge := by split at hd <;> omega
      rw [ite_eq_left hle] at hd
      rw [hd] at hc hedge
      rw [hedge, Nat.max_eq_left (by omega)]
    · rw [Nat.max_eq_right (by split at hd <;> omega)]

/-- After an ACK of RCV.NXT with a window of `k` that fits, the invariant
holds, given the SYN window fits too. -/
theorem advertisedFits_of_ack {s t : Socket} {a : SeqNum} {k : Nat}
    (hw : t.remoteLastWin.toNat ≤ t.rxBuffer.window) (ha : t.remoteLastAck = some a)
    (he : t.advertisedEdge = s.edgeAfter t.rcvNxt k) (hr : s.rxBuffer = t.rxBuffer)
    (hk : k ≤ t.rxBuffer.window) : t.advertisedFitsBuffer := by
  obtain ⟨j, hj, -, hjk⟩ := s.edgeAfter_eq t.rcvNxt k
  rw [hr] at hjk
  rw [advertisedFitsBuffer_iff]
  exact ⟨fun _ => hw, Nat.le_trans (room_le_of_ack ha (he.trans hj)) (by omega)⟩

theorem advertisedFits_of_none' {t : Socket} (hw : t.remoteLastWin.toNat ≤ t.rxBuffer.window)
    (ha : t.remoteLastAck = none) : t.advertisedFitsBuffer := by
  rw [advertisedFitsBuffer_iff, room_none ha]
  exact ⟨fun _ => hw, Nat.zero_le _⟩

theorem afterSend_fits {s : Socket} {cx : Context} {sent : Sent}
    (hack : sent.packet.segment.ackNumber = none ∨
      sent.packet.segment.ackNumber = some s.rcvNxt)
    (hwin : WindowFits s sent.packet.segment) :
    (s.afterSend cx sent).advertisedFitsBuffer ∧
      (s.assemblerFitsWindow → (s.afterSend cx sent).assemblerFitsWindow) := by
  refine ⟨?_, fun h => ?_⟩
  · unfold afterSend
    simp only [Id.run, pure]
    rcases hack with hk | hk
    all_goals simp only [hk]
    all_goals (repeat' split)
    all_goals first
      | exact advertisedFits_of_none' hwin.1 (by with_reducible rfl)
      | exact advertisedFits_of_ack hwin.1 (by with_reducible rfl) rfl rfl hwin.1
      | exact advertisedFits_of_ack hwin.1 (by with_reducible rfl) rfl rfl
          (hwin.2 (by simpa using ‹¬(sent.packet.segment.control == Control.syn) = true›))
  · unfold assemblerFitsWindow at h ⊢
    rw [afterSend_assembler, afterSend_rxBuffer]
    exact h

theorem dispatch_fits {s : Socket} {cx : Context} (hadv : s.advertisedFitsBuffer) :
    (s.dispatch cx).1.advertisedFitsBuffer ∧
      (s.assemblerFitsWindow → (s.dispatch cx).1.assemblerFitsWindow) := by
  have hp := prepare_fits (cx := cx) hadv
  have hsent := s.prepare_sent cx
  have hwin := s.prepare_window cx
  unfold dispatch
  revert hp hsent hwin
  cases s.prepare cx with
  | mk s' o =>
    intro hp hsent hwin
    cases o with
    | none => exact hp
    | some sent =>
      have ha := afterSend_fits (cx := cx) (hsent sent rfl).2 (hwin sent rfl)
      exact ⟨ha.1, fun h => ha.2 (hp.2 h)⟩

/-! ## Calls -/

/-- Taking `k` bytes off the receive buffer moves RCV.NXT nowhere and frees
`k` bytes. -/
theorem fits_of_dequeue {s t : Socket} {k : Nat} (hadv : s.advertisedFitsBuffer)
    (hs : t.state = s.state) (hw : t.remoteLastWin = s.remoteLastWin)
    (ha : t.remoteLastAck = s.remoteLastAck) (he : t.advertisedEdge = s.advertisedEdge)
    (hn : t.remoteSeqNo = s.remoteSeqNo.add k) (hl : t.rxBuffer.len + k = s.rxBuffer.len)
    (hc : t.rxBuffer.capacity = s.rxBuffer.capacity) (hasm : t.assembler = s.assembler) :
    t.advertisedFitsBuffer ∧ (s.assemblerFitsWindow → t.assemblerFitsWindow) := by
  have hq : t.remoteSeqNo.add t.rxBuffer.len = s.remoteSeqNo.add s.rxBuffer.len := by
    rw [hn, add_add]
    congr 1
    omega
  have hroom : t.room = s.room := by
    unfold room receiveWindow
    rw [hq, ha, he]
  have hwin : s.rxBuffer.window ≤ t.rxBuffer.window := by
    simp only [RingBuffer.window, hc]
    omega
  rw [advertisedFitsBuffer_iff] at hadv ⊢
  refine ⟨⟨fun hst => ?_, by omega⟩, fun h => ?_⟩
  · rw [hw]
    exact Nat.le_trans (hadv.1 (hs ▸ hst)) hwin
  · unfold assemblerFitsWindow at h ⊢
    rw [hasm]
    simp only [decide_eq_true_eq] at h ⊢
    omega

theorem new_advertisedFitsBuffer (rx tx : Nat) : (new rx tx).advertisedFitsBuffer :=
  advertisedFits_of_none (by simp [new]) (by simp [new])

theorem new_assemblerFitsWindow (rx tx : Nat) : (new rx tx).assemblerFitsWindow := by
  simp [new, assemblerFitsWindow, Assembler.new]

/-- Every step keeps the window advertised within the receive buffer's
free space, and the assembler's data within it too, given that the window
scales are in range, the peer's FIN is received in exactly the states after
it, and RCV.NXT lies between the last ACK and the edge. -/
theorem Step.fits {s s' : Socket} (h : Step s s') (hw : s.windowScalesInRange)
    (hf : s.finMatchesState) (hr : s.receiveSequence) (ha : s.advertisedFitsBuffer) :
    s'.advertisedFitsBuffer ∧ (s.assemblerFitsWindow → s'.assemblerFitsWindow) := by
  simp only [windowScalesInRange, Bool.and_eq_true, decide_eq_true_eq] at hw
  replace hw := hw.1
  have hreset : ∀ t : Socket, t.reset.assemblerFitsWindow := fun t => (reset_fits t).2
  cases h with
  | process _ hr' => exact process_fits hr' hw hf hr ha
  | prepare => exact prepare_fits ha
  | dispatch => exact dispatch_fits ha
  | listen h =>
    obtain ⟨_, rfl⟩ := listen_ok h
    refine ⟨advertisedFits_of_none (by simp) (by simp [Socket.reset]), fun _ => ?_⟩
    simpa [assemblerFitsWindow] using hreset s
  | connect h =>
    obtain ⟨_, rfl⟩ := connect_ok h
    refine ⟨advertisedFits_of_none' (by simp [Socket.reset]) (by simp [Socket.reset]),
      fun _ => ?_⟩
    simpa [assemblerFitsWindow] using hreset s
  | sendSlice h =>
    obtain ⟨_, _, rfl⟩ := sendSlice_ok h
    exact ⟨advertisedFits_congr ha (Or.inr ⟨rfl, rfl⟩) rfl rfl rfl rfl, id⟩
  | recv h =>
    obtain ⟨_, rfl⟩ := recv_ok h
    exact fits_of_dequeue ha rfl rfl rfl rfl rfl (RingBuffer.len_dequeueMany ..)
      (RingBuffer.capacity_dequeueMany ..) rfl
  | recvSlice h =>
    rw [recvSlice_ok h]
    exact fits_of_dequeue ha rfl rfl rfl rfl rfl (RingBuffer.len_dequeueSlice ..)
      (RingBuffer.capacity_dequeueSlice ..) rfl
  | reset => exact ⟨(reset_fits s).1, fun _ => hreset s⟩
  | close =>
    simp only [Socket.close]
    split
    all_goals first
      | exact ⟨ha, id⟩
      | exact ⟨advertisedFits_congr ha (Or.inl (by simp)) rfl rfl rfl rfl, id⟩
  | abort => exact ⟨advertisedFits_congr ha (Or.inl (by simp [Socket.abort])) rfl rfl rfl rfl, id⟩
  | setKeepAlive => simp only [Socket.setKeepAlive]; split <;> exact ⟨ha, id⟩
  | setHopLimit => simp only [Socket.setHopLimit]; split <;> exact ⟨ha, id⟩
  | setCongestionControl => rename_i c; cases c <;> exact ⟨ha, id⟩
  | bind => exact ⟨ha, id⟩
  | _ => exact ⟨ha, id⟩

/-- Every step keeps the window advertised within the receive buffer's
free space, given that the window scales are in range, the peer's FIN is
received in exactly the states after it, and RCV.NXT lies between the last
ACK and the edge. -/
theorem Step.advertisedFitsBuffer {s s' : Socket} (h : Step s s') (hw : s.windowScalesInRange)
    (hf : s.finMatchesState) (hr : s.receiveSequence) (ha : s.advertisedFitsBuffer) :
    s'.advertisedFitsBuffer :=
  (h.fits hw hf hr ha).1

/-- Every step keeps the assembler's data within the receive buffer's free
space, while the window advertised fits it, the window scales are in range,
the peer's FIN is received in exactly the states after it, and RCV.NXT lies
between the last ACK and the edge. -/
theorem Step.assemblerFitsWindow {s s' : Socket} (h : Step s s') (hw : s.windowScalesInRange)
    (hf : s.finMatchesState) (hr : s.receiveSequence) (ha : s.advertisedFitsBuffer)
    (hasm : s.assemblerFitsWindow) : s'.assemblerFitsWindow :=
  (h.fits hw hf hr ha).2 hasm

end Smollet.TCP.Socket
