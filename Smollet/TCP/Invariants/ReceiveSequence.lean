import Smollet.TCP.Invariants.Buffers
import Smollet.Storage.AssemblerWellFormed

/-!
# Receive sequence numbers stay consistent

Every step keeps RCV.NXT between the last ACK sent and the furthest right
edge advertised, but for the peer's FIN (`receiveSequence`), given that the
window scales are in range and the peer's FIN is received in exactly the
states after it.

An ACK, sent at once (`ackReply`) or by `dispatch`, sets both ends afresh:
the last ACK is RCV.NXT, and the edge is the window on from it. Between
ACKs RCV.NXT moves only by data received in order and by the peer's FIN.
`trimToWindow` keeps the data inside the window, and data queued from the
assembler draws an ACK at once, so RCV.NXT passes the edge only by the FIN.
-/

set_option experimental.vcgen true

namespace Smollet.TCP.Socket

open Smollet.Storage Smollet.Wire Std.WP SeqNum
open Std.Net (IPAddr)

/-! ## The window's arithmetic -/

/-- A window of at most 65,535 units, scaled by at most 14, is under 2³⁰
bytes. -/
theorem scaled_lt (w : UInt16) {k : Nat} (hk : k ≤ 14) : w.toNat <<< k < 2 ^ 30 := by
  have hw := w.toNat_lt
  have : 2 ^ k ≤ 2 ^ 14 := Nat.pow_le_pow_right (by omega) hk
  rw [Nat.shiftLeft_eq]
  calc w.toNat * 2 ^ k ≤ w.toNat * 2 ^ 14 := Nat.mul_le_mul_left _ this
    _ < 2 ^ 30 := by omega

/-- Data `trimToWindow` keeps from a segment at `x` with `n` bytes, measured
from `a`, in a window from `r` to `e` (`r` past `e` by one after the peer's
FIN): kept at the window's start, it ends by the edge. -/
theorem trim_fits (a : SeqNum) {r e x n : Nat} (he : e ≤ 2 ^ 30) (hr : r ≤ e + 1)
    (hx : x < 2 ^ 32) (hn : n ≤ 0xFFFF)
    (h : segmentInWindow (a.add x) ((a.add x).add n) (a.add r) (a.add e))
    (h0 : dist (a.add r) ((a.add r).max (a.add x)) = 0) :
    r + (dist (a.add x) ((a.add e).min ((a.add x).add n)) -
      dist (a.add x) ((a.add r).max (a.add x))) ≤ max e r := by
  simp only [segmentInWindow, SeqNum.max, SeqNum.min, SeqNum.sle, slt_eq, sgt_eq, beq_eq,
    add_add, sub_one] at *
  simp only [dist_add_add] at *
  have hx' : x % 2 ^ 32 = x := Nat.mod_eq_of_lt hx
  have he' : e % 2 ^ 32 = e := Nat.mod_eq_of_lt (by omega)
  have hr' : r % 2 ^ 32 = r := Nat.mod_eq_of_lt (by omega)
  simp only [hx', he', hr'] at *
  repeat' split at h
  all_goals simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.false_eq_true]
    at h
  all_goals (repeat' split at h0) <;> (repeat' split) <;>
    simp only [dist_self, dist_add_add, decide_eq_true_eq] at * <;>
    omega

/-- `trim_fits` for any sequence numbers, measured from `a`. -/
theorem trim_fits' (a ws we ss : SeqNum) {n : Nat} (he : dist a we ≤ 2 ^ 30)
    (hr : dist a ws ≤ dist a we + 1) (hn : n ≤ 0xFFFF)
    (h : segmentInWindow ss (ss.add n) ws we) (h0 : dist ws (ws.max ss) = 0) :
    dist a ws + (dist ss (we.min (ss.add n)) - dist ss (ws.max ss)) ≤
      max (dist a we) (dist a ws) := by
  have := trim_fits a (r := dist a ws) (e := dist a we) (x := dist a ss) he hr (dist_lt _ _) hn
  simp only [add_dist] at this
  exact this h h0

/-- An empty window takes no data. -/
theorem trim_empty (a ss : SeqNum) {n : Nat} (hn : n ≤ 0xFFFF)
    (h : segmentInWindow ss (ss.add n) a a) : n = 0 := by
  simp only [segmentInWindow] at h
  split at h
  · rename_i heq
    simp only [beq_eq, dist_self_add, decide_eq_true_eq] at heq
    omega
  · simp at h

/-- An edge that is not behind the window's start is its end. -/
theorem max_edge (a : SeqNum) {ws we : SeqNum} (he : dist a we ≤ 2 ^ 30)
    (hr : dist a ws ≤ dist a we) : ws.max we = we := by
  have hd : dist we ws = (dist a ws + 2 ^ 32 - dist a we) % 2 ^ 32 := by
    have := dist_add_add a (dist a we) (dist a ws)
    rwa [add_dist, add_dist, Nat.mod_eq_of_lt (dist_lt _ _), Nat.mod_eq_of_lt (dist_lt _ _)]
      at this
  simp only [SeqNum.max, sgt_eq, decide_eq_true_eq]
  split
  · omega
  · rfl

/-- A segment whose text ends where the window starts has none to keep, in a
window from `ws` to `we`, no further on, measured from `a`. -/
theorem trim_old (a ws we ss : SeqNum) {n : Nat} (he : dist a we ≤ 2 ^ 30)
    (hr : dist a ws ≤ dist a we) (hn : n ≤ 0xFFFF) (h : ss.add n = ws) :
    dist ss (we.min (ss.add n)) - dist ss (ws.max ss) = 0 := by
  have hmin : we.min ws = ws := by
    have hd : dist ws we = (dist a we + 2 ^ 32 - dist a ws) % 2 ^ 32 := by
      have := dist_add_add a (dist a ws) (dist a we)
      rwa [add_dist, add_dist, Nat.mod_eq_of_lt (dist_lt _ _), Nat.mod_eq_of_lt (dist_lt _ _)]
        at this
    simp only [SeqNum.min, slt_eq, decide_eq_true_eq]
    split
    · omega
    · rfl
  have hd : dist ss ws = n := by rw [← h, dist_add ss (by omega)]
  rw [h, hmin]
  simp only [SeqNum.max, sgt_eq, decide_eq_true_eq]
  split
  · omega
  · rw [dist_self]; omega

/-! ## Data that fits the window -/

/-- `n` bytes `off` bytes into the receive window may be received: there
are none, or the socket has had a SYN and they are out of order or end by
the edge (one past it after the peer's FIN). -/
def RecvFits (s : Socket) (off n : Nat) : Prop :=
  n = 0 ∨ s.state ≠ .synSent ∧ s.state ≠ .listen ∧ (off ≠ 0 ∨ ∃ a, s.remoteLastAck = some a ∧
    a.dist s.rcvNxt + n ≤ a.dist s.advertisedEdge + (if s.rxFinReceived then 1 else 0))

/-! ## The edge after an ACK -/

/-- Measured from the ACK, the edge is the window's end or an earlier edge
further on, within 2³⁰ bytes and the buffer's free space. -/
theorem edgeAfter_eq (s : Socket) (ack : SeqNum) (win : Nat) :
    ∃ k, s.edgeAfter ack win = ack.add k ∧ win ≤ k ∧
      (k = win ∨ k ≤ 2 ^ 30 ∧ k ≤ s.rxBuffer.window) := by
  unfold edgeAfter
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨_, eq_add_dist .., by omega, Or.inr (by omega)⟩
  · exact ⟨win, rfl, Nat.le_refl _, Or.inl rfl⟩

/-- The edge after an ACK is under 2³⁰ bytes past it, if the window is. -/
theorem dist_edgeAfter (s : Socket) (ack : SeqNum) {win : Nat} (h : win ≤ 2 ^ 30) :
    ack.dist (s.edgeAfter ack win) ≤ 2 ^ 30 := by
  obtain ⟨k, he, -, hk⟩ := s.edgeAfter_eq ack win
  have : k ≤ 2 ^ 30 := by omega
  rw [he, dist_self_add, Nat.mod_eq_of_lt (by omega)]
  exact this

/-! ## Replies -/

section
variable {s : Socket} {cx : Context} {src dst : IPAddr} {repr : TcpRepr}

theorem ackReply_receiveSequence (s : Socket) (cx : Context) (src dst : IPAddr)
    (repr : TcpRepr) (hw : s.remoteWinShift ≤ 14) :
    (s.ackReply cx src dst repr).1.receiveSequence =
      (s.state != .synSent || s.rxBuffer.len == 0) := by
  have := scaled_lt s.scaledWindow (k := s.remoteWinShift.toNat)
    (by simpa [UInt8.le_iff_toNat_le] using hw)
  simp only [ackReply_fst, receiveSequence, rcvNxt, dist_self,
    s.dist_edgeAfter _ (Nat.le_of_lt this), decide_true, Bool.and_true, Nat.zero_le]

theorem ackReply_keepsReceiveSequence (hw : s.remoteWinShift ≤ 14) (h : s.receiveSequence) :
    (s.ackReply cx src dst repr).1.receiveSequence := by
  simp only [receiveSequence, Bool.and_eq_true] at h
  rw [ackReply_receiveSequence _ _ _ _ _ hw]
  exact h.1

theorem challengeAckReply_receiveSequence (hw : s.remoteWinShift ≤ 14) (h : s.receiveSequence) :
    (s.challengeAckReply cx src dst repr).1.receiveSequence := by
  simp only [receiveSequence, Bool.and_eq_true] at h
  rw [challengeAckReply_fst]
  split
  · simpa [receiveSequence] using h
  · rw [ackReply_receiveSequence { s with challengeAckTimer := cx.now + Duration.ofMillis 1000 }
      _ _ _ _ hw]
    exact h.1

end

/-! ## The phases that leave the receive side alone -/

section
variable (s : Socket) (cx : Context) (repr : TcpRepr)

theorem takeAck_receiveFrame (n : Nat) :
    (s.takeAck cx repr n).remoteLastAck = s.remoteLastAck ∧
      (s.takeAck cx repr n).advertisedEdge = s.advertisedEdge ∧
      (s.takeAck cx repr n).remoteSeqNo = s.remoteSeqNo := by
  generalize h : s.takeAck cx repr n = r'
  apply Id.of_run_eq_wp h
  vcgen [takeAck] <;> simp_all +zetaDelta

theorem updateTimers_receiveFrame (n : Nat) (all : Bool) :
    (s.updateTimers cx repr n all).remoteLastAck = s.remoteLastAck ∧
      (s.updateTimers cx repr n all).advertisedEdge = s.advertisedEdge ∧
      (s.updateTimers cx repr n all).remoteSeqNo = s.remoteSeqNo := by
  generalize h : s.updateTimers cx repr n all = r'
  apply Id.of_run_eq_wp h
  vcgen [updateTimers] <;> simp_all +zetaDelta

/-- A socket whose receive side is `s`'s keeps its invariant and the data it
may receive. -/
theorem receiveSequence_congr {s s' : Socket} (hs : s'.state = s.state)
    (ha : s'.remoteLastAck = s.remoteLastAck) (he : s'.advertisedEdge = s.advertisedEdge)
    (hn : s'.remoteSeqNo = s.remoteSeqNo) (hr : s'.rxBuffer = s.rxBuffer)
    (hf : s'.rxFinReceived = s.rxFinReceived) :
    s'.receiveSequence = s.receiveSequence ∧ ∀ off n, RecvFits s' off n ↔ RecvFits s off n := by
  unfold receiveSequence RecvFits rcvNxt
  rw [hs, ha, he, hn, hr, hf]
  exact ⟨rfl, fun _ _ => Iff.rfl⟩

@[simp] theorem takeAck_receiveSequence (n : Nat) :
    (s.takeAck cx repr n).receiveSequence = s.receiveSequence :=
  (receiveSequence_congr takeAck_state (s.takeAck_receiveFrame cx repr n).1
    (s.takeAck_receiveFrame cx repr n).2.1 (s.takeAck_receiveFrame cx repr n).2.2
    (takeAck_rxBuffer ..) takeAck_rxFinReceived).1

@[simp] theorem takeAck_recvFits (n off m : Nat) :
    RecvFits (s.takeAck cx repr n) off m ↔ RecvFits s off m :=
  (receiveSequence_congr takeAck_state (s.takeAck_receiveFrame cx repr n).1
    (s.takeAck_receiveFrame cx repr n).2.1 (s.takeAck_receiveFrame cx repr n).2.2
    (takeAck_rxBuffer ..) takeAck_rxFinReceived).2 off m

@[simp] theorem updateTimers_receiveSequence (n : Nat) (all : Bool) :
    (s.updateTimers cx repr n all).receiveSequence = s.receiveSequence :=
  (receiveSequence_congr updateTimers_state (s.updateTimers_receiveFrame cx repr n all).1
    (s.updateTimers_receiveFrame cx repr n all).2.1
    (s.updateTimers_receiveFrame cx repr n all).2.2 (updateTimers_rxBuffer ..)
    updateTimers_rxFinReceived).1

@[simp] theorem updateTimers_recvFits (n : Nat) (all : Bool) (off m : Nat) :
    RecvFits (s.updateTimers cx repr n all) off m ↔ RecvFits s off m :=
  (receiveSequence_congr updateTimers_state (s.updateTimers_receiveFrame cx repr n all).1
    (s.updateTimers_receiveFrame cx repr n all).2.1
    (s.updateTimers_receiveFrame cx repr n all).2.2 (updateTimers_rxBuffer ..)
    updateTimers_rxFinReceived).2 off m

end

/-! ## Receiving data -/

/-- Data queued in order, as much as fits the window, keeps the invariant. -/
theorem receiveSequence_of_queue {s t : Socket} {n : Nat} (h : s.receiveSequence)
    (hss : s.state ≠ .synSent)
    (hfit : ∃ a, s.remoteLastAck = some a ∧
      a.dist s.rcvNxt + n ≤ a.dist s.advertisedEdge + (if s.rxFinReceived then 1 else 0))
    (hs : t.state = s.state) (ha : t.remoteLastAck = s.remoteLastAck)
    (he : t.advertisedEdge = s.advertisedEdge) (hn : t.remoteSeqNo = s.remoteSeqNo)
    (hf : t.rxFinReceived = s.rxFinReceived) (hge : s.rxBuffer.len ≤ t.rxBuffer.len)
    (hle : t.rxBuffer.len ≤ s.rxBuffer.len + n) : t.receiveSequence := by
  obtain ⟨a, hla, hfit⟩ := hfit
  simp only [receiveSequence, hla, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨-, he', -⟩ := h
  have hq : t.rcvNxt = s.rcvNxt.add (t.rxBuffer.len - s.rxBuffer.len) := by
    simp only [rcvNxt, hn, add_add]
    congr 1
    omega
  have hd := dist_add_right a s.rcvNxt (k := t.rxBuffer.len - s.rxBuffer.len) (by split at hfit <;> omega)
  simp only [receiveSequence, ha, hla, he, hf, hq, hd, Bool.and_eq_true, decide_eq_true_eq,
    he', true_and]
  refine ⟨by simp [hs, hss], by omega⟩

theorem receive_receiveSequence {s : Socket} {cx : Context} {src dst : IPAddr}
    {repr : TcpRepr} {payload : ByteArray} {offset : Nat} (hw : s.remoteWinShift ≤ 14)
    (h : s.receiveSequence) (hfit : RecvFits s offset payload.size) :
    (s.receive cx src dst repr payload offset).1.receiveSequence := by
  unfold receive
  split
  · exact h
  rename_i hsize
  simp only [beq_iff_eq] at hsize
  rcases hfit with hz | ⟨hss, -, hfit⟩
  · exact absurd hz hsize
  split
  · rw [ackReply_receiveSequence _ _ _ _ _ hw]; simp [hss]
  rename_i assembler contigLen hok
  have hrx := RingBuffer.len_writeUnallocated s.rxBuffer offset payload
  dsimp only
  repeat' split
  all_goals first
    | (rw [ackReply_receiveSequence _ _ _ _ _ (by exact hw)]; simp [hss])
    | skip
  all_goals
    rename_i hc
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc
    simp only [Assembler.isEmpty, List.isEmpty_iff] at hc
    obtain ⟨rfl, rfl⟩ := Assembler.addThenRemoveFront_empty hc.2 (by omega) hok hc.1
    refine receiveSequence_of_queue (n := payload.size) h hss (hfit.resolve_left (by simp))
      rfl rfl rfl rfl rfl ?_ ?_
  all_goals simp only [RingBuffer.len_enqueueUnallocated, hrx]
  all_goals omega

/-! ## Trimming to the window -/

/-- What `trimToWindow` must keep: the invariant if it ends processing, and
otherwise the socket's receive side, with data that fits the window. -/
def TrimKeeps (s : Socket) (seq : SeqNum) : Except Outcome (Socket × ByteArray × Nat) → Prop
  | .ok (s', p, off) => (s' = s ∨ s' = { s with localRxLastSeq := some seq }) ∧
      RecvFits s off p.size
  | .error o => o.1.receiveSequence

/-- Before the peer's FIN no FIN is a later one. -/
theorem laterFinLen_eq_zero {s : Socket} (h : ¬s.rxFinReceived = true) (repr : TcpRepr)
    (winStart winEnd : SeqNum) : s.laterFinLen repr winStart winEnd = 0 := by
  simp [laterFinLen, h]

theorem trimToWindow_keeps {s : Socket} {cx : Context} {src dst : IPAddr} {repr : TcpRepr}
    (hw : s.remoteWinShift ≤ 14) (hn : repr.payload.size ≤ 0xFFFF) (h : s.receiveSequence) :
    TrimKeeps s repr.seqNumber (s.trimToWindow cx src dst repr) := by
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
    · exact h
  split
  · rename_i hin
    simp only [TrimKeeps, pure, Except.pure]
    refine ⟨by simp, ?_⟩
    -- After the peer's FIN the text is ignored.
    split
    · exact Or.inl (by simp)
    rename_i hfin
    rw [laterFinLen_eq_zero hfin, SeqNum.add_zero] at hin
    unfold receiveWindow at hin ⊢
    simp only [receiveSequence, rcvNxt, Bool.and_eq_true] at h
    replace h := h.2
    revert hin h
    cases hla : s.remoteLastAck with
    | none =>
      intro hin _
      have := trim_empty _ _ hn (by simpa [finAlone] using hin)
      exact Or.inl (by simp [this])
    | some a =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, and_imp, SeqNum.diff,
        ByteArray.size_extract]
      intro hin he hr
      replace hr := of_decide_eq_true hr
      rw [max_edge a he (by simpa [hfin] using hr)] at hin ⊢
      unfold RecvFits rcvNxt
      rcases Bool.or_eq_true_iff.mp hin with hin | hin
      case inr =>
        -- Only the FIN is new: no text is kept.
        simp only [finAlone, Bool.and_eq_true, beq_iff_eq] at hin
        obtain ⟨-, hend⟩ := hin
        simp only [hfin, Bool.false_eq_true, ite_false, Nat.add_zero] at hr
        have := trim_old a _ _ _ he hr hn hend
        exact Or.inl (by omega)
      by_cases hoff : dist (s.remoteSeqNo.add s.rxBuffer.len)
          ((s.remoteSeqNo.add s.rxBuffer.len).max repr.seqNumber) = 0
      · refine Or.inr ⟨hs, hl, Or.inr ⟨a, hla, ?_⟩⟩
        have hm := trim_fits' a _ _ _ he (by split at hr <;> omega) hn hin hoff
        rw [Nat.max_def] at hm
        simp only [hfin, Bool.false_eq_true, ite_false, Nat.add_zero] at hr ⊢
        split at hm <;> omega
      · exact Or.inr ⟨hs, hl, Or.inl hoff⟩
  · have h₁ : (s.state != .synSent || s.rxBuffer.len == 0) = true := by
      simp only [receiveSequence, Bool.and_eq_true] at h
      exact h.1
    repeat' split
    all_goals simp only [TrimKeeps, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
    all_goals first
      | exact h
      | exact challengeAckReply_receiveSequence (by exact hw) h
      | (rw [ackReply_receiveSequence _ _ _ _ _ (by exact hw)]; exact h₁)


/-! ## Transitions -/

/-- A move to a synchronized state, the receive side untouched, keeps the
invariant and the data that may be received. -/
theorem recv_of_state {s t : Socket} {off n : Nat} (h : s.receiveSequence)
    (hfit : RecvFits s off n) (hs₁ : t.state ≠ .synSent) (hs₂ : t.state ≠ .listen)
    (ha : t.remoteLastAck = s.remoteLastAck) (he : t.advertisedEdge = s.advertisedEdge)
    (hn : t.remoteSeqNo = s.remoteSeqNo) (hr : t.rxBuffer = s.rxBuffer)
    (hf : t.rxFinReceived = s.rxFinReceived) : t.receiveSequence ∧ RecvFits t off n := by
  have hs₁' : (t.state != .synSent) = true := by simpa using hs₁
  unfold receiveSequence rcvNxt at h ⊢
  unfold RecvFits rcvNxt at hfit ⊢
  rw [ha, he, hn, hr, hf, hs₁', Bool.true_or, Bool.true_and]
  simp only [Bool.and_eq_true] at h
  refine ⟨h.2, ?_⟩
  rcases hfit with hz | ⟨-, -, hfit⟩
  · exact Or.inl hz
  · exact Or.inr ⟨hs₁, hs₂, hfit⟩

theorem recvSeq_of_state {s t : Socket} (h : s.receiveSequence) (hs₁ : t.state ≠ .synSent)
    (ha : t.remoteLastAck = s.remoteLastAck) (he : t.advertisedEdge = s.advertisedEdge)
    (hn : t.remoteSeqNo = s.remoteSeqNo) (hr : t.rxBuffer = s.rxBuffer)
    (hf : t.rxFinReceived = s.rxFinReceived) : t.receiveSequence := by
  have hs₁' : (t.state != .synSent) = true := by simpa using hs₁
  unfold receiveSequence rcvNxt at h ⊢
  rw [ha, he, hn, hr, hf, hs₁', Bool.true_or, Bool.true_and]
  simp only [Bool.and_eq_true] at h
  exact h.2

/-- Taking the peer's FIN keeps the invariant and the data that may be
received: RCV.NXT moves one past where it was, and may pass the edge by
that one. -/
theorem recv_of_fin {s t : Socket} {off n : Nat} (h : s.receiveSequence)
    (hfit : RecvFits s off n) (hfin : s.rxFinReceived = false)
    (hs₁ : t.state ≠ .synSent) (hs₂ : t.state ≠ .listen)
    (ha : t.remoteLastAck = s.remoteLastAck) (he : t.advertisedEdge = s.advertisedEdge)
    (hn : t.remoteSeqNo = s.remoteSeqNo.add 1) (hr : t.rxBuffer = s.rxBuffer)
    (hf : t.rxFinReceived = true) : t.receiveSequence ∧ RecvFits t off n := by
  have hq : t.rcvNxt = s.rcvNxt.add 1 := by
    simp only [rcvNxt, hn, hr, add_add, Nat.add_comm]
  have hs₁' : (t.state != .synSent) = true := by simpa using hs₁
  unfold receiveSequence at h ⊢
  unfold RecvFits at hfit ⊢
  rw [hq, ha, he, hf, hs₁', Bool.true_or, Bool.true_and]
  rw [hfin] at h hfit
  simp only [Bool.and_eq_true] at h
  replace h := h.2
  refine ⟨?_, ?_⟩
  · revert h
    cases s.remoteLastAck with
    | none => simp
    | some a =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, and_imp, Bool.false_eq_true, ite_false,
        ite_true, Nat.add_zero]
      intro he' hle
      rw [dist_add_right a _ (by omega)]
      exact ⟨he', by omega⟩
  · rcases hfit with hz | ⟨-, -, hfit⟩
    · exact Or.inl hz
    · refine Or.inr ⟨hs₁, hs₂, ?_⟩
      rcases hfit with hoff | ⟨a, hla, hle⟩
      · exact Or.inl hoff
      · refine Or.inr ⟨a, hla, ?_⟩
        simp only [hla, Bool.and_eq_true, decide_eq_true_eq] at h
        simp only [Bool.false_eq_true, ite_false, ite_true, Nat.add_zero] at hle ⊢
        rw [dist_add_right a _ (by omega)]
        omega

/-- What `transition` must keep: the invariant, and on to `receive`, the
data that may be received. -/
def TransitionKeeps (off n : Nat) : Except Outcome Socket → Prop
  | .ok s' => s'.receiveSequence ∧ RecvFits s' off n
  | .error o => o.1.receiveSequence

theorem transition_receiveSequence {s : Socket} {cx : Context} {src dst : IPAddr}
    {repr : TcpRepr} {control : Control} {ackOfFin : Bool} {off n : Nat}
    (h : s.receiveSequence) (hf : s.finMatchesState) (hfit : RecvFits s off n) :
    TransitionKeeps off n (s.transition cx src dst repr control ackOfFin) := by
  unfold transition
  split
  all_goals simp only [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  all_goals (repeat' split)
  all_goals (try simp only [TransitionKeeps])
  all_goals first
    | exact h
    | exact ⟨h, hfit⟩
    | exact recvSeq_of_state h (by simp) rfl rfl rfl rfl rfl
    | exact recvSeq_of_state h s.leaveSynReceived_state_ne (by simp) (by simp) (by simp) (by simp)
        (by simp)
    | exact recv_of_state h hfit (by simp) (by simp) rfl rfl rfl rfl rfl
    | exact recv_of_fin h hfit (by unfold finMatchesState at hf; split at hf <;> simp_all)
        (by simp) (by simp) rfl rfl rfl rfl rfl
    | skip
  -- A listener's SYN: nothing advertised yet, and nothing received.
  · rename_i hst
    refine ⟨by simp [receiveSequence], Or.inl ?_⟩
    rcases hfit with hz | ⟨-, h₂, -⟩
    · exact hz
    · exact absurd hst h₂
  -- A SYN in SYN-SENT: the peer's SYN is the last ACK, and our SYN's window
  -- runs on from the byte after it.
  all_goals
    rename_i hst _
    have hlen : s.rxBuffer.len = 0 := by
      simp only [receiveSequence, hst, bne_self_eq_false, Bool.false_or, Bool.and_eq_true,
        beq_iff_eq] at h
      exact h.1
    have hwin := (s.takeMss repr).remoteLastWin.toNat_lt
    refine ⟨?_, Or.inl ?_⟩
    · simp only [receiveSequence, rcvNxt, takeSynOptions, takeMss_rxBuffer, hlen, add_add,
        add_zero, dist_self_add]
      simp
      omega
    · rcases hfit with hz | ⟨h₁, -, -⟩
      · exact hz
      · exact absurd hst h₁

/-- What `transition` keeps of the window scale. -/
def OkShift : Except Outcome Socket → Prop
  | .ok s' => s'.remoteWinShift ≤ 14
  | .error _ => True

theorem transition_remoteWinShift {s : Socket} {cx : Context} {src dst : IPAddr}
    {repr : TcpRepr} {control : Control} {ackOfFin : Bool}
    (hw : s.remoteWinShift ≤ 14) :
    OkShift (s.transition cx src dst repr control ackOfFin) := by
  unfold transition
  split
  all_goals simp only [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  all_goals (repeat' split)
  all_goals simp only [OkShift, takeSynOptions, takeMss_remoteWinShift, hw]
  all_goals (try split) <;> simp [hw]

/-! ## `process` -/

/-- What `checkAck` must keep: the invariant if it ends processing. -/
def CheckKeeps : Except Outcome Unit → Prop
  | .ok _ => True
  | .error o => o.1.receiveSequence

theorem checkAck_keeps {s : Socket} {cx : Context} {src dst : IPAddr} {repr : TcpRepr}
    (hw : s.remoteWinShift ≤ 14) (h : s.receiveSequence) :
    CheckKeeps (s.checkAck cx src dst repr) := by
  unfold checkAck
  dsimp only
  repeat' split
  all_goals simp only [CheckKeeps, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
  all_goals first
    | trivial
    | exact h
    | exact challengeAckReply_receiveSequence hw h
    | exact recvSeq_of_state h s.leaveSynReceived_state_ne (by simp) (by simp) (by simp) (by simp)
        (by simp)

theorem process_receiveSequence {s : Socket} {cx : Context} {src dst : IPAddr}
    {repr : TcpRepr} (hr : repr.received) (hw : s.remoteWinShift ≤ 14)
    (hf : s.finMatchesState) (h : s.receiveSequence) :
    (s.process cx src dst repr).1.receiveSequence := by
  simp only [TcpRepr.received, Bool.and_eq_true, decide_eq_true_eq] at hr
  have hc := checkAck_keeps (cx := cx) (src := src) (dst := dst) (repr := repr) hw h
  have ht := trimToWindow_keeps (cx := cx) (src := src) (dst := dst) hw hr.2 h
  unfold process processPhases
  revert hc ht
  cases s.checkAck cx src dst repr with
  | error o => intro hc _; exact hc
  | ok _ =>
    intro _
    cases s.trimToWindow cx src dst repr with
    | error o => intro ht; exact ht
    | ok r =>
      obtain ⟨s', p, off⟩ := r
      intro ⟨hs', hfit⟩
      have hkeep : s'.receiveSequence ∧ s'.finMatchesState ∧ s'.remoteWinShift ≤ 14 ∧
          RecvFits s' off p.size := by
        rcases hs' with rfl | rfl
        · exact ⟨h, hf, hw, hfit⟩
        · exact ⟨h, hf, hw, hfit⟩
      clear hs' hfit
      obtain ⟨h', hf', hw', hfit'⟩ := hkeep
      have key : ∀ c T, s'.transition cx src dst repr c (s'.ackedBy repr).ofFin = T → TransitionKeeps off p.size T ∧ OkShift T := by
        intro c T hT
        subst hT
        exact ⟨transition_receiveSequence h' hf' hfit', transition_remoteWinShift hw'⟩
      simp only [bind, Except.bind, pure, Except.pure]
      split
      all_goals
        rename_i heq
        split at heq
        all_goals
          rename_i htr
          obtain ⟨hk, hk'⟩ := key _ _ htr
          -- The challenge ACK in LAST-ACK, the ACK of a FIN after a gap, or on to
          -- `receive`.
          try split at heq
          all_goals try split at heq
          all_goals cases heq
      all_goals simp only [TransitionKeeps, OkShift] at hk hk'
      all_goals first
        | exact hk
        | exact receive_receiveSequence (by simpa using hk') (by simpa using hk.1)
            (by simpa using hk.2)
        | exact challengeAckReply_receiveSequence (by simpa using hk') (by simpa using hk.1)
        | exact ackReply_keepsReceiveSequence (by simpa using hk') (by simpa using hk.1)

/-! ## Sending -/

theorem reset_receiveSequence (s : Socket) : s.reset.receiveSequence := by
  simp [receiveSequence, Socket.reset]

/-- `prepare` resets the socket, which keeps the invariant, or leaves its
receive side alone, but for closing it. -/
theorem prepare_receiveFrame (s : Socket) (cx : Context) :
    (s.prepare cx).1.receiveSequence ∨
      ((s.prepare cx).1.state = .closed ∨ (s.prepare cx).1.state = s.state) ∧
      (s.prepare cx).1.remoteLastAck = s.remoteLastAck ∧
      (s.prepare cx).1.advertisedEdge = s.advertisedEdge ∧
      (s.prepare cx).1.remoteSeqNo = s.remoteSeqNo ∧
      (s.prepare cx).1.rxBuffer = s.rxBuffer ∧
      (s.prepare cx).1.rxFinReceived = s.rxFinReceived := by
  have hst := s.runTimers_state cx.now
  generalize hr : s.prepare cx = r
  apply Id.of_run_eq_wp hr
  vcgen [prepare]
  all_goals simp +zetaDelta only [reset_receiveSequence, true_or, runTimers_remoteLastAck,
    runTimers_advertisedEdge, runTimers_remoteSeqNo, runTimers_rxBuffer, runTimers_rxFinReceived,
    and_true]
  all_goals rcases hst with h | h <;> simp only [h, true_or, or_true]

/-- A segment `prepare` sends ACKs RCV.NXT, or nothing, and the socket keeps
its window scale. -/
theorem prepare_sent (s : Socket) (cx : Context) :
    ∀ sent, (s.prepare cx).2 = some sent →
      (s.prepare cx).1.remoteWinShift = s.remoteWinShift ∧
      (sent.packet.segment.ackNumber = none ∨
        sent.packet.segment.ackNumber = some (s.prepare cx).1.rcvNxt) := by
  generalize hr : s.prepare cx = r
  apply Id.of_run_eq_wp hr
  vcgen [prepare]
  all_goals (rename_i hsent; cases hsent)
  all_goals simp +zetaDelta only [rcvNxt, runTimers_remoteWinShift, true_or, or_true]

theorem afterSend_receiveSequence {s : Socket} {cx : Context} {sent : Sent}
    (hw : s.remoteWinShift ≤ 14) (h : s.receiveSequence)
    (hack : sent.packet.segment.ackNumber = none ∨
      sent.packet.segment.ackNumber = some s.rcvNxt) :
    (s.afterSend cx sent).receiveSequence := by
  have h₁ : (s.state != .synSent || s.rxBuffer.len == 0) = true := by
    simp only [receiveSequence, Bool.and_eq_true] at h
    exact h.1
  have hscaled := scaled_lt sent.packet.segment.windowLen (k := s.remoteWinShift.toNat)
    (by simpa [UInt8.le_iff_toNat_le] using hw)
  have hwin := sent.packet.segment.windowLen.toNat_lt
  simp only [receiveSequence, rcvNxt, Bool.and_eq_true] at h
  simp only [rcvNxt] at hack
  unfold afterSend
  simp only [Id.run, pure]
  rcases hack with hk | hk
  all_goals simp only [hk]
  all_goals (repeat' split)
  all_goals simp only [receiveSequence, rcvNxt, h₁, Bool.true_and, dist_self]
  all_goals first
    | exact h.2
    | (simp only [Nat.zero_le, decide_true, Bool.and_true, decide_eq_true_eq]
       exact dist_edgeAfter _ _ (by first | exact Nat.le_of_lt hscaled | omega))

theorem prepare_receiveSequence {s : Socket} {cx : Context} (h : s.receiveSequence) :
    (s.prepare cx).1.receiveSequence := by
  rcases s.prepare_receiveFrame cx with hr | ⟨hs, ha, he, hn, hr, hf⟩
  · exact hr
  · rcases hs with hs | hs
    · exact recvSeq_of_state h (by simp [hs]) ha he hn hr hf
    · unfold receiveSequence rcvNxt at h ⊢
      rw [hs, ha, he, hn, hr, hf]
      exact h

theorem dispatch_receiveSequence {s : Socket} {cx : Context} (hw : s.remoteWinShift ≤ 14)
    (h : s.receiveSequence) : (s.dispatch cx).1.receiveSequence := by
  have hp := prepare_receiveSequence (cx := cx) h
  have hsent := s.prepare_sent cx
  unfold dispatch
  revert hp hsent
  cases s.prepare cx with
  | mk s' o =>
    intro hp hsent
    cases o with
    | none => exact hp
    | some sent =>
      obtain ⟨hw', hack⟩ := hsent sent rfl
      dsimp only at hw' hack hp ⊢
      exact afterSend_receiveSequence (hw' ▸ hw) hp hack

/-! ## Calls -/

/-- Taking `k` bytes off the receive buffer moves RCV.NXT nowhere. -/
theorem receiveSequence_of_dequeue {s t : Socket} {k : Nat} (h : s.receiveSequence)
    (hs : t.state = s.state) (ha : t.remoteLastAck = s.remoteLastAck)
    (he : t.advertisedEdge = s.advertisedEdge) (hf : t.rxFinReceived = s.rxFinReceived)
    (hn : t.remoteSeqNo = s.remoteSeqNo.add k) (hl : t.rxBuffer.len + k = s.rxBuffer.len) :
    t.receiveSequence := by
  have hq : t.rcvNxt = s.rcvNxt := by
    simp only [rcvNxt, hn, add_add]
    congr 1
    omega
  unfold receiveSequence at h ⊢
  rw [hq, hs, ha, he, hf]
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h ⊢
  exact ⟨h.1.imp id (by omega), h.2⟩

theorem new_receiveSequence (rx tx : Nat) : (new rx tx).receiveSequence := by
  simp [new, receiveSequence]

/-- Every step keeps RCV.NXT between the last ACK sent and the furthest right
edge advertised, but for the peer's FIN, given that the window scales are in
range and the peer's FIN is received in exactly the states after it. -/
theorem Step.receiveSequence {s s' : Socket} (h : Step s s') (hw : s.windowScalesInRange)
    (hf : s.finMatchesState) (hs : s.receiveSequence) : s'.receiveSequence := by
  simp only [windowScalesInRange, Bool.and_eq_true, decide_eq_true_eq] at hw
  replace hw := hw.1
  cases h with
  | process _ hr => exact process_receiveSequence hr hw hf hs
  | prepare => exact prepare_receiveSequence hs
  | dispatch => exact dispatch_receiveSequence hw hs
  | listen h =>
    obtain ⟨_, rfl⟩ := listen_ok h
    simp [Socket.receiveSequence, Socket.reset]
  | connect h =>
    obtain ⟨_, rfl⟩ := connect_ok h
    simp [Socket.receiveSequence, Socket.reset, RingBuffer.clear]
  | sendSlice h => obtain ⟨_, _, rfl⟩ := sendSlice_ok h; exact hs
  | recv h =>
    obtain ⟨_, rfl⟩ := recv_ok h
    exact receiveSequence_of_dequeue hs rfl rfl rfl rfl rfl (RingBuffer.len_dequeueMany ..)
  | recvSlice h =>
    rw [recvSlice_ok h]
    exact receiveSequence_of_dequeue hs rfl rfl rfl rfl rfl (RingBuffer.len_dequeueSlice ..)
  | reset => exact reset_receiveSequence _
  | close =>
    simp only [Socket.close]
    split
    all_goals first
      | exact hs
      | exact recvSeq_of_state hs (by simp) rfl rfl rfl rfl rfl
  | abort => exact recvSeq_of_state hs (by simp [Socket.abort]) rfl rfl rfl rfl rfl
  | setKeepAlive => simp only [Socket.setKeepAlive]; split <;> exact hs
  | setHopLimit => simp only [Socket.setHopLimit]; split <;> exact hs
  | setCongestionControl => rename_i c; cases c <;> exact hs
  | bind => exact hs
  | _ => exact hs

end Smollet.TCP.Socket
