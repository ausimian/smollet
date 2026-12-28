import Smollet.TCP.Refinement.Window

/-!
# The ACK, in the engine and in the spec

RFC 9293 §3.10.7.4's fifth step. The engine splits it: `checkAck` refuses an
unacceptable ACK before anything else, `transition` changes the state, and
`takeAck` frees what is acknowledged and takes the window. The spec does the last
two together (`Spec.Tcb.afterAck`, `Spec.Tcb.ackOutcome`).

- `checkAck_connected` and `checkAck_synReceived` say which ACKs `checkAck` lets
  through. Measured from SND.UNA, one is no further than SND.NXT or lies below
  SND.UNA. None lies exactly 2³¹ on, where the comparisons disagree.
- `afterAck_eq` says that `takeAck` leaves what `afterAck` does.
-/

set_option experimental.vcgen true

namespace Smollet.TCP.Socket

open Smollet.Storage Smollet.Wire Std.WP
open Smollet.Spec (kept Steps Tcb)
open Std.Net (IPAddr)

variable {s : Socket} {t : Tcb} {cx : Context} {src dst : IPAddr} {repr : TcpRepr}

/-! ## `takeAck`'s fields -/

/-- The window `takeAck` leaves: the segment's, if it is fresh. -/
theorem takeAck_window (s : Socket) (cx : Context) (repr : TcpRepr) (n : Nat) :
    (s.takeAck cx repr n).remoteWinLen = (if s.windowFresh repr then
        repr.windowLen.toNat <<<
          (if repr.control == .syn then 0 else (s.remoteWinScale.getD 0).toNat)
        else s.remoteWinLen) ∧
      (s.takeAck cx repr n).sndWl1 = (if s.windowFresh repr then repr.seqNumber else s.sndWl1) ∧
      (s.takeAck cx repr n).sndWl2 =
        (if s.windowFresh repr then repr.ackNumber.getD s.localSeqNo else s.sndWl2) := by
  generalize h : s.takeAck cx repr n = r
  apply Id.of_run_eq_wp h
  vcgen [takeAck] <;> simp_all +zetaDelta [windowFresh, currentAck_lastTs]

theorem updateTimers_window (s : Socket) (cx : Context) (repr : TcpRepr) (n : Nat) (all : Bool) :
    (s.updateTimers cx repr n all).remoteWinLen = s.remoteWinLen ∧
      (s.updateTimers cx repr n all).sndWl1 = s.sndWl1 ∧
      (s.updateTimers cx repr n all).sndWl2 = s.sndWl2 ∧
      (s.updateTimers cx repr n all).closeQueued = s.closeQueued := by
  generalize h : s.updateTimers cx repr n all = r
  apply Id.of_run_eq_wp h
  vcgen [updateTimers] <;> simp_all +zetaDelta

theorem takeAck_closeQueued (s : Socket) (cx : Context) (repr : TcpRepr) (n : Nat) :
    (s.takeAck cx repr n).closeQueued = s.closeQueued := by
  generalize h : s.takeAck cx repr n = r
  apply Id.of_run_eq_wp h
  vcgen [takeAck] <;> simp_all +zetaDelta

/-! ## Which ACKs are let through -/

/-- What `checkAck` lets through once our SYN is acknowledged, if it is not an
RST: a segment with an ACK and no SYN, whose ACK passes the three bounds. -/
theorem checkAck_connected (h : s.checkAck cx src dst repr = .ok ()) (hs : s.synReceived = true)
    (ha : s.synAcked = true) (hr : repr.control ≠ .rst) :
    repr.control ≠ .syn ∧ ∃ a, repr.ackNumber = some a ∧
      SeqNum.slt a (s.localSeqNo.sub s.maxSndWnd) = false ∧ SeqNum.sgt a s.sndMax = false := by
  unfold checkAck at h
  dsimp only at h
  repeat' split at h
  all_goals try simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at h
  all_goals simp_all [synReceived, synAcked]

/-- In SYN-RECEIVED it is an ACK of our SYN, which has gone. -/
theorem checkAck_synReceived (h : s.checkAck cx src dst repr = .ok ()) (hs : s.state = .synReceived)
    (hr : repr.control ≠ .rst) :
    repr.control ≠ .syn ∧ repr.ackNumber = some (s.localSeqNo.add 1) ∧ s.sndMax ≠ s.localSeqNo := by
  unfold checkAck at h
  dsimp only at h
  repeat' split at h
  all_goals try simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at h
  all_goals simp_all [acksSyn]

/-- What bounds the send sequence: no more is in flight than the transmit buffer
holds, and our FIN, and the peer's largest window is well under 2³¹. -/
structure SendLinked (s : Socket) : Prop where
  sent : SeqNum.dist s.localSeqNo s.sndMax ≤
    s.txBuffer.len + (if (sentFlags s.state).2 then 1 else 0)
  queue : s.txBuffer.len ≤ 2 ^ 30
  window : s.maxSndWnd ≤ 0xFFFF <<< 14

theorem RelatedParts.sendLinked (h : RelatedParts s t) (hcap : s.txBuffer.capacity ≤ 2 ^ 30)
    (hs : s.synReceived = true) (ha : s.synAcked = true) : SendLinked s := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, h12, -⟩ := invariants_iff.mp h.invariants
  have h11 := (sentFitsQueue_iff s).mp h11
  refine ⟨?_, Nat.le_trans (RingBuffer.len_le_capacity h.txWellFormed) hcap, ?_⟩
  · obtain ⟨h1, h2, -⟩ := ne_of_synReceived hs
    simp only [h1, h2, false_or, unackedControl] at h11
    cases hq : s.state <;> simp_all [sentFlags, synAcked]
  · simpa only [maxSndWndInRange, decide_eq_true_eq] using h12

/-- An ACK `checkAck` lets through is one of something sent, or one well below
SND.UNA. -/
theorem SendLinked.ack (h : SendLinked s) {a : SeqNum}
    (h1 : SeqNum.slt a (s.localSeqNo.sub s.maxSndWnd) = false)
    (h2 : SeqNum.sgt a s.sndMax = false) :
    SeqNum.dist s.localSeqNo a ≤ SeqNum.dist s.localSeqNo s.sndMax ∨
      2 ^ 31 < SeqNum.dist s.localSeqNo a := by
  obtain ⟨hm, hq, hw⟩ := h
  have hd := SeqNum.dist_lt s.localSeqNo a
  have e := SeqNum.add_dist s.localSeqNo a
  have hd' := SeqNum.dist_lt s.localSeqNo s.sndMax
  have e' := SeqNum.add_dist s.localSeqNo s.sndMax
  generalize SeqNum.dist s.localSeqNo a = d at *
  generalize SeqNum.dist s.localSeqNo s.sndMax = m at *
  subst e
  rw [← e'] at h2
  have hw : s.maxSndWnd ≤ 2 ^ 30 := Nat.le_trans hw (by decide)
  have hm : m ≤ 2 ^ 30 + 1 := by split at hm <;> omega
  rw [SeqNum.sub_eq _ (by omega)] at h1
  rw [Bool.eq_false_iff, ne_eq, SeqNum.slt_iff_dist, SeqNum.dist_add_add] at h1
  simp only [SeqNum.sgt_eq, SeqNum.dist_add_add, decide_eq_false_iff_not] at h2
  omega

/-- Nor does the spec read such an ACK as one of something not yet sent. The
margin is small: the peer's largest window and what is in flight add up to a
little under 2³¹. -/
theorem SendLinked.not_beyond (h : SendLinked s) {a : SeqNum}
    (h1 : SeqNum.slt a (s.localSeqNo.sub s.maxSndWnd) = false)
    (h2 : SeqNum.sgt a s.sndMax = false) : SeqNum.slt s.sndMax a = false := by
  obtain ⟨hm, hq, hw⟩ := h
  have hd := SeqNum.dist_lt s.localSeqNo a
  have e := SeqNum.add_dist s.localSeqNo a
  have e' := SeqNum.add_dist s.localSeqNo s.sndMax
  generalize SeqNum.dist s.localSeqNo a = d at *
  generalize SeqNum.dist s.localSeqNo s.sndMax = m at *
  subst e
  rw [← e'] at h2 ⊢
  have hw : s.maxSndWnd ≤ 2 ^ 30 - 2 ^ 14 := Nat.le_trans hw (by decide)
  have hm : m ≤ 2 ^ 30 + 1 := by split at hm <;> omega
  rw [SeqNum.sub_eq _ (by omega)] at h1
  rw [Bool.eq_false_iff, ne_eq, SeqNum.slt_iff_dist, SeqNum.dist_add_add] at h1 ⊢
  simp only [SeqNum.sgt_eq, SeqNum.dist_add_add, decide_eq_false_iff_not] at h2
  omega

/-! ## Taking it -/

/-- The TCB with `u`'s send side. -/
def withSendSide (t : Tcb) (u : Socket) : Tcb :=
  { t with
    sndUna := u.localSeqNo, synAcked := true, sendQueue := u.txBuffer.contents.bytes
    sndWnd := some u.remoteWinLen, sndWl1 := u.sndWl1, sndWl2 := u.sndWl2
    maxSndWnd := u.maxSndWnd }

/-- What a TCB in a synchronized state holds of the socket's send side. -/
structure SendSide (s : Socket) (t : Tcb) : Prop where
  synAcked : t.synAcked = true
  sndUna : t.sndUna = s.localSeqNo
  sendQueue : t.sendQueue = s.txBuffer.contents.bytes
  sndWnd : t.sndWnd = some s.remoteWinLen
  sndWl1 : t.sndWl1 = s.sndWl1
  sndWl2 : t.sndWl2 = s.sndWl2
  maxSndWnd : t.maxSndWnd = s.maxSndWnd
  scale : t.sndShift = (s.remoteWinScale.getD 0).toNat

theorem Linked.sendSide (h : Linked s t) (hs : s.synReceived = true) (ha : s.synAcked = true) :
    SendSide s t := by
  obtain ⟨hc, hl, -⟩ := ne_of_synReceived hs
  have hw := h.sndWnd
  split at hw
  · rename_i w hw'
    exact ⟨(h.synAcked hc hl).trans ha, h.sndUna hc hl, h.sendQueue hc, hw'.trans (by rw [hw.1]),
      hw.2.1, hw.2.2, h.maxSndWnd hc hl, (h.scales hs ha).1⟩
  · simp_all

/-- What the segment acknowledges, for an ACK `d` past SND.UNA: `d` octets, or
all of the queue and our FIN, or nothing if the ACK is an old one. -/
theorem SendLinked.acked (h : SendLinked s) (hsyn : (sentFlags s.state).1 = false)
    (hr : repr.control ≠ .rst) {a : SeqNum} (ha : repr.ackNumber = some a)
    (hb : SeqNum.dist s.localSeqNo a ≤ SeqNum.dist s.localSeqNo s.sndMax ∨
      2 ^ 31 < SeqNum.dist s.localSeqNo a) :
    ((s.ackedBy repr).ofFin = true ↔ (sentFlags s.state).2 = true ∧
      SeqNum.dist s.localSeqNo a = s.txBuffer.len + 1) ∧
    (SeqNum.dist s.localSeqNo a ≤ 2 ^ 30 + 1 ∧
        (s.ackedBy repr).len = min s.txBuffer.len (SeqNum.dist s.localSeqNo a) ∨
      2 ^ 31 < SeqNum.dist s.localSeqNo a ∧ (s.ackedBy repr).len = 0) := by
  obtain ⟨hm, hq, -⟩ := h
  rcases hb with hb | hb
  · have hd : SeqNum.dist s.localSeqNo a ≤ 2 ^ 30 + 1 := by split at hm <;> omega
    obtain ⟨h1, h2⟩ := ackedBy_some hsyn hr ha (by omega)
    rw [h1, h2]
    refine ⟨by simp only [Bool.and_eq_true, beq_iff_eq]; exact and_congr_right fun _ => eq_comm,
      .inl ⟨hd, ?_⟩⟩
    by_cases hsf : (sentFlags s.state).2 = true <;>
      by_cases hf : s.txBuffer.len + 1 = SeqNum.dist s.localSeqNo a <;>
      simp only [hsf, hf, beq_iff_eq, Bool.true_and, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte] at hm ⊢ <;> omega
  · refine ⟨?_, .inr ⟨hb, ackedBy_old hsyn ha (by omega)⟩⟩
    constructor
    · intro hf
      exfalso
      revert hf
      unfold ackedBy
      simp only [ha, hsyn, Bool.false_eq_true, ↓reduceIte, SeqNum.add_zero, SeqNum.sge_eq]
      rw [ite_eq_right (by simp only [decide_eq_true_eq]; omega)]
      exact Bool.false_ne_true
    · intro hf; omega

/-- `takeAck` leaves what the spec's fifth step does. `s` is the socket once
`transition` has changed its state, and `n` is what the segment acknowledges. -/
theorem afterAck_eq (h : SendSide s t) (hw : s.txBuffer.wellFormed = true)
    (hq : s.txBuffer.len ≤ 2 ^ 30) (hs : repr.control ≠ .syn) {a : SeqNum}
    (ha : repr.ackNumber = some a) {n : Nat} {all : Bool}
    (hn : SeqNum.dist s.localSeqNo a ≤ 2 ^ 30 + 1 ∧
        n = min s.txBuffer.len (SeqNum.dist s.localSeqNo a) ∨
      2 ^ 31 < SeqNum.dist s.localSeqNo a ∧ n = 0) :
    t.afterAck (Spec.Seg.ofRepr repr) a =
      withSendSide t ((s.takeAck cx repr n).updateTimers cx repr n all) := by
  obtain ⟨u1, -⟩ := updateTimers_sending (s := s.takeAck cx repr n) (cx := cx) (repr := repr) n all
  obtain ⟨w1, w2, w3, -⟩ := updateTimers_window (s.takeAck cx repr n) cx repr n all
  obtain ⟨v1, v2, v3⟩ := takeAck_window s cx repr n
  have w4 := (updateTimers_sndMax (s := s.takeAck cx repr n) (cx := cx) (repr := repr) (n := n)
    (all := all)).2.2
  have hds : t.dataStart = s.localSeqNo := by simp [Tcb.dataStart, h.synAcked, h.sndUna]
  have hlen : t.sendQueue.length = s.txBuffer.len := by
    rw [h.sendQueue, RingBuffer.length_contents hw]
  have hsyn : (repr.control == .syn) = false := by simp [hs]
  have hoff : t.windowOffered (Spec.Seg.ofRepr repr) =
      repr.windowLen.toNat <<< (s.remoteWinScale.getD 0).toNat := by
    simp [Tcb.windowOffered, Spec.Seg.ofRepr, hsyn, h.scale]
  have hseq : (Spec.Seg.ofRepr repr).seq = repr.seqNumber := rfl
  simp only [withSendSide, u1, w1, w2, w3, w4, v1, v2, v3, updateTimers_txBuffer, takeAck_txBuffer,
    takeAck_maxSndWnd, hsyn, Bool.false_eq_true, ↓reduceIte]
  rcases hn with ⟨hd, hn⟩ | ⟨hd, hn⟩
  · -- The ACK is taken.
    have hc := currentAck_some ha (show SeqNum.dist s.localSeqNo a < 2 ^ 31 by omega)
    have hnew : t.windowNewer (Spec.Seg.ofRepr repr) a = s.windowFresh repr := by
      simp only [Tcb.windowNewer, windowFresh, hsyn, hc, h.sndWnd, h.sndWl1, h.sndWl2, h.sndUna,
        hseq, Option.isNone_some, Bool.false_or]
      rw [(SeqNum.sle_iff_dist _ _).mpr (by omega), Bool.true_and]
    have hadv : t.advanced a = { t with
        sndUna := a, sendQueue := (s.txBuffer.dequeueAllocated n).contents.bytes,
        synAcked := true } := by
      rw [RingBuffer.contents_dequeueAllocated hw, ← h.sendQueue]
      simp only [Tcb.advanced, h.sndUna, hds, hlen, SeqNum.slt_iff_dist]
      split
      · rename_i h0
        congr 1
        split
        · rename_i hf
          simp only [Tcb.finAcked, Tcb.dataEnd, hds, hlen, Bool.and_eq_true, beq_iff_eq,
            SeqNum.add_add] at hf
          have : SeqNum.dist s.localSeqNo a = s.txBuffer.len + 1 := by
            rw [hf.2, SeqNum.dist_self_add]; omega
          rw [show n = s.txBuffer.len by omega]
        · rw [hn]
      · have h0 : SeqNum.dist s.localSeqNo a = 0 := by omega
        have : n = 0 := by omega
        rw [this, List.drop_zero, ← SeqNum.dist_eq_zero.mp h0, ← h.sndUna, ← h.synAcked]
    have hdq : (if n > 0 then s.txBuffer.dequeueAllocated n else s.txBuffer).contents.bytes =
        (s.txBuffer.dequeueAllocated n).contents.bytes := by
      split
      · rfl
      · rw [RingBuffer.contents_dequeueAllocated hw, show n = 0 by omega, List.drop_zero]
    simp only [Tcb.afterAck, hnew, hadv, hoff, (takeAck_some s cx repr n hc).1, hdq, ha,
      Option.getD_some, Tcb.takeWindow, h.maxSndWnd, hseq]
    split
    · rfl
    · rw [← h.sndWnd, ← h.sndWl1, ← h.sndWl2, ← h.maxSndWnd]
  · -- An old ACK leaves both sides alone.
    have hc := currentAck_old ha (show 2 ^ 31 ≤ SeqNum.dist s.localSeqNo a by omega)
    have hf : s.windowFresh repr = false := by simp [windowFresh, hsyn, hc]
    have hnew : t.windowNewer (Spec.Seg.ofRepr repr) a = false := by
      simp only [Tcb.windowNewer, h.sndUna, Bool.and_eq_false_iff]
      left
      rw [Bool.eq_false_iff, ne_eq, SeqNum.sle_iff_dist]
      omega
    have hadv : t.advanced a = t := by
      rw [Tcb.advanced, h.sndUna, ite_eq_right (by rw [SeqNum.slt_iff_dist]; omega)]
    simp only [Tcb.afterAck, hnew, hadv, hf, hn, Nat.lt_irrefl, gt_iff_lt, Bool.false_eq_true,
      ↓reduceIte]
    rw [(takeAck_none s cx repr 0 hc).1, ← h.sndWnd, ← h.sndWl1, ← h.sndWl2, ← h.maxSndWnd,
      ← h.sndUna, ← h.sendQueue, ← h.synAcked]

end Smollet.TCP.Socket
