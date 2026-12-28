import Smollet.TCP.Refinement.Reply

/-!
# The receive window, in the engine and in the spec

RFC 9293 §3.10.7.4 begins with the sequence number. `trimToWindow` tests a
segment and cuts its text to the window. The spec does the same in `checkSeq`
and `trim`. This module shows that the spec allows the engine's answer.

Both sides are measured from RCV.NXT: the window's length `d`, the segment's
distance `y`, which wraps for one that starts before the window, and its text's
length `n`. `checkSeq_accepted` and `checkSeq_refused` compare the tests on
these, and `trim_eq` the text that is kept.

The two do not agree everywhere:

- The engine accepts a segment whose FIN lies just past the window. The spec may
  drop it or pass it on (`finPastWindow`, ADR 0027).
- With a zero window the engine accepts a segment at RCV.NXT with no text,
  whether or not it has a FIN. The spec may drop it or pass it on.
- In TIME-WAIT the engine refuses a segment whose text ends at RCV.NXT with a
  second FIN there, and restarts the timer. The spec accepts the segment, and its
  eighth step restarts the timer.
-/

namespace Smollet.Spec.Tcb

/-- A sequence number is in the window if it is less than the window's length
past RCV.NXT. The window must not be empty: `sle` and `slt` both hold at exactly
2³¹, so a sequence number that far on is in an empty one. `acceptable` tests for
an empty window first. -/
theorem inWindow_iff {t : Tcb} (h0 : t.rcvWnd ≠ 0) (hw : t.rcvWnd ≤ 2 ^ 30) (x : SeqNum) :
    t.inWindow x = decide (SeqNum.dist t.rcvNxt x < t.rcvWnd) := by
  have hd := SeqNum.dist_lt t.rcvNxt x
  have e := SeqNum.add_dist t.rcvNxt x
  generalize SeqNum.dist t.rcvNxt x = y at hd e ⊢
  subst e
  rw [Bool.eq_iff_iff]
  simp only [inWindow, Bool.and_eq_true, SeqNum.sle_iff_dist, SeqNum.slt_iff_dist,
    SeqNum.dist_self_add, SeqNum.dist_add_add, decide_eq_true_eq]
  omega

end Smollet.Spec.Tcb

namespace Smollet.TCP.Socket

open Smollet.Storage Smollet.Wire
open Smollet.Spec (kept Steps Tcb)
open Std.Net (IPAddr)

variable {s : Socket} {t : Tcb} {cx : Context} {src dst : IPAddr} {repr : TcpRepr}

/-- `segmentInWindow`, measured from the window's start. -/
theorem segmentInWindow_iff (w : SeqNum) {d y n : Nat} (hd : d ≤ 2 ^ 30) (hy : y < 2 ^ 32)
    (hn : n ≤ 0x10000) :
    segmentInWindow (w.add y) ((w.add y).add n) w (w.add d) = true ↔
      if n = 0 then (if d = 0 then y = 0 else y < d)
      else d ≠ 0 ∧ (y < d ∨ 0 < (y + n) % 2 ^ 32 ∧ (y + n) % 2 ^ 32 ≤ d) := by
  have h0 : w = w.add 0 := (SeqNum.add_zero w).symm
  have e1 : ((w.add y == (w.add y).add n) = true) ↔ n = 0 := by
    rw [SeqNum.beq_eq, decide_eq_true_eq, SeqNum.dist_self_add]; omega
  have e2 : ((w == w.add d) = true) ↔ d = 0 := by
    rw [SeqNum.beq_eq, decide_eq_true_eq, SeqNum.dist_self_add]; omega
  have e3 : ((w == w.add y) = true) ↔ y = 0 := by
    rw [SeqNum.beq_eq, decide_eq_true_eq, SeqNum.dist_self_add]; omega
  have e4 : (((w.add y).add n == w.sub 1) = true) ↔ (y + n) % 2 ^ 32 = 2 ^ 32 - 1 := by
    rw [SeqNum.beq_eq, decide_eq_true_eq, SeqNum.add_add, SeqNum.sub_one, SeqNum.dist_add_add]
    omega
  simp only [segmentInWindow, e1, e2, e4]
  by_cases hn0 : n = 0
  · subst hn0
    simp only [↓reduceIte]
    by_cases hd0 : d = 0
    · subst hd0
      simp only [↓reduceIte]
      split
      · simp only [Bool.false_eq_true, false_iff]; omega
      · exact e3
    · simp only [hd0, ↓reduceIte]
      split
      · simp only [Bool.false_eq_true, false_iff]; omega
      · simp only [Bool.and_eq_true, SeqNum.sle_iff_dist, SeqNum.slt_iff_dist,
          SeqNum.dist_self_add, SeqNum.dist_add_add]
        omega
  · simp only [hn0, ↓reduceIte]
    by_cases hd0 : d = 0
    · simp [hd0]
    · simp only [hd0, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, SeqNum.sle_iff_dist,
        SeqNum.slt_iff_dist, SeqNum.add_add, SeqNum.dist_self_add, SeqNum.dist_add_add]
      omega

/-- What the relation gives of the receive window: RCV.NXT, RCV.WND, and which
states come before the peer's FIN. -/
structure WindowLinked (s : Socket) (t : Tcb) : Prop where
  start : t.rcvNxt = s.rcvNxt
  size : t.rcvWnd = s.room
  small : s.room ≤ 2 ^ 30
  fin : (t.state.takesText || t.state == .synReceived) = !s.rxFinReceived
  timeWait : (t.state == .timeWait) = (s.state == .timeWait)

/-- The engine's window test, for a segment that is not an RST. -/
def acceptsWindow (s : Socket) (repr : TcpRepr) : Bool :=
  segmentInWindow repr.seqNumber ((repr.seqNumber.add repr.payload.size).add
      (s.laterFinLen repr s.receiveWindow.1 s.receiveWindow.2))
    s.receiveWindow.1 s.receiveWindow.2 || s.finAlone repr s.receiveWindow.1 s.receiveWindow.2

/-- `acceptsWindow`, measured from RCV.NXT. -/
theorem acceptsWindow_iff (h : s.room ≤ 2 ^ 30) (hn : repr.payload.size ≤ 0xFFFF) :
    s.acceptsWindow repr = true ↔
      let d := s.room
      let y := SeqNum.dist s.rcvNxt repr.seqNumber
      let n := repr.payload.size
      let f := if repr.control = .fin ∧ s.rxFinReceived = true ∧ s.state ≠ .timeWait ∧ d ≠ 0
        then 1 else 0
      (if n + f = 0 then (if d = 0 then y = 0 else y < d)
        else d ≠ 0 ∧ (y < d ∨ 0 < (y + (n + f)) % 2 ^ 32 ∧ (y + (n + f)) % 2 ^ 32 ≤ d)) ∨
      repr.control = .fin ∧ s.rxFinReceived = false ∧ d ≠ 0 ∧ (y + n) % 2 ^ 32 = 0 := by
  have hy := SeqNum.dist_lt s.rcvNxt repr.seqNumber
  have e := SeqNum.add_dist s.rcvNxt repr.seqNumber
  simp only [acceptsWindow, receiveWindow_eq, laterFinLen, finAlone]
  generalize SeqNum.dist s.rcvNxt repr.seqNumber = y at hy e ⊢
  rw [← e]
  have e2 : ((s.rcvNxt != s.rcvNxt.add s.room) = true) ↔ s.room ≠ 0 := by
    rw [bne_iff_ne, ne_eq, ← SeqNum.dist_eq_zero, SeqNum.dist_self_add]; omega
  have e3 : (((s.rcvNxt.add y).add repr.payload.size == s.rcvNxt) = true) ↔
      (y + repr.payload.size) % 2 ^ 32 = 0 := by
    rw [SeqNum.beq_eq, decide_eq_true_eq, SeqNum.add_add, SeqNum.dist_add_self]; omega
  have ef : (if (repr.control == .fin && s.rxFinReceived && s.state != .timeWait &&
      s.rcvNxt != s.rcvNxt.add s.room) = true then 1 else 0) =
      if repr.control = .fin ∧ s.rxFinReceived = true ∧ s.state ≠ .timeWait ∧ s.room ≠ 0
        then 1 else 0 := by
    simp only [Bool.and_eq_true, e2, beq_iff_eq, bne_iff_ne, and_assoc]
  rw [ef]
  generalize hf : (if repr.control = .fin ∧ s.rxFinReceived = true ∧ s.state ≠ .timeWait ∧
    s.room ≠ 0 then 1 else 0) = f
  have hf1 : f ≤ 1 := by rw [← hf]; split <;> omega
  rw [Bool.or_eq_true, SeqNum.add_add, segmentInWindow_iff _ h hy (by omega)]
  simp only [Bool.and_eq_true, e2, e3, beq_iff_eq, Bool.not_eq_true', and_assoc]

/-- The spec's test of a segment with neither SYN nor RST, measured from
RCV.NXT. -/
theorem acceptable_iff (h : WindowLinked s t) (hc : repr.control ≠ .syn) :
    t.acceptable (Spec.Seg.ofRepr repr) = true ↔
      let d := s.room
      let y := SeqNum.dist s.rcvNxt repr.seqNumber
      let l := repr.payload.size + if repr.control = .fin then 1 else 0
      if l = 0 then (if d = 0 then y = 0 else y < d)
        else d ≠ 0 ∧ (y < d ∨ (y + (l - 1)) % 2 ^ 32 < d) := by
  have hy := SeqNum.dist_lt s.rcvNxt repr.seqNumber
  have hlen : (Spec.Seg.ofRepr repr).len =
      repr.payload.size + if repr.control = .fin then 1 else 0 := by
    simp [Spec.Seg.len, Spec.Seg.ofRepr, hc, ByteArray.toList_eq_bytes]
  simp only [Tcb.acceptable, hlen]
  generalize (repr.payload.size + if repr.control = .fin then 1 else 0) = l
  have hq : (Spec.Seg.ofRepr repr).seq = repr.seqNumber := rfl
  rw [hq, h.size, h.start]
  by_cases hd : s.room = 0
  · have : ((repr.seqNumber == s.rcvNxt) = true) ↔ SeqNum.dist s.rcvNxt repr.seqNumber = 0 := by
      rw [beq_iff_eq, SeqNum.dist_eq_zero]; exact eq_comm
    by_cases hl : l = 0 <;> simp [hd, hl, this]
  · have hi : ∀ x, t.inWindow x = decide (SeqNum.dist s.rcvNxt x < s.room) := by
      intro x
      rw [Tcb.inWindow_iff (by rw [h.size]; exact hd) (by rw [h.size]; exact h.small), h.start,
        h.size]
    have e := SeqNum.add_dist s.rcvNxt repr.seqNumber
    have e2 : SeqNum.dist s.rcvNxt (repr.seqNumber.add (l - 1)) =
        (SeqNum.dist s.rcvNxt repr.seqNumber + (l - 1)) % 2 ^ 32 := by
      conv => lhs; rw [← e, SeqNum.add_add, SeqNum.dist_self_add]
    by_cases hl : l = 0 <;> simp [hd, hl, hi, e2]

/-- Whether the segment has the peer's first FIN just past the window, measured
from RCV.NXT. -/
theorem finJustPast_iff (h : WindowLinked s t) (hc : repr.control ≠ .syn) :
    t.finJustPast (Spec.Seg.ofRepr repr) = true ↔
      repr.control = .fin ∧ s.rxFinReceived = false ∧
        (SeqNum.dist s.rcvNxt repr.seqNumber + repr.payload.size) % 2 ^ 32 = s.room := by
  have hsm := h.small
  have e := SeqNum.add_dist s.rcvNxt repr.seqNumber
  have e1 : (Tcb.trim t (Spec.Seg.ofRepr repr)).finSeq =
      s.rcvNxt.add (SeqNum.dist s.rcvNxt repr.seqNumber + repr.payload.size) := by
    rw [← SeqNum.add_add, e]
    simp [Tcb.trim, Spec.Seg.ofRepr, hc, ByteArray.toList_eq_bytes]
  have hs : (Spec.Seg.ofRepr repr).fin = (repr.control == .fin) := rfl
  simp only [Tcb.finJustPast, h.fin, e1, h.start, h.size, hs, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true', and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [← SeqNum.dist_eq_zero, SeqNum.dist_add_add]
  omega

/-- A segment the engine's window test accepts, the spec's first step may pass
on. In TIME-WAIT it may not, if only the text of a second FIN's segment reaches the
window: `Tcb.mem_arriveOther_timeWait` covers that state. -/
theorem checkSeq_accepted {now : Instant} (h : WindowLinked s t) (hT : s.state ≠ .timeWait) (hc : repr.control ≠ .syn)
    (hr : repr.control ≠ .rst) (hn : repr.payload.size ≤ 0xFFFF)
    (ha : s.acceptsWindow repr = true) :
    .more t ∈ t.checkSeq kept now (Spec.Seg.ofRepr repr) := by
  have hy := SeqNum.dist_lt s.rcvNxt repr.seqNumber
  have hsm := h.small
  rw [acceptsWindow_iff h.small hn] at ha
  have hrst : (Spec.Seg.ofRepr repr).rst = false := by simp [Spec.Seg.ofRepr, hr]
  have hk : kept.contains .finPastWindow = true := by decide
  have h1 := acceptable_iff h hc
  have h2 := finJustPast_iff h hc
  have he : { Spec.Seg.ofRepr repr with fin := false } =
      Spec.Seg.ofRepr { repr with control := .none } := by
    have e1 : (repr.control == .syn) = false := by simp [hc]
    have e2 : (repr.control == .rst) = false := by simp [hr]
    simp only [Spec.Seg.ofRepr, e1, e2]
    rfl
  have h3 := acceptable_iff (repr := { repr with control := .none }) h (by simp)
  have h4 : ((Spec.Seg.ofRepr repr).seq == t.rcvNxt) = true ↔
      SeqNum.dist s.rcvNxt repr.seqNumber = 0 := by
    rw [beq_iff_eq, SeqNum.dist_eq_zero, h.start]; exact eq_comm
  have h5 : (t.rcvWnd == 0) = true ↔ s.room = 0 := by rw [h.size, beq_iff_eq]
  unfold Tcb.checkSeq
  rw [he]
  simp only [hrst, Bool.false_eq_true, ↓reduceIte, hk, Bool.true_and]
  split
  · simp
  · rename_i hna
    rw [ite_eq_left]
    · simp
    · rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, h2, h3, h4, h5]
      rw [h1] at hna
      clear h1 h2 h3 h4 h5
      dsimp only at ha hna ⊢
      generalize SeqNum.dist s.rcvNxt repr.seqNumber = y at *
      generalize repr.payload.size = n at *
      by_cases hf : repr.control = .fin <;> by_cases hR : s.rxFinReceived = true <;>
        by_cases hd : s.room = 0 <;>
        by_cases hn0 : n = 0 <;>
        simp_all <;> omega

/-- A segment the engine's window test refuses, the spec's first step may drop,
and restart TIME-WAIT if that is the state. The exception is the segment in
TIME-WAIT whose text ends at RCV.NXT, with a FIN there. The spec passes it on. -/
theorem checkSeq_refused {now : Instant} (h : WindowLinked s t) (hc : repr.control ≠ .syn)
    (hr : repr.control ≠ .rst) (hn : repr.payload.size ≤ 0xFFFF)
    (hfr : s.state = .timeWait → s.rxFinReceived = true) (ha : s.acceptsWindow repr = false) :
    (.done t ∈ t.checkSeq kept now (Spec.Seg.ofRepr repr) ∧ (s.state = .timeWait →
      .done { t with timeWaitFrom := now } ∈ t.checkSeq kept now (Spec.Seg.ofRepr repr))) ∨
    s.state = .timeWait ∧ .more t ∈ t.checkSeq kept now (Spec.Seg.ofRepr repr) ∧
      repr.control = .fin ∧ s.room ≠ 0 ∧ repr.seqNumber.add repr.payload.size = s.rcvNxt := by
  have hy := SeqNum.dist_lt s.rcvNxt repr.seqNumber
  have hsm := h.small
  have hrst : (Spec.Seg.ofRepr repr).rst = false := by simp [Spec.Seg.ofRepr, hr]
  have h1 := acceptable_iff h hc
  have ha' := mt (acceptsWindow_iff h.small hn).mpr (by simp [ha])
  cases hacc : t.acceptable (Spec.Seg.ofRepr repr) with
  | false =>
    left
    have ht : (t.state == .timeWait) = (s.state == .timeWait) := h.timeWait
    simp only [Tcb.checkSeq, hrst, hacc, Bool.false_eq_true, ↓reduceIte, ht]
    by_cases hT : s.state = .timeWait
    · simp only [hT, beq_self_eq_true, ↓reduceIte]
      split <;> simp
    · simp only [beq_iff_eq, hT, ↓reduceIte, false_imp_iff, and_true]
      split <;> simp
  | true =>
    right
    have hm : .more t ∈ t.checkSeq kept now (Spec.Seg.ofRepr repr) := by
      simp [Tcb.checkSeq, hrst, hacc]
    have hacc' := h1.mp hacc
    have e : repr.seqNumber.add repr.payload.size = s.rcvNxt ↔
        (SeqNum.dist s.rcvNxt repr.seqNumber + repr.payload.size) % 2 ^ 32 = 0 := by
      rw [eq_comm, ← SeqNum.dist_eq_zero]
      conv => lhs; rw [← SeqNum.add_dist s.rcvNxt repr.seqNumber, SeqNum.add_add]
      rw [SeqNum.dist_self_add]
    rw [e]
    clear h1 hacc e
    dsimp only at ha' hacc'
    generalize SeqNum.dist s.rcvNxt repr.seqNumber = y at *
    generalize repr.payload.size = n at *
    by_cases hf : repr.control = .fin <;> by_cases hR : s.rxFinReceived = true <;>
      by_cases hT : s.state = .timeWait <;> by_cases hd : s.room = 0 <;>
      by_cases hn0 : n = 0 <;> simp_all <;> omega

/-- The text the engine keeps is the text the spec keeps, as far past
RCV.NXT. -/
theorem trim_eq (h : WindowLinked s t) (hc : repr.control ≠ .syn)
    (hn : repr.payload.size ≤ 0xFFFF) (hR : s.rxFinReceived = false)
    (ha : s.acceptsWindow repr = true) :
    let start := s.receiveWindow.1.max repr.seqNumber
    let edge := s.receiveWindow.2.min (repr.seqNumber.add repr.payload.size)
    (t.trim (Spec.Seg.ofRepr repr)).off = start.diff s.receiveWindow.1 ∧
      (t.trim (Spec.Seg.ofRepr repr)).text =
        (repr.payload.extract (start.diff repr.seqNumber) (edge.diff repr.seqNumber)).bytes := by
  have hy := SeqNum.dist_lt s.rcvNxt repr.seqNumber
  have hsm := h.small
  replace ha := (acceptsWindow_iff h.small hn).mp ha
  have e := SeqNum.add_dist s.rcvNxt repr.seqNumber
  have hs : (Spec.Seg.ofRepr repr).syn = false := by simp [Spec.Seg.ofRepr, hc]
  have hq : (Spec.Seg.ofRepr repr).seq = repr.seqNumber := rfl
  have hx : (Spec.Seg.ofRepr repr).text = repr.payload.bytes := ByteArray.toList_eq_bytes _
  have hl : repr.payload.bytes.length = repr.payload.size := ByteArray.length_bytes _
  simp only [Tcb.trim, hs, hq, hx, Bool.false_eq_true, ↓reduceIte, h.start, h.size,
    receiveWindow_eq, SeqNum.diff, ByteArray.bytes_extract]
  simp only [hR, Bool.false_eq_true, false_and, and_false, ↓reduceIte, Nat.add_zero] at ha
  generalize repr.payload.bytes = l at hl ⊢
  generalize repr.payload.size = n at *
  generalize SeqNum.dist s.rcvNxt repr.seqNumber = y at *
  rw [← e]
  have hcase : (y ≤ s.room ∧ y < 2 ^ 31) ∨ 2 ^ 32 ≤ y + n := by
    clear hy
    by_cases hn0 : n = 0 <;> by_cases hd : s.room = 0 <;> simp_all <;> omega
  -- The last octet kept is the segment's or the window's.
  have hcut : ∀ a b, (l.take (min b n)).drop a = (l.drop a).take (b - a) := by
    intro a b
    rw [List.drop_take, ← hl]
    rcases Nat.le_total b l.length with hb | hb
    · rw [Nat.min_eq_left hb]
    · rw [Nat.min_eq_right hb, List.take_of_length_le (by simp),
        List.take_of_length_le (by simp; omega)]
  have hmin : SeqNum.dist (s.rcvNxt.add y)
      ((s.rcvNxt.add s.room).min ((s.rcvNxt.add y).add n)) =
        min ((s.room + (2 ^ 32 - y)) % 2 ^ 32) n := by
    simp only [SeqNum.min, SeqNum.slt_iff_dist, SeqNum.add_add, SeqNum.dist_add_add]
    split <;> simp only [SeqNum.dist_add_add] <;> omega
  rw [hmin, hcut]
  rcases hcase with ⟨h1, h2⟩ | h1
  · have hsle : SeqNum.sle s.rcvNxt (s.rcvNxt.add y) = true := SeqNum.sle_add _ (by omega)
    have hmax : s.rcvNxt.max (s.rcvNxt.add y) = s.rcvNxt.add y := by
      simp only [SeqNum.max, SeqNum.sgt_eq, SeqNum.dist_add_self]
      rw [ite_eq_right (by simp only [decide_eq_true_eq]; omega)]
    simp only [hsle, ↓reduceIte, hmax, SeqNum.dist_self, SeqNum.dist_self_add]
    refine ⟨by omega, ?_⟩
    congr 1
    omega
  · have hsle : SeqNum.sle s.rcvNxt (s.rcvNxt.add y) = false := by
      rw [Bool.eq_false_iff, ne_eq, SeqNum.sle_iff_dist, SeqNum.dist_self_add]; omega
    have hmax : s.rcvNxt.max (s.rcvNxt.add y) = s.rcvNxt := by
      simp only [SeqNum.max, SeqNum.sgt_eq, SeqNum.dist_add_self]
      rw [ite_eq_left (by simp only [decide_eq_true_eq]; omega)]
    simp only [hsle, Bool.false_eq_true, ↓reduceIte, hmax, SeqNum.dist_self,
      SeqNum.dist_add_self, true_and]
    congr 1
    omega

end Smollet.TCP.Socket
