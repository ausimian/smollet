import Smollet.TCP.Invariants.SendSequence

/-!
# Segments sent carry queued data

Every segment `prepare` builds with data is the transmit buffer's bytes at
its sequence number, within what is queued, and inside the peer's window
but for a zero-window probe and what a fast retransmission sends again
(`sendsQueuedData`), for a transmit buffer of at most 2³⁰ bytes.

`prepare` reads the data with `RingBuffer.getAllocated`, from SND.UNA for a
fast retransmission and from SND.NXT otherwise, and `getAllocated` returns
only queued bytes, the same `readAllocated` reads
(`RingBuffer.readAllocated_getAllocated`). Data from SND.NXT means SND.NXT
is within the queued data, under 2³⁰ bytes past SND.UNA, so SND.UNA comes
first and the window's limit, measured from SND.NXT, keeps the segment
inside the window.
-/

set_option experimental.vcgen true

namespace Smollet.TCP.Socket

open Smollet.Storage Smollet.Wire Std.WP SeqNum

/-! ## What a segment needs -/

/-- `sendsQueuedData` as a function of what it reads: SND.UNA, how far past it
sending has got, the transmit buffer and the peer's window, and the segment's
control, sequence number, payload and flags. -/
def queuedOk (L : SeqNum) (M : Nat) (tx : RingBuffer) (W : Nat) (control : Control) (seq : SeqNum)
    (payload : ByteArray) (zwp ka fr : Bool) : Bool :=
  if ka || payload.isEmpty then true
  else
    let start := L.add (if control == .syn then 1 else 0)
    let offset := seq.diff start
    (SeqNum.sle start seq && payload == tx.readAllocated offset payload.size &&
      offset + payload.size ≤ tx.len) && (zwp || offset + payload.size ≤ W ||
        (fr && offset + payload.size ≤ M))

theorem sendsQueuedData_mk (p : Socket) (src dst : Std.Net.IPAddr) (hop : UInt8)
    (sp dp : UInt16) (control : Control) (seq : SeqNum) (ack : Option SeqNum) (win : UInt16)
    (ws : Option UInt8) (mss : Option UInt16) (sackP : Bool) (sackR : List (UInt32 × UInt32))
    (ts : Option Timestamp) (payload : ByteArray) (zwp ka fr : Bool) :
    p.sendsQueuedData ⟨⟨src, dst, hop, ⟨sp, dp, control, seq, ack, win, ws, mss, sackP, sackR, ts,
      payload⟩⟩, zwp, ka, fr⟩ =
      queuedOk p.localSeqNo p.sentLen p.txBuffer p.remoteWinLen control seq payload zwp ka fr := rfl

theorem queuedOk_keepAlive {L : SeqNum} {M W : Nat} {tx : RingBuffer} {c : Control} {seq : SeqNum}
    {pl : ByteArray} {zwp ka fr : Bool} (h : ka = true) : queuedOk L M tx W c seq pl zwp ka fr := by
  simp [queuedOk, h]

theorem queuedOk_empty {L : SeqNum} {M W : Nat} {tx : RingBuffer} {c : Control} {seq : SeqNum}
    {zwp ka fr : Bool} : queuedOk L M tx W c seq .empty zwp ka fr := by
  simp [queuedOk, ByteArray.isEmpty]

/-- Our FIN as the zero-window probe goes with no data. -/
theorem queuedOk_finProbe {t : Socket} {L : SeqNum} {M W : Nat} {tx : RingBuffer} {c : Control}
    {seq : SeqNum} {pl : ByteArray} {zwp ka fr : Bool} (h : (t.wantsFin && pl.isEmpty) = true) :
    queuedOk L M tx W c seq pl zwp ka fr := by
  simp only [Bool.and_eq_true] at h
  simp [queuedOk, h.2]

/-- An ACK alone carries no data, so its sequence number does not matter. -/
theorem queuedOk_ack {L a seq : SeqNum} {M W : Nat} {tx : RingBuffer} {c : Control}
    {pl : ByteArray} {r : TcpRepr} {zwp ka fr : Bool} (hp : r.payload = pl)
    (h : queuedOk L M tx W c seq pl zwp ka fr) :
    queuedOk L M tx W c (if r.isEmpty = true then a else seq) pl zwp ka fr := by
  split
  · rename_i he
    simp only [TcpRepr.isEmpty, Bool.and_eq_true] at he
    simp [queuedOk, ← hp, he.1]
  · exact h

/-- Bytes `getAllocated` returns end within what is queued. -/
theorem getAllocated_end (b : RingBuffer) (off sz : Nat)
    (h : (b.getAllocated off sz).isEmpty = false) :
    off + (b.getAllocated off sz).size ≤ b.len := by
  have := RingBuffer.size_getAllocated b off sz
  simp only [ByteArray.isEmpty, beq_eq_false_iff_ne, ne_eq] at h
  omega

/-- A fast retransmission: queued data from SND.UNA, as much as was sent
before or the window allows. -/
theorem queuedOk_retx {L : SeqNum} {M W : Nat} {tx : RingBuffer} {c : Control} {sz : Nat}
    {zwp ka : Bool} (hc : c ≠ .syn) (hsz : sz ≤ max M W) :
    queuedOk L M tx W c L (tx.getAllocated 0 sz) zwp ka true := by
  have hc' : (c == .syn) = false := by simpa using hc
  have hsize := RingBuffer.size_getAllocated tx 0 sz
  unfold queuedOk
  simp only [hc', Bool.false_eq_true, ite_false, SeqNum.add_zero, SeqNum.diff, dist_self,
    sle_refl, RingBuffer.readAllocated_getAllocated, beq_self_eq_true, Bool.true_and]
  split
  · rfl
  · rename_i hne
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hne
    have hend := getAllocated_end _ _ _ hne.2
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    omega

/-- Data from SND.NXT, as much as the window from there allows, or a
zero-window probe. -/
theorem queuedOk_data {t : Socket} {c : Control} {sz : Nat} {zwp ka fr : Bool}
    (hL : t.txBuffer.len ≤ 2 ^ 30) (hc : c ≠ .syn)
    (hsz : zwp = true ∨
      sz ≤ if (t.localSeqNo.add t.remoteWinLen).sge t.remoteLastSeq = true then
        (t.localSeqNo.add t.remoteWinLen).diff t.remoteLastSeq else 0) :
    queuedOk t.localSeqNo t.sentLen t.txBuffer t.remoteWinLen c t.remoteLastSeq
      (t.txBuffer.getAllocated t.flightSize sz) zwp ka fr := by
  have hc' : (c == .syn) = false := by simpa using hc
  unfold queuedOk flightSize
  simp only [hc', Bool.false_eq_true, ite_false, SeqNum.add_zero,
    RingBuffer.readAllocated_getAllocated, beq_self_eq_true]
  split
  · rfl
  rename_i hne
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hne
  have hend := getAllocated_end _ _ _ hne.2
  have hsize := RingBuffer.size_getAllocated t.txBuffer (t.remoteLastSeq.diff t.localSeqNo) sz
  have hpos := hne.2
  simp only [ByteArray.isEmpty, beq_eq_false_iff_ne, ne_eq] at hpos
  generalize (t.txBuffer.getAllocated (t.remoteLastSeq.diff t.localSeqNo) sz).size = n
    at hend hsize hpos ⊢
  simp only [SeqNum.diff] at hend hsize hsz ⊢
  simp only [hend, decide_true, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨(sle_iff_dist _ _).mpr (by omega), ?_⟩
  rcases hsz with hz | hsz
  · exact Or.inl (Or.inl hz)
  refine Or.inl (Or.inr ?_)
  -- SND.NXT is `d` past SND.UNA, and the window's limit from there is what
  -- is left of it.
  split at hsz
  · rename_i hge
    simp only [sge_eq, decide_eq_true_eq] at hge
    have hd := dist_lt t.localSeqNo t.remoteLastSeq
    have e := add_dist t.localSeqNo t.remoteLastSeq
    rw [← e, dist_add_add] at hge hsz
    apply decide_eq_true
    generalize dist t.localSeqNo t.remoteLastSeq = d at hge hsz hend hsize hd ⊢
    have hW := Nat.mod_le t.remoteWinLen (2 ^ 32)
    have hdm : d % 2 ^ 32 = d := Nat.mod_eq_of_lt hd
    rw [hdm] at hge hsz
    omega
  · omega

/-! ## What `prepare` sends -/

/-- Every segment `prepare` builds carries queued data, with at most 2³⁰
bytes queued. -/
theorem prepare_sendsQueuedData_of_len (s : Socket) (cx : Context) (hL : s.txBuffer.len ≤ 2 ^ 30) :
    ∀ sent, (s.prepare cx).2 = some sent → (s.prepare cx).1.sendsQueuedData sent := by
  replace hL : (s.runTimers cx.now).txBuffer.len ≤ 2 ^ 30 := by rwa [runTimers_txBuffer]
  generalize hr : s.prepare cx = r
  apply Id.of_run_eq_wp hr
  vcgen [prepare]
  all_goals ((try intro _ _); rename_i hsent; cases hsent)
  all_goals simp +zetaDelta only [ite_true, ite_false, Bool.false_eq_true, sendsQueuedData_mk]
  all_goals try with_reducible refine queuedOk_ack rfl ?_
  all_goals first
    | with_reducible exact queuedOk_empty
    -- `sentLen` does not read the flag `prepare` clears, but has to be unfolded.
    | ((with_reducible apply queuedOk_retx) <;> first | decide | exact Nat.min_le_right _ _)
    | (with_reducible have h := ‹(wantsFin _ && ByteArray.isEmpty _) = true›
       exact queuedOk_finProbe h)
    | (with_reducible apply queuedOk_data hL <;> first
        | decide
        | exact Or.inl rfl
        | exact Or.inr (Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)))
    | (with_reducible apply queuedOk_keepAlive
       have h := ‹isKeepAlive = true›
       simp +zetaDelta only [↓reduceIte, Bool.false_eq_true] at h
       with_reducible exact h)
/-- Every data segment `prepare` builds is the queued bytes at its sequence
number, inside the peer's window but for a zero-window probe and what a fast
retransmission sends again, for a transmit buffer of at most 2³⁰ bytes, as
`Stack.new` ensures, and well formed, so that what is queued fits it. -/
theorem prepare_sendsQueuedData {s p : Socket} {cx : Context} {sent : Sent}
    (hcap : s.txBuffer.capacity ≤ 2 ^ 30) (hbuf : s.buffersWellFormed)
    (h : s.prepare cx = (p, some sent)) : p.sendsQueuedData sent := by
  simp only [buffersWellFormed, Bool.and_eq_true] at hbuf
  have := s.prepare_sendsQueuedData_of_len cx
    (Nat.le_trans (RingBuffer.len_le_capacity hbuf.2) hcap) sent (by rw [h])
  rwa [h] at this

end Smollet.TCP.Socket
