import Smollet.TCP.Refinement.Ack

/-!
# The socket once a segment is taken

The engine and the spec take a segment in different orders. The engine changes
the state for the peer's FIN, then takes the ACK, then the text. The spec takes
the ACK, the text and then the FIN. The sockets in between are related to no TCB,
so `linked_next` relates the two only at the end, from the fields each phase
leaves.

`receive_eq` splits `receive` into what it does with the text and the ACK it may
send, as the spec sends that ACK in a step of its own.
-/

set_option experimental.vcgen true

namespace Smollet.TCP.Socket

open Smollet.Storage Smollet.Wire Std.WP
open Smollet.Spec (kept Steps Tcb)
open Std.Net (IPAddr)

variable {s tr u v : Socket} {t : Tcb} {cx : Context} {src dst : IPAddr} {repr : TcpRepr}
  {payload : ByteArray} {offset : Nat}

/-! ## The timer in TIME-WAIT -/

/-- `takeAck` sets the timer only for a third duplicate ACK. The peer's FIN is
none, and nor is an ACK that leaves nothing to send again. -/
theorem takeAck_timer (s : Socket) (cx : Context) (repr : TcpRepr) (n : Nat)
    (h : repr.control = .fin ∨ ∀ a, repr.ackNumber = some a → SeqNum.slt a s.remoteLastSeq = false) :
    (s.takeAck cx repr n).timer = s.timer := by
  have hk : ∀ a, s.currentAck repr = some a → repr.ackNumber = some a := by
    intro a ha
    simp only [currentAck, Option.filter_eq_some_iff] at ha
    exact ha.1
  generalize hr : s.takeAck cx repr n = r
  apply Id.of_run_eq_wp hr
  vcgen [takeAck] <;> simp_all +zetaDelta [currentAck_lastTs] <;> grind

/-- With nothing to send, `updateTimers` leaves the TIME-WAIT timer. -/
theorem updateTimers_timer_close (s : Socket) (cx : Context) (repr : TcpRepr) (n : Nat) (all : Bool)
    {e : Instant} (h : s.timer = .close e) (hq : s.txBuffer.len = 0) (hf : s.wantsFin = false) :
    (s.updateTimers cx repr n all).timer = .close e := by
  generalize hr : s.updateTimers cx repr n all = r
  apply Id.of_run_eq_wp hr
  vcgen [updateTimers] <;>
    simp_all +zetaDelta [RingBuffer.isEmpty, wantsFin, Timer.isZeroWindowProbe]

/-! ## The text -/

/-- `receive`, split into what it does with the text and the ACK it may send. -/
theorem receive_eq (u : Socket) (cx : Context) (src dst : IPAddr) (repr : TcpRepr)
    (payload : ByteArray) (offset : Nat) :
    ∃ v tm, v = { u with
        assembler := (u.receive cx src dst repr payload offset).1.assembler
        rxBuffer := (u.receive cx src dst repr payload offset).1.rxBuffer
        ackDelayTimer := tm } ∧
      (u.receive cx src dst repr payload offset = (v, none) ∨
        u.receive cx src dst repr payload offset = v.ackReply cx src dst repr) := by
  unfold receive
  split
  · exact ⟨_, u.ackDelayTimer, rfl, .inl rfl⟩
  split
  · exact ⟨_, u.ackDelayTimer, rfl, .inr rfl⟩
  dsimp only
  generalize (if _ != 0 then _ else _) = rx
  repeat' split
  all_goals first
    | exact ⟨_, _, rfl, .inl rfl⟩
    | exact ⟨_, _, rfl, .inr rfl⟩

/-- No more is queued than what is left of the window. -/
theorem queuedBy_le (hh : Held s) (hf : s.rxFinReceived = false)
    (hfit : payload.size = 0 ∨ offset + payload.size ≤ s.room) (hwf : s.assembler.wellFormed = true) :
    s.queuedBy payload offset ≤ s.room := by
  have hr := hh.2.resolve_left (by simp [hf])
  unfold queuedBy
  rcases hfit with h0 | hfit
  · rw [h0, Assembler.addThenRemoveFront_zero hwf]
    exact Nat.zero_le _
  · split
    · rename_i a' n hok
      have := Assembler.addThenRemoveFront_reach hok
      omega
    · exact Nat.zero_le _

/-- The text queued comes off the buffer's free space. -/
theorem receive_window (hwf : s.assembler.wellFormed = true)
    (hq : s.queuedBy payload offset ≤ s.rxBuffer.window) :
    (s.receive cx src dst repr payload offset).1.rxBuffer.window =
      s.rxBuffer.window - s.queuedBy payload offset := by
  by_cases hs : payload.size = 0
  · rw [receive_of_empty hs, queuedBy, hs, Assembler.addThenRemoveFront_zero hwf]
    rfl
  · cases h : s.assembler.addThenRemoveFront offset payload.size with
    | error e =>
      rw [receive_of_error hs h, queuedBy, h]
      rfl
    | ok r =>
      obtain ⟨a', n⟩ := r
      have hqn : s.queuedBy payload offset = n := by rw [queuedBy, h]
      rw [hqn] at hq ⊢
      rw [(receive_of_ok (cx := cx) (src := src) (dst := dst) (repr := repr) hs h).2.1]
      have hw := RingBuffer.window_writeUnallocated s.rxBuffer offset payload
      simp only [RingBuffer.window, RingBuffer.capacity_enqueueUnallocated,
        RingBuffer.len_enqueueUnallocated] at hw hq ⊢
      omega

/-! ## The relation, rebuilt -/

/-- The TCB with everything a segment changes read from `v`, but for when
TIME-WAIT began. -/
def tcbFrom (t : Tcb) (v : Socket) (x : Instant) : Tcb :=
  { withSendSide t v with
    state := v.state.toSpec, closeQueued := false
    rcvNxt := v.rcvNxt, rcvWnd := v.room, received := v.rxBuffer.contents.bytes
    held := v.heldOctets, timeWaitFrom := x }

/-- What a segment leaves alone. -/
structure SameConnection (s v : Socket) : Prop where
  tuple : v.tuple = s.tuple
  sndMax : v.sndMax = s.sndMax
  remoteMss : v.remoteMss = s.remoteMss
  remoteWinScale : v.remoteWinScale = s.remoteWinScale
  remoteWinShift : v.remoteWinShift = s.remoteWinShift

theorem synAcked_of (hs : s.synReceived = true) (h : s.state ≠ .synReceived) :
    s.synAcked = true := by
  cases hq : s.state <;> simp_all [synReceived, synAcked]

/-- The window scales are in force once our SYN has gone and the peer's has
come. -/
theorem Linked.shifts (h : Linked s t) (hs : s.synReceived = true)
    (hgone : s.state = .synReceived → s.sndMax ≠ s.localSeqNo) :
    t.sndShift = (s.remoteWinScale.getD 0).toNat ∧ t.rcvShift = s.remoteWinShift.toNat := by
  by_cases hsr : s.state = .synReceived
  · obtain ⟨h1, h2, h3⟩ := h.scalesOffered hsr
    cases hw : s.remoteWinScale with
    | none => simp [Tcb.sndShift, Tcb.rcvShift, h1, hw, h2 hw]
    | some w => simp [Tcb.sndShift, Tcb.rcvShift, h1, hw, h3 (by simp [hw]) (hgone hsr)]
  · exact h.scales hs (synAcked_of hs hsr)

/-- A socket in a synchronized state, on the connection `s` had, is related to
the TCB read from it. -/
theorem linked_next (h : Linked s t) (hs : s.synReceived = true) (htp : s.tuple.isSome = true)
    (hgone : s.state = .synReceived → s.sndMax ≠ s.localSeqNo) (hv : SameConnection s v)
    (hvs : v.synReceived = true) (hva : v.synAcked = true) (hcq : v.closeQueued = false)
    (hsend : SeqNum.sle v.localSeqNo v.remoteLastSeq = true ∧
      SeqNum.sle v.remoteLastSeq v.sndMax = true) {x : Instant}
    (ht : v.state = .timeWait → ∃ e, v.timer = .close e ∧ x + Spec.msl * 2 ≤ e) :
    Linked v (tcbFrom t v x) := by
  obtain ⟨hc, hl, hss⟩ := ne_of_synReceived hs
  obtain ⟨hc', hl', hss'⟩ := ne_of_synReceived hvs
  have hsr' : v.state ≠ .synReceived := by intro hq; simp [synAcked, hq] at hva
  have hep := h.endpoints hc
  obtain ⟨tp, htp⟩ := Option.isSome_iff_exists.mp htp
  exact {
    state := rfl
    closeQueued := fun _ => ⟨hcq.symm, by simp [hcq]⟩
    endpoints := fun _ => by
      simp only [hl, hl', ↓reduceIte, Socket.localSocket, hv.tuple, htp] at hep ⊢
      exact hep
    origin := fun hx => by simp [hl', hss', hsr'] at hx
    synAcked := fun _ _ => hva.symm
    iss := fun _ hx => by simp [hva] at hx
    sndUna := fun _ _ => rfl
    sndNxt := fun _ _ => ⟨(h.sndNxt hc hl).1.trans hv.sndMax.symm, .inl hva⟩
    sending := fun _ _ => hsend
    sndWnd := ⟨rfl, rfl, rfl⟩
    maxSndWnd := fun _ _ => rfl
    rcvNxt := fun _ _ => rfl
    rcvWnd := fun _ _ => (rcvWnd_eq hss').symm
    rcvWndListen := fun hx => absurd hx hl'
    received := rfl
    receivedEarly := fun hx => by simp [hl', hsr'] at hx
    held := fun _ => rfl
    sendQueue := fun _ => rfl
    sndMss := fun _ => by rw [hv.remoteMss]; exact h.sndMss hs
    scales := fun _ _ => by
      rw [hv.remoteWinScale, hv.remoteWinShift]; exact h.shifts hs hgone
    scaleOffered := fun hx => absurd hx hss'
    scalesOffered := fun hx => absurd hx hsr'
    timeWait := fun hx => by
      obtain ⟨e, he, hle⟩ := ht hx
      rw [he]; exact hle
    owed := by
      have : v.abortReset = [] := by simp only [abortReset]; split <;> simp [hc']
      simp [this] }

/-! ## A segment that is taken -/

/-- What `transition` leaves of the socket when it goes on: everything but the
state, the timer, RCV.NXT if it took the peer's FIN (`fin`), and in SYN-RECEIVED
what makes `takeAck` take the window. -/
structure Moved (s tr : Socket) (repr : TcpRepr) (fin : Bool) : Prop where
  same : SameConnection s tr
  localSeqNo : tr.localSeqNo = s.localSeqNo
  remoteLastSeq : tr.remoteLastSeq = s.remoteLastSeq
  txBuffer : tr.txBuffer = s.txBuffer
  remoteWinLen : tr.remoteWinLen = s.remoteWinLen
  maxSndWnd : tr.maxSndWnd = s.maxSndWnd
  rxBuffer : tr.rxBuffer = s.rxBuffer
  assembler : tr.assembler = s.assembler
  remoteLastAck : tr.remoteLastAck = s.remoteLastAck
  advertisedEdge : tr.advertisedEdge = s.advertisedEdge
  remoteSeqNo : tr.remoteSeqNo = s.remoteSeqNo.add (if fin then 1 else 0)
  closeQueued : tr.closeQueued = false
  synReceived : tr.synReceived = true
  synAcked : tr.synAcked = true
  window : if s.state = .synReceived then
      tr.sndWl1 = repr.seqNumber ∧ tr.sndWl2 = s.localSeqNo
    else tr.sndWl1 = s.sndWl1 ∧ tr.sndWl2 = s.sndWl2

/-- The socket once `takeAck` and the timers have run. -/
def acked (tr : Socket) (cx : Context) (repr : TcpRepr) (n : Nat) (all : Bool) : Socket :=
  (tr.takeAck cx repr n).updateTimers cx repr n all

/-- The socket once `receive` has taken the text, before any reply. -/
def delivered (u : Socket) (cx : Context) (src dst : IPAddr) (repr : TcpRepr)
    (payload : ByteArray) (offset : Nat) (tm : AckDelayTimer) : Socket :=
  { u with
    assembler := (u.receive cx src dst repr payload offset).1.assembler
    rxBuffer := (u.receive cx src dst repr payload offset).1.rxBuffer
    ackDelayTimer := tm }

/-- The bounds an ACK keeps on what is sent. -/
theorem acked_sending (hs : SeqNum.sle s.localSeqNo s.remoteLastSeq = true ∧
      SeqNum.sle s.remoteLastSeq s.sndMax = true)
    (hm : SeqNum.dist s.localSeqNo s.sndMax ≤ 2 ^ 30 + 1) {fin : Bool} (ht : Moved s tr repr fin)
    {a : SeqNum} (ha : repr.ackNumber = some a)
    (hb : SeqNum.dist s.localSeqNo a ≤ SeqNum.dist s.localSeqNo s.sndMax ∨
      2 ^ 31 < SeqNum.dist s.localSeqNo a) (n : Nat) (all : Bool) :
    SeqNum.sle (tr.acked cx repr n all).localSeqNo (tr.acked cx repr n all).remoteLastSeq = true ∧
      SeqNum.sle (tr.acked cx repr n all).remoteLastSeq s.sndMax = true := by
  obtain ⟨h1, h2⟩ := updateTimers_sending (s := tr.takeAck cx repr n) (cx := cx) (repr := repr) n all
  unfold acked
  rw [h1, h2]
  rcases hb with hb | hb
  · obtain ⟨h3, h4⟩ := takeAck_some tr cx repr n
      (currentAck_some ha (by rw [ht.localSeqNo]; omega))
    rw [h3, h4, ht.remoteLastSeq]
    have hda := SeqNum.dist_lt s.localSeqNo a
    have ea := SeqNum.add_dist s.localSeqNo a
    have hdr := SeqNum.dist_lt s.localSeqNo s.remoteLastSeq
    have er := SeqNum.add_dist s.localSeqNo s.remoteLastSeq
    have em := SeqNum.add_dist s.localSeqNo s.sndMax
    generalize SeqNum.dist s.localSeqNo a = d at *
    generalize SeqNum.dist s.localSeqNo s.remoteLastSeq = r at *
    generalize SeqNum.dist s.localSeqNo s.sndMax = m at *
    rw [← er, ← em] at hs
    rw [← ea, ← er, ← em]
    simp only [SeqNum.sle_iff_dist, SeqNum.dist_self_add, SeqNum.dist_add_add] at hs
    split <;> rename_i hlt <;>
      simp only [SeqNum.slt_iff_dist, SeqNum.sle_iff_dist, SeqNum.dist_add_add] at hlt ⊢ <;> omega
  · obtain ⟨h3, h4⟩ := takeAck_none tr cx repr n
      (currentAck_old ha (by rw [ht.localSeqNo]; omega))
    rw [h3, h4, ht.localSeqNo, ht.remoteLastSeq]
    exact hs

/-- Taking the ACK leaves the receive side as `transition` left it. -/
theorem acked_receiveSide {fin : Bool} (ht : Moved s tr repr fin) (n : Nat) (all : Bool) :
    (tr.acked cx repr n all).rxBuffer = s.rxBuffer ∧
      (tr.acked cx repr n all).assembler = s.assembler ∧
      (tr.acked cx repr n all).remoteWinShift = s.remoteWinShift ∧
      (tr.acked cx repr n all).remoteLastAck = s.remoteLastAck ∧
      (tr.acked cx repr n all).advertisedEdge = s.advertisedEdge ∧
      (tr.acked cx repr n all).remoteSeqNo = s.remoteSeqNo.add (if fin then 1 else 0) := by
  obtain ⟨h1, h2, h3⟩ := tr.takeAck_receiveFrame cx repr n
  obtain ⟨h4, h5, h6⟩ := (tr.takeAck cx repr n).updateTimers_receiveFrame cx repr n all
  unfold acked
  refine ⟨by simp [ht.rxBuffer], by simp [ht.assembler], by simp [ht.same.remoteWinShift], ?_, ?_,
    ?_⟩
  · rw [h4, h1, ht.remoteLastAck]
  · rw [h5, h2, ht.advertisedEdge]
  · rw [h6, h3, ht.remoteSeqNo]

theorem receive_remoteSeqNo (u : Socket) :
    (u.receive cx src dst repr payload offset).1.remoteSeqNo = u.remoteSeqNo := by
  obtain ⟨v, tm, hv, h | h⟩ := receive_eq u cx src dst repr payload offset
  · rw [h, hv]
  · rw [h, ackReply_fst, hv]

/-- What the window tests read is related. -/
theorem RelatedParts.windowLinked (h : RelatedParts s t) (hs : s.synReceived = true) :
    WindowLinked s t := by
  obtain ⟨hc, hl, hss⟩ := ne_of_synReceived hs
  have hro := h.roomOk
  refine ⟨h.rcvNxt hc hl, (h.rcvWnd hc hl).trans (rcvWnd_eq hss), hro.small, ?_, ?_⟩
  · rw [h.state]
    have := h.finMatches
    cases hq : s.state <;> simp_all [finMatchesState, State.toSpec, Spec.State.takesText]
  · rw [h.state]; cases s.state <;> rfl

/-- `delivered`'s receive side: RCV.NXT is past the text queued and the peer's
FIN, and the window's edge is where it was. -/
theorem delivered_room (h : RelatedParts s t) {fin : Bool} (ht : Moved s tr repr fin)
    (hfit : payload.size = 0 ∨ s.rxFinReceived = false ∧ offset + payload.size ≤ s.room)
    {n : Nat} {all : Bool} {tm : AckDelayTimer} :
    let v := (tr.acked cx repr n all).delivered cx src dst repr payload offset tm
    let q := s.queuedBy payload offset
    v.rcvNxt = s.rcvNxt.add (q + if fin then 1 else 0) ∧
      v.room = s.room - (q + if fin then 1 else 0) ∧ q ≤ s.room ∧ RoomOk v := by
  have hro := h.roomOk
  have hrs := h.receiveSequence
  have hwf : s.assembler.wellFormed = true := (invariants_iff.mp h.invariants).2.1
  have hheld : Held s := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h13, h14, -⟩ := invariants_iff.mp h.invariants
    exact ⟨(windowFitsScale_iff s).mp h13, (heldBeforeEdge_iff s).mp h14⟩
  have hq : s.queuedBy payload offset ≤ s.room := by
    rcases hfit with h0 | ⟨hf, h1⟩
    · rw [queuedBy, h0, Assembler.addThenRemoveFront_zero hwf]; exact Nat.zero_le _
    · exact queuedBy_le hheld hf (.inr h1) hwf
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := acked_receiveSide (cx := cx) ht n all
  generalize tr.acked cx repr n all = u at *
  have hqu : u.queuedBy payload offset = s.queuedBy payload offset := queuedBy_congr u2
  have hfu : u.assemblerFitsWindow = true := by
    have := h.assemblerFits
    simp only [assemblerFitsWindow, u1, u2] at this ⊢
    exact this
  have hfit' : payload.size = 0 ∨ offset + payload.size ≤ u.rxBuffer.window := by
    rw [u1]
    have := hro.window
    omega
  have hn1 := receive_rcvNxt (s := u) (cx := cx) (src := src) (dst := dst) (repr := repr)
    (by rw [u2]; exact hwf) hfu hfit'
  have hw1 := receive_window (s := u) (cx := cx) (src := src) (dst := dst) (repr := repr)
    (payload := payload) (offset := offset) (by rw [u2]; exact hwf)
    (by rw [hqu, u1]; have := hro.window; omega)
  have hvn : (u.delivered cx src dst repr payload offset tm).rcvNxt =
      s.rcvNxt.add (s.queuedBy payload offset + if fin then 1 else 0) := by
    have : (u.delivered cx src dst repr payload offset tm).rcvNxt =
        (u.receive cx src dst repr payload offset).1.rcvNxt := by
      simp only [rcvNxt, delivered, receive_remoteSeqNo]
    rw [this, hn1, hqu]
    simp only [rcvNxt, u1, u6, SeqNum.add_add]
    congr 1
    omega
  have h1 : (if fin then 1 else 0) ≤ 1 := by split <;> omega
  have hsm := hro.small
  have hroom := room_advance (t := u.delivered cx src dst repr payload offset tm) hrs u4 u5 hvn
    (by omega)
  refine ⟨hvn, hroom, hq, ?_, ?_, ?_, ?_⟩
  · rw [hroom]; omega
  · have : (u.delivered cx src dst repr payload offset tm).rxBuffer.window =
        s.rxBuffer.window - s.queuedBy payload offset := by
      rw [← hqu, ← u1]; exact hw1
    rw [hroom, this]
    have := hro.window
    omega
  · rw [hroom]
    have := hro.scale
    simp only [delivered, u3]
    omega
  · simp only [delivered, u3]; exact hro.shift

/-- The socket a segment leaves is related to the TCB read from it. -/
theorem delivered_linked (h : RelatedParts s t) (hs : s.synReceived = true)
    (hgone : s.state = .synReceived → s.sndMax ≠ s.localSeqNo)
    (hm : SeqNum.dist s.localSeqNo s.sndMax ≤ 2 ^ 30 + 1) {fin : Bool} (ht : Moved s tr repr fin)
    {a : SeqNum} (ha : repr.ackNumber = some a)
    (hb : SeqNum.dist s.localSeqNo a ≤ SeqNum.dist s.localSeqNo s.sndMax ∨
      2 ^ 31 < SeqNum.dist s.localSeqNo a) {n : Nat} {all : Bool} {tm : AckDelayTimer}
    {x : Instant} (hx : tr.state = .timeWait →
      ∃ e, (tr.acked cx repr n all).timer = .close e ∧ x + Spec.msl * 2 ≤ e) :
    let v := (tr.acked cx repr n all).delivered cx src dst repr payload offset tm
    v.state = tr.state ∧ v.synReceived = true ∧ v.synAcked = true ∧ Linked v (tcbFrom t v x) := by
  obtain ⟨hc, hl, -⟩ := ne_of_synReceived hs
  have hst : (tr.acked cx repr n all).state = tr.state := by simp [acked]
  have h1 : (tr.acked cx repr n all).synReceived = true := by
    simp only [synReceived, hst]; exact ht.synReceived
  have h2 : (tr.acked cx repr n all).synAcked = true := by
    simp only [Socket.synAcked, hst]; exact ht.synAcked
  have hsm : (tr.acked cx repr n all).sndMax = s.sndMax := by
    unfold acked
    rw [updateTimers_sndMax.1, takeAck_sndMax, ht.same.sndMax]
  have hsend := acked_sending (cx := cx) (h.sending hc hl) hm ht ha hb n all
  refine ⟨hst, h1, h2, linked_next
    (v := (tr.acked cx repr n all).delivered cx src dst repr payload offset tm)
    h.toLinked hs ?_ hgone ⟨?_, hsm, ?_, ?_, ?_⟩ h1 h2 ?_ ?_ ?_⟩
  · obtain ⟨tp, htp⟩ := h.tuple_isSome hc hl
    simp [htp]
  · simp [delivered, acked, ht.same.tuple]
  · simp [delivered, acked, ht.same.remoteMss]
  · simp [delivered, acked, ht.same.remoteWinScale]
  · simp [delivered, acked, ht.same.remoteWinShift]
  · simp only [delivered, acked]
    rw [(updateTimers_window _ cx repr n all).2.2.2, takeAck_closeQueued, ht.closeQueued]
  · rw [show ((tr.acked cx repr n all).delivered cx src dst repr payload offset tm).sndMax =
      s.sndMax from hsm]
    exact hsend
  · intro hq
    exact hx (hst ▸ hq)

/-- The spec allows the TCB read from the socket a segment leaves. `st` is the
state once the ACK is taken, and `x'` when TIME-WAIT then began. -/
theorem delivered_mem (h : RelatedParts s t) (hs : s.synReceived = true)
    (hasm : 0 < s.assembler.capacity) (hn : repr.payload.size ≤ 0xFFFF)
    (hrst : repr.control ≠ .rst) (hsyn : repr.control ≠ .syn)
    (hb : t.state = .synReceived → ∀ a, repr.ackNumber = some a → t.badSynAck a = false)
    (hacc : s.acceptsWindow repr = true) (hT : s.state ≠ .timeWait)
    (hoff : s.rxFinReceived = false → (t.trim (Spec.Seg.ofRepr repr)).off = offset ∧
      (t.trim (Spec.Seg.ofRepr repr)).text = payload.bytes)
    (hfit : payload.size = 0 ∨ s.rxFinReceived = false ∧ offset + payload.size ≤ s.room)
    {fin : Bool} (hfin : fin = true ↔
      repr.control = .fin ∧ s.finInOrder repr payload offset = true)
    (ht : Moved s tr repr fin) {n : Nat} {all : Bool} {tm : AckDelayTimer}
    {st : Spec.State} {x x' : Instant} (hst : st.takesText = !s.rxFinReceived)
    (hack : .more { withSendSide t (tr.acked cx repr n all) with state := st, timeWaitFrom := x' } ∈
      Tcb.checkAck kept cx.now (.ofRepr src dst repr) t)
    (hend : ∀ t' : Tcb, t'.state = st → t'.closeQueued = t.closeQueued → t'.timeWaitFrom = x' →
      Tcb.carryOutClose kept (if fin then t'.withFin cx.now else t') =
        { t' with
          state := tr.state.toSpec, closeQueued := false, timeWaitFrom := x
          rcvNxt := t'.rcvNxt.add (if fin then 1 else 0)
          rcvWnd := t'.rcvWnd - if fin then 1 else 0 }) :
    tcbFrom t ((tr.acked cx repr n all).delivered cx src dst repr payload offset tm) x ∈
      t.arriveOther kept cx.now (.ofRepr src dst repr) := by
  obtain ⟨hc, hl, hss⟩ := ne_of_synReceived hs
  obtain ⟨r1, r2, r3, -⟩ := delivered_room (cx := cx) (src := src) (dst := dst) h ht hfit (n := n)
    (all := all) (tm := tm)
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := acked_receiveSide (cx := cx) ht n all
  have hro := h.roomOk
  have hwf : s.assembler.wellFormed = true := (invariants_iff.mp h.invariants).2.1
  have hust : (tr.acked cx repr n all).state = tr.state := by simp [acked]
  have hWL := h.windowLinked hs
  generalize tr.acked cx repr n all = u at *
  have hqu : u.queuedBy payload offset = s.queuedBy payload offset := queuedBy_congr u2
  -- The trimmed segment, with a FIN just past the window counted.
  have htr : (t.trimmed kept (Spec.Seg.ofRepr repr)).off = (t.trim (Spec.Seg.ofRepr repr)).off ∧
      (t.trimmed kept (Spec.Seg.ofRepr repr)).text = (t.trim (Spec.Seg.ofRepr repr)).text ∧
      (t.trimmed kept (Spec.Seg.ofRepr repr)).finSeq =
        repr.seqNumber.add repr.payload.size := by
    unfold Tcb.trimmed
    split <;> simp [Tcb.trim, Spec.Seg.ofRepr, hsyn, ByteArray.toList_eq_bytes]
  -- The text.
  obtain ⟨t₂, ht₂⟩ : ∃ t₂ : Tcb, t₂ = { withSendSide t u with
      state := st, timeWaitFrom := x'
      received := (u.receive cx src dst repr payload offset).1.rxBuffer.contents.bytes
      held := (u.receive cx src dst repr payload offset).1.heldOctets
      rcvNxt := t.rcvNxt.add (s.queuedBy payload offset)
      rcvWnd := t.rcvWnd - s.queuedBy payload offset } := ⟨_, rfl⟩
  have hn₂ : t₂.rcvNxt = t.rcvNxt.add (s.queuedBy payload offset) := by rw [ht₂]
  have hs₂ : t₂.state = st := by rw [ht₂]
  have htext : .more t₂ ∈ Tcb.processText (t.trimmed kept (Spec.Seg.ofRepr repr))
          { withSendSide t u with state := st, timeWaitFrom := x' } := by
    rw [ht₂]
    have hrec : t.received = u.rxBuffer.contents.bytes := by rw [h.received, u1]
    have hheld : t.held = u.heldOctets := by
      rw [h.held hc]; simp only [heldOctets, u1, u2]
    cases hf : s.rxFinReceived with
    | false =>
      rw [hf] at hst
      obtain ⟨o1, o2⟩ := hoff hf
      have := receive_mem_processText (s := u) (cx := cx) (src := src) (dst := dst) (repr := repr)
        (t := { withSendSide t u with state := st, timeWaitFrom := x' })
        (tr := t.trimmed kept (Spec.Seg.ofRepr repr)) (payload := payload) (offset := offset)
        (by rw [u1]; exact h.rxWellFormed) (by rw [u2]; exact hwf)
        (by have := h.assemblerFits; simp only [assemblerFitsWindow, u1, u2] at this ⊢; exact this)
        (by rw [u2]; exact hasm) (by rw [u1]; have := hro.window; omega) hst hrec hheld
        (htr.1.trans o1) (htr.2.1.trans o2)
      rw [hqu] at this
      exact this
    | true =>
      rw [hf] at hst
      have h0 : payload.size = 0 := by simpa [hf] using hfit
      have hq0 : s.queuedBy payload offset = 0 := by
        rw [queuedBy, h0, Assembler.addThenRemoveFront_zero hwf]
      rw [receive_of_empty h0, hq0, SeqNum.add_zero, Nat.sub_zero, ← hrec, ← hheld]
      simp [Tcb.processText, hst, withSendSide]
  -- The FIN.
  have hfin' := Tcb.mem_arriveOther_taken (rs := kept) (now := cx.now)
    (p := .ofRepr src dst repr) (fin := fin) (fun hq a ha => hb hq a ha)
    (by simp [Spec.Packet.ofRepr, Spec.Seg.ofRepr, hrst])
    (by simp [Spec.Packet.ofRepr, Spec.Seg.ofRepr, hsyn])
    (checkSeq_accepted hWL hT hsyn hrst hn hacc) hack htext (by
      have hord : s.finInOrder repr payload offset = true ↔ s.rxFinReceived = false ∧
          repr.seqNumber.add repr.payload.size = s.rcvNxt.add (s.queuedBy payload offset) := by
        rw [finInOrder_eq, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true']
      have hnxt := h.rcvNxt hc hl
      cases fin with
      | true =>
        obtain ⟨hcf, ho⟩ := hfin.mp rfl
        obtain ⟨hR, hseq⟩ := hord.mp ho
        refine ⟨?_, ?_, by rw [hs₂, hst, hR]; rfl⟩
        · have hd : SeqNum.dist s.rcvNxt (repr.seqNumber.add repr.payload.size) =
              s.queuedBy payload offset := by
            have := hro.small
            rw [hseq, SeqNum.dist_self_add]; omega
          by_cases hq : s.queuedBy payload offset = s.room
          · have : t.finJustPast (Spec.Seg.ofRepr repr) = true := by
              rw [finJustPast_iff hWL hsyn]
              refine ⟨hcf, hR, ?_⟩
              rw [← hq, ← hd]
              conv => rhs; rw [← SeqNum.add_dist s.rcvNxt repr.seqNumber, SeqNum.add_add,
                SeqNum.dist_self_add]
            have hk : kept.contains .finPastWindow = true := by decide
            simp only [Tcb.trimmed, Spec.Packet.ofRepr, this, hk, Bool.and_self, ↓reduceIte]
          · have hin : t.inWindow (repr.seqNumber.add repr.payload.size) = true := by
              have h0 : t.rcvWnd = s.room := hWL.size
              rw [Tcb.inWindow_iff (by omega) (by rw [h0]; exact hro.small), hnxt, hd, h0]
              simp only [decide_eq_true_eq]; omega
            have hE : (t.trim (Spec.Seg.ofRepr repr)).fin = true := by
              simp [Tcb.trim, Spec.Seg.ofRepr, hcf, ByteArray.toList_eq_bytes, hin]
            change (t.trimmed kept (Spec.Seg.ofRepr repr)).fin = true
            unfold Tcb.trimmed
            split
            · rfl
            · exact hE
        · exact htr.2.2.trans (hseq.trans (by rw [hn₂, hnxt]))
      | false =>
        by_cases hcf : repr.control = .fin
        · right
          cases hR : s.rxFinReceived with
          | true => right; rw [hs₂, hst, hR]; rfl
          | false =>
            left
            intro hx
            have := hfin.mpr ⟨hcf, hord.mpr ⟨hR, htr.2.2.symm.trans (hx.trans (by rw [hn₂, hnxt]))⟩⟩
            cases this
        · left
          have h1 : (Spec.Seg.ofRepr repr).fin = false := by simp [Spec.Seg.ofRepr, hcf]
          simp [Tcb.trimmed, Spec.Packet.ofRepr, Tcb.finJustPast, h1, Tcb.trim])
  rw [hend t₂ hs₂ (by rw [ht₂]; rfl) (by rw [ht₂])] at hfin'
  rw [ht₂] at hfin'
  refine Eq.mp (congrArg (· ∈ _) ?_) hfin'
  have hvst : (u.delivered cx src dst repr payload offset tm).state = tr.state := hust
  simp only [tcbFrom, r1, r2, hvst, h.rcvNxt hc hl, hWL.size, SeqNum.add_add, Nat.sub_sub]
  rfl

end Smollet.TCP.Socket
