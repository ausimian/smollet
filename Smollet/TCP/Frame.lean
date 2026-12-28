import Smollet.TCP.Step
import Smollet.Storage.RingBufferWellFormed

/-!
# What each phase changes

Lemmas saying which fields of a socket the phases of `process`
(`takeAck`, `updateTimers`, `receive`) and `afterSend` leave alone, and
what they do to the rest. The invariant proofs take `process` and
`dispatch` apart with `vcgen` but leave these phases whole, using the
lemmas here instead.
-/

set_option experimental.vcgen true

namespace Smollet.TCP.Socket

open Smollet.Storage Smollet.Wire Std.WP
open Std.Net (IPAddr)

variable (s : Socket) (cx : Context) (repr : TcpRepr) (src dst : IPAddr)

/-! ## Projections through `if` -/

theorem fst_ite {α β : Type} (c : Prop) [Decidable c] (a b : α × β) :
    (if c then a else b).1 = if c then a.1 else b.1 := by split <;> rfl

theorem rxBuffer_ite (c : Prop) [Decidable c] (a b : Socket) :
    (if c then a else b).rxBuffer = if c then a.rxBuffer else b.rxBuffer := by split <;> rfl

theorem txBuffer_ite (c : Prop) [Decidable c] (a b : Socket) :
    (if c then a else b).txBuffer = if c then a.txBuffer else b.txBuffer := by split <;> rfl

theorem remoteWinShift_ite (c : Prop) [Decidable c] (a b : Socket) :
    (if c then a else b).remoteWinShift = if c then a.remoteWinShift else b.remoteWinShift := by
  split <;> rfl

theorem remoteWinScale_ite (c : Prop) [Decidable c] (a b : Socket) :
    (if c then a else b).remoteWinScale = if c then a.remoteWinScale else b.remoteWinScale := by
  split <;> rfl

theorem remoteMss_ite (c : Prop) [Decidable c] (a b : Socket) :
    (if c then a else b).remoteMss = if c then a.remoteMss else b.remoteMss := by
  split <;> rfl

theorem state_ite (c : Prop) [Decidable c] (a b : Socket) :
    (if c then a else b).state = if c then a.state else b.state := by split <;> rfl

theorem tuple_ite (c : Prop) [Decidable c] (a b : Socket) :
    (if c then a else b).tuple = if c then a.tuple else b.tuple := by split <;> rfl

theorem rxFinReceived_ite (c : Prop) [Decidable c] (a b : Socket) :
    (if c then a else b).rxFinReceived = if c then a.rxFinReceived else b.rxFinReceived := by
  split <;> rfl

theorem listenEndpoint_ite (c : Prop) [Decidable c] (a b : Socket) :
    (if c then a else b).listenEndpoint = if c then a.listenEndpoint else b.listenEndpoint := by
  split <;> rfl

/-! ## Leaving SYN-RECEIVED -/

@[simp] theorem leaveSynReceived_rxBuffer : s.leaveSynReceived.rxBuffer = s.rxBuffer := by
  unfold leaveSynReceived; split <;> rfl

@[simp] theorem leaveSynReceived_txBuffer : s.leaveSynReceived.txBuffer = s.txBuffer := by
  unfold leaveSynReceived; split <;> rfl

@[simp] theorem leaveSynReceived_assembler : s.leaveSynReceived.assembler = s.assembler := by
  unfold leaveSynReceived; split <;> rfl

@[simp] theorem leaveSynReceived_remoteMss : s.leaveSynReceived.remoteMss = s.remoteMss := by
  unfold leaveSynReceived; split <;> rfl

@[simp] theorem leaveSynReceived_remoteWinShift :
    s.leaveSynReceived.remoteWinShift = s.remoteWinShift := by
  unfold leaveSynReceived; split <;> rfl

@[simp] theorem leaveSynReceived_remoteWinScale :
    s.leaveSynReceived.remoteWinScale = s.remoteWinScale := by
  unfold leaveSynReceived; split <;> rfl

@[simp] theorem leaveSynReceived_remoteSeqNo : s.leaveSynReceived.remoteSeqNo = s.remoteSeqNo := by
  unfold leaveSynReceived; split <;> rfl

@[simp] theorem leaveSynReceived_remoteLastAck :
    s.leaveSynReceived.remoteLastAck = s.remoteLastAck := by
  unfold leaveSynReceived; split <;> rfl

@[simp] theorem leaveSynReceived_advertisedEdge :
    s.leaveSynReceived.advertisedEdge = s.advertisedEdge := by
  unfold leaveSynReceived; split <;> rfl

@[simp] theorem leaveSynReceived_rxFinReceived :
    s.leaveSynReceived.rxFinReceived = s.rxFinReceived := by
  unfold leaveSynReceived; split <;> rfl

@[simp] theorem leaveSynReceived_tuple : s.leaveSynReceived.tuple = none := by
  unfold leaveSynReceived; split <;> rfl

theorem leaveSynReceived_state_ne : s.leaveSynReceived.state ≠ .synSent := by
  unfold leaveSynReceived; split <;> simp

/-! ## Replies -/

theorem ackReply_fst :
    (s.ackReply cx src dst repr).1 =
      { s with remoteLastAck := some (s.remoteSeqNo.add s.rxBuffer.len),
               remoteLastWin := s.scaledWindow,
               advertisedEdge := s.edgeAfter (s.remoteSeqNo.add s.rxBuffer.len)
                 (s.scaledWindow.toNat <<< s.remoteWinShift.toNat) } := rfl

theorem challengeAckReply_fst :
    (s.challengeAckReply cx src dst repr).1 =
      if cx.now < s.challengeAckTimer then s
      else ({ s with challengeAckTimer := cx.now + Duration.ofMillis 1000 }.ackReply
        cx src dst repr).1 := by
  unfold challengeAckReply
  split <;> rfl

/-! ## The peer's SYN options -/

theorem takeMss_frame :
    (s.takeMss repr).rxBuffer = s.rxBuffer ∧ (s.takeMss repr).txBuffer = s.txBuffer ∧
      (s.takeMss repr).remoteWinShift = s.remoteWinShift ∧
      (s.takeMss repr).remoteWinScale = s.remoteWinScale ∧
      (s.takeMss repr).remoteMss =
        (match repr.maxSegSize with
         | some m => if m == 0 then defaultMss else max m.toNat minRemoteMss
         | none => defaultMss) := by
  unfold takeMss
  split <;> (try split) <;> simp_all

@[simp] theorem takeMss_rxBuffer : (s.takeMss repr).rxBuffer = s.rxBuffer :=
  (s.takeMss_frame repr).1

@[simp] theorem takeMss_txBuffer : (s.takeMss repr).txBuffer = s.txBuffer :=
  (s.takeMss_frame repr).2.1

@[simp] theorem takeMss_remoteWinShift : (s.takeMss repr).remoteWinShift = s.remoteWinShift :=
  (s.takeMss_frame repr).2.2.1

@[simp] theorem takeMss_remoteWinScale : (s.takeMss repr).remoteWinScale = s.remoteWinScale :=
  (s.takeMss_frame repr).2.2.2.1

theorem takeMss_remoteMss :
    (s.takeMss repr).remoteMss =
      (match repr.maxSegSize with
       | some m => if m == 0 then defaultMss else max m.toNat minRemoteMss
       | none => defaultMss) :=
  (s.takeMss_frame repr).2.2.2.2

/-! ## `takeAck` -/

theorem takeAck_frame (n : Nat) :
    (s.takeAck cx repr n).rxBuffer = s.rxBuffer ∧
      (s.takeAck cx repr n).remoteWinShift = s.remoteWinShift ∧
      (s.takeAck cx repr n).remoteWinScale = s.remoteWinScale ∧
      (s.takeAck cx repr n).remoteMss = s.remoteMss ∧
      (s.takeAck cx repr n).txBuffer =
        (if n > 0 then s.txBuffer.dequeueAllocated n else s.txBuffer) := by
  generalize h : s.takeAck cx repr n = r'
  apply Id.of_run_eq_wp h
  vcgen [takeAck] <;> simp_all +zetaDelta

@[simp] theorem takeAck_rxBuffer (n : Nat) : (s.takeAck cx repr n).rxBuffer = s.rxBuffer :=
  (s.takeAck_frame cx repr n).1

@[simp] theorem takeAck_remoteWinShift (n : Nat) :
    (s.takeAck cx repr n).remoteWinShift = s.remoteWinShift :=
  (s.takeAck_frame cx repr n).2.1

@[simp] theorem takeAck_remoteWinScale (n : Nat) :
    (s.takeAck cx repr n).remoteWinScale = s.remoteWinScale :=
  (s.takeAck_frame cx repr n).2.2.1

@[simp] theorem takeAck_remoteMss (n : Nat) : (s.takeAck cx repr n).remoteMss = s.remoteMss :=
  (s.takeAck_frame cx repr n).2.2.2.1

@[simp] theorem takeAck_txBuffer (n : Nat) :
    (s.takeAck cx repr n).txBuffer =
      (if n > 0 then s.txBuffer.dequeueAllocated n else s.txBuffer) :=
  (s.takeAck_frame cx repr n).2.2.2.2

/-! ## `updateTimers` -/

theorem updateTimers_frame (n : Nat) (all : Bool) :
    (s.updateTimers cx repr n all).rxBuffer = s.rxBuffer ∧
      (s.updateTimers cx repr n all).txBuffer = s.txBuffer ∧
      (s.updateTimers cx repr n all).remoteWinShift = s.remoteWinShift ∧
      (s.updateTimers cx repr n all).remoteWinScale = s.remoteWinScale ∧
      (s.updateTimers cx repr n all).remoteMss = s.remoteMss := by
  generalize h : s.updateTimers cx repr n all = r'
  apply Id.of_run_eq_wp h
  vcgen [updateTimers] <;> simp_all +zetaDelta

@[simp] theorem updateTimers_rxBuffer (n : Nat) (all : Bool) :
    (s.updateTimers cx repr n all).rxBuffer = s.rxBuffer :=
  (s.updateTimers_frame cx repr n all).1

@[simp] theorem updateTimers_txBuffer (n : Nat) (all : Bool) :
    (s.updateTimers cx repr n all).txBuffer = s.txBuffer :=
  (s.updateTimers_frame cx repr n all).2.1

@[simp] theorem updateTimers_remoteWinShift (n : Nat) (all : Bool) :
    (s.updateTimers cx repr n all).remoteWinShift = s.remoteWinShift :=
  (s.updateTimers_frame cx repr n all).2.2.1

@[simp] theorem updateTimers_remoteWinScale (n : Nat) (all : Bool) :
    (s.updateTimers cx repr n all).remoteWinScale = s.remoteWinScale :=
  (s.updateTimers_frame cx repr n all).2.2.2.1

@[simp] theorem updateTimers_remoteMss (n : Nat) (all : Bool) :
    (s.updateTimers cx repr n all).remoteMss = s.remoteMss :=
  (s.updateTimers_frame cx repr n all).2.2.2.2

/-! ## `receive` -/

theorem receive_frame (payload : ByteArray) (offset : Nat) :
    (s.receive cx src dst repr payload offset).1.txBuffer = s.txBuffer ∧
      (s.receive cx src dst repr payload offset).1.remoteWinShift = s.remoteWinShift ∧
      (s.receive cx src dst repr payload offset).1.remoteWinScale = s.remoteWinScale ∧
      (s.receive cx src dst repr payload offset).1.remoteMss = s.remoteMss ∧
      (s.receive cx src dst repr payload offset).1.rxBuffer.capacity = s.rxBuffer.capacity ∧
      (s.rxBuffer.wellFormed →
        (s.receive cx src dst repr payload offset).1.rxBuffer.wellFormed) := by
  simp only [receive]
  split
  · simp
  · split
    · simp [ackReply]
    · rename_i assembler contigLen _
      have hw := RingBuffer.wellFormed_writeUnallocated (b := s.rxBuffer) (offset := offset)
        (data := payload)
      repeat' split
      all_goals simp_all [ackReply, RingBuffer.wellFormed_enqueueUnallocated]

@[simp] theorem receive_txBuffer (payload : ByteArray) (offset : Nat) :
    (s.receive cx src dst repr payload offset).1.txBuffer = s.txBuffer :=
  (s.receive_frame cx repr src dst payload offset).1

@[simp] theorem receive_remoteWinShift (payload : ByteArray) (offset : Nat) :
    (s.receive cx src dst repr payload offset).1.remoteWinShift = s.remoteWinShift :=
  (s.receive_frame cx repr src dst payload offset).2.1

@[simp] theorem receive_remoteWinScale (payload : ByteArray) (offset : Nat) :
    (s.receive cx src dst repr payload offset).1.remoteWinScale = s.remoteWinScale :=
  (s.receive_frame cx repr src dst payload offset).2.2.1

@[simp] theorem receive_remoteMss (payload : ByteArray) (offset : Nat) :
    (s.receive cx src dst repr payload offset).1.remoteMss = s.remoteMss :=
  (s.receive_frame cx repr src dst payload offset).2.2.2.1

@[simp] theorem receive_rxBuffer_capacity (payload : ByteArray) (offset : Nat) :
    (s.receive cx src dst repr payload offset).1.rxBuffer.capacity = s.rxBuffer.capacity :=
  (s.receive_frame cx repr src dst payload offset).2.2.2.2.1

theorem receive_rxBuffer_wellFormed {payload : ByteArray} {offset : Nat}
    (h : s.rxBuffer.wellFormed) :
    (s.receive cx src dst repr payload offset).1.rxBuffer.wellFormed :=
  (s.receive_frame cx repr src dst payload offset).2.2.2.2.2 h

/-! ## `runTimers` -/

theorem runTimers_frame (now : Instant) :
    (s.runTimers now).rxBuffer = s.rxBuffer ∧ (s.runTimers now).txBuffer = s.txBuffer ∧
      (s.runTimers now).assembler = s.assembler ∧ (s.runTimers now).tuple = s.tuple ∧
      (s.runTimers now).listenEndpoint = s.listenEndpoint ∧
      (s.runTimers now).rxFinReceived = s.rxFinReceived ∧
      (s.runTimers now).remoteWinShift = s.remoteWinShift ∧
      (s.runTimers now).remoteWinScale = s.remoteWinScale ∧
      (s.runTimers now).remoteMss = s.remoteMss ∧
      (s.runTimers now).localSeqNo = s.localSeqNo ∧
      (s.runTimers now).remoteSeqNo = s.remoteSeqNo ∧
      (s.runTimers now).remoteLastAck = s.remoteLastAck ∧
      (s.runTimers now).advertisedEdge = s.advertisedEdge ∧
      ((s.runTimers now).state = s.state ∨ (s.runTimers now).state = .closed) ∧
      ((s.runTimers now).remoteLastSeq = s.remoteLastSeq ∨
        (s.runTimers now).remoteLastSeq = s.localSeqNo) := by
  unfold runTimers
  simp only [Id.run, pure]
  repeat' split
  all_goals simp_all

section
variable {s}

@[simp] theorem runTimers_rxBuffer {now : Instant} : (s.runTimers now).rxBuffer = s.rxBuffer :=
  (s.runTimers_frame now).1
@[simp] theorem runTimers_txBuffer {now : Instant} : (s.runTimers now).txBuffer = s.txBuffer :=
  (s.runTimers_frame now).2.1
@[simp] theorem runTimers_assembler {now : Instant} :
    (s.runTimers now).assembler = s.assembler := (s.runTimers_frame now).2.2.1
@[simp] theorem runTimers_tuple {now : Instant} : (s.runTimers now).tuple = s.tuple :=
  (s.runTimers_frame now).2.2.2.1
@[simp] theorem runTimers_listenEndpoint {now : Instant} :
    (s.runTimers now).listenEndpoint = s.listenEndpoint := (s.runTimers_frame now).2.2.2.2.1
@[simp] theorem runTimers_rxFinReceived {now : Instant} :
    (s.runTimers now).rxFinReceived = s.rxFinReceived := (s.runTimers_frame now).2.2.2.2.2.1
@[simp] theorem runTimers_remoteWinShift {now : Instant} :
    (s.runTimers now).remoteWinShift = s.remoteWinShift :=
  (s.runTimers_frame now).2.2.2.2.2.2.1
@[simp] theorem runTimers_remoteWinScale {now : Instant} :
    (s.runTimers now).remoteWinScale = s.remoteWinScale :=
  (s.runTimers_frame now).2.2.2.2.2.2.2.1
@[simp] theorem runTimers_remoteMss {now : Instant} :
    (s.runTimers now).remoteMss = s.remoteMss := (s.runTimers_frame now).2.2.2.2.2.2.2.2.1
@[simp] theorem runTimers_localSeqNo {now : Instant} :
    (s.runTimers now).localSeqNo = s.localSeqNo := (s.runTimers_frame now).2.2.2.2.2.2.2.2.2.1
@[simp] theorem runTimers_remoteSeqNo {now : Instant} :
    (s.runTimers now).remoteSeqNo = s.remoteSeqNo :=
  (s.runTimers_frame now).2.2.2.2.2.2.2.2.2.2.1
@[simp] theorem runTimers_remoteLastAck {now : Instant} :
    (s.runTimers now).remoteLastAck = s.remoteLastAck :=
  (s.runTimers_frame now).2.2.2.2.2.2.2.2.2.2.2.1
@[simp] theorem runTimers_advertisedEdge {now : Instant} :
    (s.runTimers now).advertisedEdge = s.advertisedEdge :=
  (s.runTimers_frame now).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem runTimers_state (now : Instant) :
    (s.runTimers now).state = s.state ∨ (s.runTimers now).state = .closed :=
  (s.runTimers_frame now).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem runTimers_remoteLastSeq (now : Instant) :
    (s.runTimers now).remoteLastSeq = s.remoteLastSeq ∨
      (s.runTimers now).remoteLastSeq = s.localSeqNo :=
  (s.runTimers_frame now).2.2.2.2.2.2.2.2.2.2.2.2.2.2

end

/-! ## `afterSend` -/

theorem afterSend_frame (sent : Sent) :
    (s.afterSend cx sent).rxBuffer = s.rxBuffer ∧ (s.afterSend cx sent).txBuffer = s.txBuffer ∧
      (s.afterSend cx sent).remoteWinShift = s.remoteWinShift ∧
      (s.afterSend cx sent).remoteWinScale = s.remoteWinScale ∧
      (s.afterSend cx sent).remoteMss = s.remoteMss := by
  generalize h : s.afterSend cx sent = r'
  apply Id.of_run_eq_wp h
  vcgen [afterSend] <;> simp_all +zetaDelta

@[simp] theorem afterSend_rxBuffer (sent : Sent) : (s.afterSend cx sent).rxBuffer = s.rxBuffer :=
  (s.afterSend_frame cx sent).1

@[simp] theorem afterSend_txBuffer (sent : Sent) : (s.afterSend cx sent).txBuffer = s.txBuffer :=
  (s.afterSend_frame cx sent).2.1

@[simp] theorem afterSend_remoteWinShift (sent : Sent) :
    (s.afterSend cx sent).remoteWinShift = s.remoteWinShift :=
  (s.afterSend_frame cx sent).2.2.1

@[simp] theorem afterSend_remoteWinScale (sent : Sent) :
    (s.afterSend cx sent).remoteWinScale = s.remoteWinScale :=
  (s.afterSend_frame cx sent).2.2.2.1

@[simp] theorem afterSend_remoteMss (sent : Sent) :
    (s.afterSend cx sent).remoteMss = s.remoteMss :=
  (s.afterSend_frame cx sent).2.2.2.2

/-! ## The connection's state, peer and endpoint

Of the phases, only `afterSend` changes any of these: it forgets the peer
after an abort's RST. -/

theorem takeMss_connection :
    (s.takeMss repr).state = s.state ∧ (s.takeMss repr).tuple = s.tuple ∧
      (s.takeMss repr).rxFinReceived = s.rxFinReceived ∧
      (s.takeMss repr).listenEndpoint = s.listenEndpoint := by
  unfold takeMss
  split <;> (try split) <;> simp_all

theorem takeAck_connection (n : Nat) :
    (s.takeAck cx repr n).state = s.state ∧ (s.takeAck cx repr n).tuple = s.tuple ∧
      (s.takeAck cx repr n).rxFinReceived = s.rxFinReceived ∧
      (s.takeAck cx repr n).listenEndpoint = s.listenEndpoint := by
  generalize h : s.takeAck cx repr n = r'
  apply Id.of_run_eq_wp h
  vcgen [takeAck] <;> simp_all +zetaDelta

theorem updateTimers_connection (n : Nat) (all : Bool) :
    (s.updateTimers cx repr n all).state = s.state ∧
      (s.updateTimers cx repr n all).tuple = s.tuple ∧
      (s.updateTimers cx repr n all).rxFinReceived = s.rxFinReceived ∧
      (s.updateTimers cx repr n all).listenEndpoint = s.listenEndpoint := by
  generalize h : s.updateTimers cx repr n all = r'
  apply Id.of_run_eq_wp h
  vcgen [updateTimers] <;> simp_all +zetaDelta

theorem receive_connection (payload : ByteArray) (offset : Nat) :
    (s.receive cx src dst repr payload offset).1.state = s.state ∧
      (s.receive cx src dst repr payload offset).1.tuple = s.tuple ∧
      (s.receive cx src dst repr payload offset).1.rxFinReceived = s.rxFinReceived ∧
      (s.receive cx src dst repr payload offset).1.listenEndpoint = s.listenEndpoint := by
  simp only [receive]
  repeat' split
  all_goals simp_all [ackReply]

theorem afterSend_connection (sent : Sent) :
    (s.afterSend cx sent).state = s.state ∧
      (s.afterSend cx sent).rxFinReceived = s.rxFinReceived ∧
      (s.afterSend cx sent).listenEndpoint = s.listenEndpoint ∧
      (s.state ≠ .closed → (s.afterSend cx sent).tuple = s.tuple) := by
  generalize h : s.afterSend cx sent = r'
  apply Id.of_run_eq_wp h
  vcgen [afterSend] <;> simp_all +zetaDelta

section
variable {s cx repr src dst}

@[simp] theorem takeMss_state : (s.takeMss repr).state = s.state := (s.takeMss_connection repr).1
@[simp] theorem takeMss_tuple : (s.takeMss repr).tuple = s.tuple := (s.takeMss_connection repr).2.1
@[simp] theorem takeMss_rxFinReceived : (s.takeMss repr).rxFinReceived = s.rxFinReceived :=
  (s.takeMss_connection repr).2.2.1
@[simp] theorem takeMss_listenEndpoint : (s.takeMss repr).listenEndpoint = s.listenEndpoint :=
  (s.takeMss_connection repr).2.2.2

@[simp] theorem takeAck_state {n : Nat} : (s.takeAck cx repr n).state = s.state :=
  (s.takeAck_connection cx repr n).1
@[simp] theorem takeAck_tuple {n : Nat} : (s.takeAck cx repr n).tuple = s.tuple :=
  (s.takeAck_connection cx repr n).2.1
@[simp] theorem takeAck_rxFinReceived {n : Nat} :
    (s.takeAck cx repr n).rxFinReceived = s.rxFinReceived :=
  (s.takeAck_connection cx repr n).2.2.1
@[simp] theorem takeAck_listenEndpoint {n : Nat} :
    (s.takeAck cx repr n).listenEndpoint = s.listenEndpoint :=
  (s.takeAck_connection cx repr n).2.2.2

@[simp] theorem updateTimers_state {n : Nat} {all : Bool} :
    (s.updateTimers cx repr n all).state = s.state :=
  (s.updateTimers_connection cx repr n all).1
@[simp] theorem updateTimers_tuple {n : Nat} {all : Bool} :
    (s.updateTimers cx repr n all).tuple = s.tuple :=
  (s.updateTimers_connection cx repr n all).2.1
@[simp] theorem updateTimers_rxFinReceived {n : Nat} {all : Bool} :
    (s.updateTimers cx repr n all).rxFinReceived = s.rxFinReceived :=
  (s.updateTimers_connection cx repr n all).2.2.1
@[simp] theorem updateTimers_listenEndpoint {n : Nat} {all : Bool} :
    (s.updateTimers cx repr n all).listenEndpoint = s.listenEndpoint :=
  (s.updateTimers_connection cx repr n all).2.2.2

@[simp] theorem receive_state {payload : ByteArray} {offset : Nat} :
    (s.receive cx src dst repr payload offset).1.state = s.state :=
  (s.receive_connection cx repr src dst payload offset).1
@[simp] theorem receive_tuple {payload : ByteArray} {offset : Nat} :
    (s.receive cx src dst repr payload offset).1.tuple = s.tuple :=
  (s.receive_connection cx repr src dst payload offset).2.1
@[simp] theorem receive_rxFinReceived {payload : ByteArray} {offset : Nat} :
    (s.receive cx src dst repr payload offset).1.rxFinReceived = s.rxFinReceived :=
  (s.receive_connection cx repr src dst payload offset).2.2.1
@[simp] theorem receive_listenEndpoint {payload : ByteArray} {offset : Nat} :
    (s.receive cx src dst repr payload offset).1.listenEndpoint = s.listenEndpoint :=
  (s.receive_connection cx repr src dst payload offset).2.2.2

@[simp] theorem afterSend_state {sent : Sent} : (s.afterSend cx sent).state = s.state :=
  (s.afterSend_connection cx sent).1
@[simp] theorem afterSend_rxFinReceived {sent : Sent} :
    (s.afterSend cx sent).rxFinReceived = s.rxFinReceived :=
  (s.afterSend_connection cx sent).2.1
@[simp] theorem afterSend_listenEndpoint {sent : Sent} :
    (s.afterSend cx sent).listenEndpoint = s.listenEndpoint :=
  (s.afterSend_connection cx sent).2.2.1
theorem afterSend_tuple {sent : Sent} (h : s.state ≠ .closed) :
    (s.afterSend cx sent).tuple = s.tuple :=
  (s.afterSend_connection cx sent).2.2.2 h

end

/-! ## The assembler

Of the phases, only `receive` changes it. -/

theorem assembler_ite (c : Prop) [Decidable c] (a b : Socket) :
    (if c then a else b).assembler = if c then a.assembler else b.assembler := by split <;> rfl

section
variable {s cx repr}

@[simp] theorem takeMss_assembler : (s.takeMss repr).assembler = s.assembler := by
  unfold takeMss
  split <;> (try split) <;> rfl

@[simp] theorem takeAck_assembler {n : Nat} : (s.takeAck cx repr n).assembler = s.assembler := by
  generalize h : s.takeAck cx repr n = r'
  apply Id.of_run_eq_wp h
  vcgen [takeAck] <;> simp_all +zetaDelta

@[simp] theorem updateTimers_assembler {n : Nat} {all : Bool} :
    (s.updateTimers cx repr n all).assembler = s.assembler := by
  generalize h : s.updateTimers cx repr n all = r'
  apply Id.of_run_eq_wp h
  vcgen [updateTimers] <;> simp_all +zetaDelta

@[simp] theorem afterSend_assembler {sent : Sent} :
    (s.afterSend cx sent).assembler = s.assembler := by
  generalize h : s.afterSend cx sent = r'
  apply Id.of_run_eq_wp h
  vcgen [afterSend] <;> simp_all +zetaDelta

end

/-! ## The highest sequence number sent, and the largest window taken

Of the phases, `takeAck` raises MAX.SND.WND, and only `afterSend` raises
SND.NXT (`sndMax`). -/

section
variable {s cx repr src dst}

theorem takeMss_sndMax : (s.takeMss repr).sndMax = s.sndMax ∧
    (s.takeMss repr).localSeqNo = s.localSeqNo ∧ (s.takeMss repr).maxSndWnd = s.maxSndWnd := by
  unfold takeMss
  split <;> (try split) <;> exact ⟨rfl, rfl, rfl⟩

@[simp] theorem takeAck_sndMax {n : Nat} : (s.takeAck cx repr n).sndMax = s.sndMax := by
  generalize h : s.takeAck cx repr n = r'
  apply Id.of_run_eq_wp h
  vcgen [takeAck] <;> simp_all +zetaDelta

theorem takeAck_maxSndWnd {n : Nat} :
    (s.takeAck cx repr n).maxSndWnd =
      if s.windowFresh repr then max s.maxSndWnd (repr.windowLen.toNat <<<
        (if repr.control == .syn then 0 else (s.remoteWinScale.getD 0).toNat))
      else s.maxSndWnd := by
  have hf : { s with remoteLastTs := some cx.now }.windowFresh repr = s.windowFresh repr := rfl
  generalize h : s.takeAck cx repr n = r'
  apply Id.of_run_eq_wp h
  vcgen [takeAck] <;> simp_all +zetaDelta

theorem updateTimers_sndMax {n : Nat} {all : Bool} :
    (s.updateTimers cx repr n all).sndMax = s.sndMax ∧
      (s.updateTimers cx repr n all).localSeqNo = s.localSeqNo ∧
      (s.updateTimers cx repr n all).maxSndWnd = s.maxSndWnd := by
  generalize h : s.updateTimers cx repr n all = r'
  apply Id.of_run_eq_wp h
  vcgen [updateTimers] <;> simp_all +zetaDelta

theorem receive_sndMax {payload : ByteArray} {offset : Nat} :
    (s.receive cx src dst repr payload offset).1.sndMax = s.sndMax ∧
      (s.receive cx src dst repr payload offset).1.localSeqNo = s.localSeqNo ∧
      (s.receive cx src dst repr payload offset).1.maxSndWnd = s.maxSndWnd := by
  simp only [receive]
  repeat' split
  all_goals simp_all [ackReply]

theorem runTimers_sndMax {now : Instant} :
    (s.runTimers now).sndMax = s.sndMax ∧ (s.runTimers now).maxSndWnd = s.maxSndWnd := by
  unfold runTimers
  simp only [Id.run, pure]
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem afterSend_sndMax {sent : Sent} :
    (s.afterSend cx sent).sndMax =
        s.sndMax.max (sent.packet.segment.seqNumber.add sent.packet.segment.segmentLen) ∧
      (s.afterSend cx sent).localSeqNo = s.localSeqNo ∧
      (s.afterSend cx sent).maxSndWnd = s.maxSndWnd := by
  unfold afterSend
  simp only [Id.run, pure]
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl⟩

end

/-! ## How a phase ends processing

What each phase of `process` leaves of the socket when it ends processing, for
proofs that take `process` apart with `process_cases`. -/

section
variable {s cx repr src dst}

/-- The sockets a phase can end processing with, other than by a reset. -/
inductive Ends (s : Socket) (cx : Context) (src dst : IPAddr) (repr : TcpRepr) : Socket → Prop
  /-- The segment is dropped, or answered with an RST. -/
  | drop : Ends s cx src dst repr s
  | challenge : Ends s cx src dst repr (s.challengeAckReply cx src dst repr).1
  | ack : Ends s cx src dst repr (s.ackReply cx src dst repr).1
  /-- An unacceptable segment in TIME-WAIT, which restarts its timer. -/
  | challengeTimeWait {e : Instant} : s.state = .timeWait →
      Ends s cx src dst repr ({ s with timer := .close e }.challengeAckReply cx src dst repr).1
  | ackTimeWait {e : Instant} : s.state = .timeWait →
      Ends s cx src dst repr ({ s with timer := .close e }.ackReply cx src dst repr).1
  | leave : s.state = .synReceived → Ends s cx src dst repr s.leaveSynReceived
  | closed : Ends s cx src dst repr { s with state := .closed, tuple := none }

theorem checkAck_ends {o : Outcome} (h : s.checkAck cx src dst repr = .error o) :
    Ends s cx src dst repr o.1 := by
  unfold checkAck at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h
       first
         | exact .drop
         | exact .challenge
         | exact .leave ‹_›)

theorem trimToWindow_ends {o : Outcome} (h : s.trimToWindow cx src dst repr = .error o) :
    Ends s cx src dst repr o.1 := by
  unfold trimToWindow at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h
       first
         | exact .drop
         | exact .challenge
         | exact .ack
         | exact .challengeTimeWait (by simpa using ‹(s.state == .timeWait) = true›)
         | exact .ackTimeWait (by simpa using ‹(s.state == .timeWait) = true›))

/-- When `trimToWindow` goes on, it has recorded the segment at most, and it
keeps no text before the peer's SYN. -/
theorem trimToWindow_ok {s' : Socket} {p : ByteArray} {off : Nat}
    (h : s.trimToWindow cx src dst repr = .ok (s', p, off)) :
    (∃ last, s' = { s with localRxLastSeq := last }) ∧
      (s.state = .listen ∨ s.state = .synSent → p = .empty) := by
  unfold trimToWindow at h
  split at h
  · cases h; exact ⟨⟨_, rfl⟩, fun _ => rfl⟩
  · cases h; exact ⟨⟨_, rfl⟩, fun _ => rfl⟩
  rename_i hl hs
  have hno : ¬(s.state = .listen ∨ s.state = .synSent) := fun h => h.elim hl hs
  dsimp only at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact ⟨⟨_, rfl⟩, fun h => absurd h hno⟩)

theorem transition_ends {c : Control} {f : Bool} {o : Outcome}
    (h : s.transition cx src dst repr c f = .error o) : Ends s cx src dst repr o.1 := by
  unfold transition at h
  dsimp only at h
  split at h
  all_goals first
    | (cases h; done)
    | (cases h
       first
         | exact .drop
         | exact .leave ‹_›
         | exact .closed)

theorem leaveSynReceived_sndMax : s.leaveSynReceived.sndMax = s.sndMax ∧
    s.leaveSynReceived.maxSndWnd = s.maxSndWnd := by
  unfold leaveSynReceived
  split <;> exact ⟨rfl, rfl⟩

end

end Smollet.TCP.Socket

namespace Smollet.TCP.Socket

open Smollet.Storage Smollet.Wire

/-! ## The socket API -/

theorem listen_ok {s s' : Socket} {ep : ListenEndpoint} (h : s.listen ep = .ok s') :
    ep.port ≠ 0 ∧ s' = { s.reset with listenEndpoint := ep, state := .listen } := by
  simp only [listen] at h
  repeat' split at h
  all_goals first | (cases h; simp_all) | cases h

theorem connect_ok {s s' : Socket} {cx : Context} {remote : Endpoint} {localEp : ListenEndpoint}
    (h : s.connect cx remote localEp = .ok s') :
    ∃ addr, s' = { s.reset with
      tuple := some { localEp := { addr, port := localEp.port }, remoteEp := remote }
      state := .synSent, localSeqNo := cx.isn, remoteLastSeq := cx.isn, sndMax := cx.isn } := by
  simp only [connect, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact ⟨_, rfl⟩

theorem sendSlice_ok {s s' : Socket} {data : ByteArray} {n : Nat}
    (h : s.sendSlice data = .ok (s', n)) :
    ∃ ts t, s' = { s with
      txBuffer := (s.txBuffer.enqueueSlice data).1
      remoteLastTs := ts
      timer := t } := by
  simp only [sendSlice] at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact ⟨_, _, rfl⟩

theorem recv_ok {α : Type} {s s' : Socket} {f : ByteArray → Nat × α} {a : α}
    (h : s.recv f = .ok (s', a)) :
    ∃ n, s' = { s with
      rxBuffer := (s.rxBuffer.dequeueMany n).1
      remoteSeqNo := s.remoteSeqNo.add (s.rxBuffer.dequeueMany n).2.size } := by
  simp only [recv, bind, Except.bind] at h
  split at h
  · cases h
  · cases h; exact ⟨_, rfl⟩

theorem recvSlice_ok {s s' : Socket} {n : Nat} {data : ByteArray}
    (h : s.recvSlice n = .ok (s', data)) :
    s' = { s with
      rxBuffer := (s.rxBuffer.dequeueSlice n).1
      remoteSeqNo := s.remoteSeqNo.add (s.rxBuffer.dequeueSlice n).2.size } := by
  simp only [recvSlice, bind, Except.bind] at h
  split at h
  · cases h
  · cases h; rfl

end Smollet.TCP.Socket
