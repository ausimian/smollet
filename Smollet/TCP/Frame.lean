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
open Std.Net (IPv4Addr)

variable (s : Socket) (cx : Context) (repr : TcpRepr) (src dst : IPv4Addr)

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

/-! ## Replies -/

theorem ackReply_fst :
    (s.ackReply cx src dst repr).1 =
      { s with remoteLastAck := some (s.remoteSeqNo.add s.rxBuffer.len),
               remoteLastWin := s.scaledWindow } := rfl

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
         | some m => if m == 0 then s.remoteMss else max m.toNat minRemoteMss
         | none => s.remoteMss) := by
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
       | some m => if m == 0 then s.remoteMss else max m.toNat minRemoteMss
       | none => s.remoteMss) :=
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
    · simp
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

end Smollet.TCP.Socket

namespace Smollet.TCP.Socket

open Smollet.Storage Smollet.Wire

/-! ## The socket API -/

theorem listen_ok {s s' : Socket} {ep : ListenEndpoint} (h : s.listen ep = .ok s') :
    s' = s ∨ s' = { s.reset with listenEndpoint := ep, tuple := none, state := .listen } := by
  simp only [listen] at h
  repeat' split at h
  all_goals first | (cases h; simp) | cases h

theorem connect_ok {s s' : Socket} {cx : Context} {remote : Endpoint} {localEp : ListenEndpoint}
    (h : s.connect cx remote localEp = .ok s') :
    ∃ addr, s' = { s.reset with
      tuple := some { localEp := { addr, port := localEp.port }, remoteEp := remote }
      state := .synSent, localSeqNo := cx.isn, remoteLastSeq := cx.isn } := by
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
