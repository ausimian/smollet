import Smollet.Spec.Calls
import Smollet.TCP.Refinement.Parts

/-!
# The user calls refine the spec

For each user call of `Socket.LStep`, from a socket that refines a TCB, the
spec with the kept relaxations (`Spec.kept`) takes the step's labels to a
TCB that the next socket refines:

`Refines s t → LStep s ls s' → ∃ t', Refines s' t' ∧ Spec.Steps kept t ls t'`

There is a theorem per constructor of `LStep`, each concluding `Simulates`,
for `Socket.refines` to put together with the segments' and the timers'.
STATUS (§3.10.6) has no `LStep`, since `Socket.state` is a field and not a
call; `refines_status` says the state read is the one the spec answers.

A call changes few of the fields the relation reads, so each proof picks the
successor from `Smollet.Spec.Calls` and gives the parts that change. The
invariants of the next socket come from the M3 proofs, which ask that the
transmit buffer hold at most 2³⁰ bytes (`Step.sendSequence`).
-/

namespace Smollet.TCP.Socket

open Smollet.Storage
open Smollet.Spec (kept Steps Tcb)

/-- The spec, from `t`, follows `ls` to a TCB that `s'` refines. -/
def Simulates (t : Tcb) (ls : List Spec.Label) (s' : Socket) : Prop :=
  ∃ t', s'.Refines t' ∧ Steps kept t ls t'

variable {s s' : Socket} {t : Tcb} {now : Instant}

/-- One label, one step. -/
theorem Simulates.of_step {l : Spec.Label} {t' : Tcb} (hr : RelatedParts s' t')
    (hs : Spec.Step kept t l t') : Simulates t [l] s' :=
  ⟨t', refines_iff.mpr hr, .single hs⟩

/-- A label that leaves both sides as they were. -/
theorem Simulates.of_same {l : Spec.Label} (h : s.Refines t) (hs : Spec.Step kept t l t) :
    Simulates t [l] s :=
  ⟨t, h, .single hs⟩

theorem toSpec_ne_closed (h : s.state ≠ .closed) : s.state.toSpec ≠ .closed := by
  cases hs : s.state <;> simp_all [State.toSpec]

namespace RelatedParts

/-- The spec's local endpoint and remote socket are the connection's. -/
theorem oweReset_owed (h : RelatedParts s t) {tp : Tuple} (htp : s.tuple = some tp)
    (hc : s.state ≠ .closed) (hl : s.state ≠ .listen) (seq : SeqNum) :
    (t.oweReset seq).owed = t.owed ++
      [{ src := tp.localEp.toSpec, dst := tp.remoteEp.toSpec
         seg := { seq, ack := some s.rcvNxt, rst := true } }] := by
  obtain ⟨h1, h2⟩ := h.endpoints hc
  have h3 := h.rcvNxt hc hl
  simp only [htp, hl, ↓reduceIte, Option.map_some] at h2
  simp only [Socket.localSocket, htp] at h1
  simp [Tcb.oweReset, Tcb.localEndpoint, h1, h2, h3, Tcb.owe, Endpoint.toSpec]

theorem oweReset_received (seq : SeqNum) : (t.oweReset seq).received = t.received := by
  simp only [Tcb.oweReset]; split <;> rfl

/-- CLOSE in ESTABLISHED and CLOSE-WAIT changes the state, and the timer,
which the relation reads in TIME-WAIT alone. -/
theorem finQueued (h : RelatedParts s t) (hs : s.state = .established ∨ s.state = .closeWait)
    {st : State} {tm : Timer} (hst : st = .finWait1 ∨ st = .lastAck)
    (hi : ({ s with state := st, timer := tm } : Socket).invariants.all (·.2) = true) :
    RelatedParts { s with state := st, timer := tm } { t with state := st.toSpec } := by
  have hc : s.state ≠ .closed := by rcases hs with hs | hs <;> simp [hs]
  have hl : s.state ≠ .listen := by rcases hs with hs | hs <;> simp [hs]
  have hsa : ({ s with state := st, timer := tm } : Socket).synAcked = s.synAcked := by
    rcases hs with hs | hs <;> rcases hst with rfl | rfl <;> simp [Socket.synAcked, hs]
  have hsr : ({ s with state := st, timer := tm } : Socket).synReceived = s.synReceived := by
    rcases hs with hs | hs <;> rcases hst with rfl | rfl <;> simp [Socket.synReceived, hs]
  have hw : ({ s with state := st, timer := tm } : Socket).rcvWnd = s.rcvWnd := by
    rcases hs with hs | hs <;> rcases hst with rfl | rfl <;> simp [Socket.rcvWnd, hs] <;> rfl
  exact {
    state := rfl
    closeQueued := fun _ => by
      have := h.closeQueued hc
      refine ⟨this.1, fun hq => ?_⟩
      have := this.2 hq
      rcases hs with hs | hs <;> simp [hs] at this
    endpoints := fun _ => by
      have := h.endpoints hc
      rw [ite_eq_right hl] at this
      rw [ite_eq_right (by rcases hst with rfl | rfl <;> simp)]
      exact this
    origin := fun hx => by rcases hst with rfl | rfl <;> simp at hx
    synAcked := fun _ _ => by rw [hsa]; exact h.synAcked hc hl
    iss := fun _ hx => h.iss hc (hsa ▸ hx)
    sndUna := fun _ _ => h.sndUna hc hl
    sndNxt := fun _ _ => by rw [hsa]; exact h.sndNxt hc hl
    sending := fun _ _ => h.sending hc hl
    sndWnd := by
      have := h.sndWnd
      simp only [hsa]
      split at this
      · simp_all
      · simp_all
    maxSndWnd := fun _ _ => h.maxSndWnd hc hl
    rcvNxt := fun _ _ => h.rcvNxt hc hl
    rcvWnd := fun _ _ => by
      have := h.rcvWnd hc hl
      rw [hw]
      exact this
    rcvWndListen := fun hx => by rcases hst with rfl | rfl <;> simp at hx
    received := h.received
    receivedEarly := fun hx => by rcases hst with rfl | rfl <;> simp at hx
    held := fun _ => h.held hc
    sendQueue := fun _ => h.sendQueue hc
    sndMss := fun hx => h.sndMss (hsr ▸ hx)
    scales := fun hx hy => h.scales (hsr ▸ hx) (hsa ▸ hy)
    scaleOffered := fun hx => by rcases hst with rfl | rfl <;> simp at hx
    scalesOffered := fun hx => by rcases hst with rfl | rfl <;> simp at hx
    timeWait := fun hx => by rcases hst with rfl | rfl <;> simp at hx
    owed := by
      have : ({ s with state := st, timer := tm } : Socket).abortReset = [] := by
        simp only [abortReset]
        split
        · rcases hst with rfl | rfl <;> simp
        · rfl
      simp [this]
    invariants := hi }

end RelatedParts

/-- A closed socket refines a deleted TCB that holds what it received and
owes its RST. -/
theorem relatedParts_closed (hs : s'.state = .closed) (hst : t.state = .closed)
    (hw : t.sndWnd = none) (hr : t.received = s'.rxBuffer.contents.bytes)
    (ho : ∀ p ∈ s'.abortReset, p ∈ t.owed) (hi : s'.invariants.all (·.2) = true) :
    RelatedParts s' t := by
  refine { toLinked := ?_, invariants := hi }
  constructor <;> simp_all [State.toSpec, synReceived]

/-! ## OPEN (§3.10.1) -/

theorem listen_closed {ep : ListenEndpoint} (h : s.listen ep = .ok s') : s.state = .closed := by
  simp only [listen] at h
  repeat' split at h
  all_goals first | (cases h; done) | simp_all

theorem refines_listen {ep : ListenEndpoint} (hcap : s.txBuffer.capacity ≤ 2 ^ 30)
    (h : s.Refines t) (hl : s.listen ep = .ok s') :
    Simulates t [listenLabel now ep (.ok ())] s' := by
  have hr := refines_iff.mp h
  have hc := listen_closed hl
  have hi := (LStep.listen (now := now) hl).invariants hcap hr.invariants
  obtain ⟨hp, rfl⟩ := listen_ok hl
  refine .of_step ?_ (Spec.step_openPassive (by rw [hr.state, hc]; rfl))
  refine { toLinked := ?_, invariants := hi }
  constructor <;>
    simp_all [Tcb.listening, State.toSpec, Socket.reset, synAcked, synReceived, localSocket,
      origin, abortReset, heldOctets_of_empty, Assembler.clear, RingBuffer.len_clear]

theorem refines_listenError {ep : ListenEndpoint} {e : ListenError} (h : s.Refines t)
    (hl : s.listen ep = .error e) :
    Simulates t [listenLabel now ep (.error (s.listenError e))] s := by
  have hr := refines_iff.mp h
  by_cases hc : s.state = .closed
  · have he : e = .unaddressable := by
      simp only [listen, hc] at hl
      split at hl <;> simp_all
    subst he
    simp only [listenError, hc]
    exact .of_same h (Spec.step_openPassive_illegal (by rw [hr.state, hc]; rfl))
  · have : s.listenError e = .connectionAlreadyExists := by
      cases e <;> simp [listenError, hc]
    rw [this]
    exact .of_same h (Spec.step_openPassive_exists (by rw [hr.state]; exact toSpec_ne_closed hc))

/-- What a connection opened needs: a closed socket, and a remote socket that
is specified. -/
theorem connect_closed {cx : Context} {remote : Endpoint} {localEp : ListenEndpoint}
    (h : s.connect cx remote localEp = .ok s') :
    s.state = .closed ∧ remoteUnspecified remote = false := by
  simp only [connect, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first | (cases h; done) | simp_all [remoteUnspecified]

theorem refines_connect {cx : Context} {remote : Endpoint} {localEp : ListenEndpoint}
    (hcap : s.txBuffer.capacity ≤ 2 ^ 30) (h : s.Refines t)
    (hl : s.connect cx remote localEp = .ok s') :
    Simulates t [connectLabel cx remote localEp (.ok s')] s' := by
  have hr := refines_iff.mp h
  obtain ⟨hc, hu⟩ := connect_closed hl
  have hi := (LStep.connect hl).invariants hcap hr.invariants
  obtain ⟨addr, rfl⟩ := connect_ok hl
  simp only [connectLabel, hu, localEndpoint, Option.map_some, Option.getD_some]
  refine .of_step ?_ (Spec.step_openActive (by rw [hr.state, hc]; rfl))
  refine { toLinked := ?_, invariants := hi }
  constructor <;>
    simp_all [State.toSpec, Socket.reset, synAcked, synReceived, localSocket, origin, rcvNxt, rcvWnd,
      abortReset, heldOctets_of_empty, Assembler.clear, RingBuffer.len_clear, SeqNum.sle_refl,
      SeqNum.add_zero, Endpoint.toSpec]

theorem refines_connectError {cx : Context} {remote : Endpoint} {localEp : ListenEndpoint}
    {e : ConnectError} (h : s.Refines t) (hl : s.connect cx remote localEp = .error e) :
    Simulates t [connectLabel cx remote localEp (.error e)] s := by
  have hr := refines_iff.mp h
  by_cases hc : s.state = .closed
  · have he : e = .unaddressable := by
      simp only [connect, bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw] at hl
      repeat' split at hl
      all_goals simp_all
    subst he
    have hct : t.state = .closed := by rw [hr.state, hc]; rfl
    simp only [connectLabel, connectError]
    split
    · exact .of_same h (Spec.step_openActive_unspecified hct)
    · exact .of_same h (Spec.step_openActive_illegal hct)
  · have he : e = .invalidState := by
      simp only [connect, bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw] at hl
      simp_all
    subst he
    simp only [connectLabel, connectError]
    exact .of_same h
      (Spec.step_openActive_exists (by decide) (by rw [hr.state]; exact toSpec_ne_closed hc))

/-! ## SEND (§3.10.2) -/

theorem refines_sendSlice {data : ByteArray} {n : Nat} (hcap : s.txBuffer.capacity ≤ 2 ^ 30)
    (h : s.Refines t) (hl : s.sendSlice data = .ok (s', n)) :
    Simulates t [label now (.send (data.extract 0 n).toList (.ok ()))] s' := by
  have hr := refines_iff.mp h
  have hi := (LStep.sendSlice (now := now) hl).invariants hcap hr.invariants
  have hm : s.state = .established ∨ s.state = .closeWait := by
    simp only [sendSlice, maySend] at hl
    cases hs : s.state <;> simp_all
  have hn : n = (s.txBuffer.enqueueSlice data).2 := by
    simp only [sendSlice] at hl
    repeat' split at hl
    all_goals first | (cases hl; done) | (cases hl; rfl)
  obtain ⟨ts, tm, rfl⟩ := sendSlice_ok hl
  have hc : s.state ≠ .closed := by rcases hm with hm | hm <;> simp [hm]
  have hq : t.closeQueued = false := by
    obtain ⟨h1, h2⟩ := hr.closeQueued hc
    rw [h1]
    rcases hm with hm | hm <;> simpa [hm] using h2
  have hts : t.state = .established ∨ t.state = .closeWait := by
    rw [hr.state]; rcases hm with hm | hm <;> simp [hm, State.toSpec]
  refine .of_step ?_ (Spec.step_send hts hq)
  exact { hr with
    timeWait := fun hs => by simp only at hs; rcases hm with hm | hm <;> simp [hm] at hs
    sendQueue := fun _ => by
      simp only
      rw [RingBuffer.contents_enqueueSlice hr.txWellFormed, hr.sendQueue hc, hn,
        ByteArray.toList_eq_bytes, ByteArray.bytes_extract, List.drop_zero]
    invariants := hi }

theorem refines_sendSliceError {data : ByteArray} {e : SendError} (h : s.Refines t)
    (hl : s.sendSlice data = .error e) :
    Simulates t [label now (.send data.toList (.error (s.sendError e)))] s := by
  have hr := refines_iff.mp h
  have hts := hr.state
  have hm : s.maySend = false := by
    simp only [sendSlice] at hl
    split at hl
    · simp_all
    · repeat' split at hl
      all_goals cases hl
  have hq := hr.closeQueued
  cases e
  cases hs : s.state <;> simp only [hs, State.toSpec] at hts <;>
    simp only [maySend, hs, Bool.true_eq_false] at hm <;> simp only [sendError, hs, refusedError]
  case closed => exact .of_same h (Spec.step_send_noConnection hts)
  case listen => exact .of_same h (Spec.step_send_unspecified hts)
  case synSent => exact .of_same h (Spec.step_send_refused (by decide) (.inl hts))
  case synReceived =>
    have hq := (hq (by simp [hs])).1
    split
    · exact .of_same h (Spec.step_send_closing (by simp_all))
    · exact .of_same h (Spec.step_send_refused (by decide) (.inr ⟨hts, by simp_all⟩))
  all_goals exact .of_same h (Spec.step_send_closing (by simp [hts]))

/-! ## RECEIVE (§3.10.3) -/

/-- A RECEIVE of the first octets on hand, however they are dequeued. -/
theorem refines_dequeue {rx : RingBuffer} {data : ByteArray} (h : RelatedParts s t)
    (hok : s.recvErrorCheck = .ok ())
    (hd : s.rxBuffer.contents.bytes = data.bytes ++ rx.contents.bytes)
    (hlen : s.rxBuffer.len = data.size + rx.len)
    (hu : ∀ o < s.rxBuffer.window, rx.getUnallocated o 1 = s.rxBuffer.getUnallocated o 1)
    (hi : ({ s with rxBuffer := rx, remoteSeqNo := s.remoteSeqNo.add data.size } :
      Socket).invariants.all (·.2) = true) :
    Simulates t [label now (.receive (.ok data.toList))]
      { s with rxBuffer := rx, remoteSeqNo := s.remoteSeqNo.add data.size } := by
  have hrd : t.received = data.toList ++ rx.contents.bytes := by
    rw [h.received, hd, ByteArray.toList_eq_bytes]
  have hnxt : ({ s with rxBuffer := rx, remoteSeqNo := s.remoteSeqNo.add data.size } :
      Socket).rcvNxt = s.rcvNxt := by
    simp only [rcvNxt, SeqNum.add_add, hlen]
  have hnil := (RingBuffer.contents_eq_nil h.rxWellFormed)
  have hst : (t.state = .established ∨ t.state = .finWait1 ∨ t.state = .finWait2) ∨
      (t.state = .closeWait ∨ t.state = .closing ∨ t.state = .lastAck ∨ t.state = .timeWait ∨
        t.state = .closed) ∧ t.received ≠ [] := by
    have hm : s.mayRecv = true := by
      simp only [recvErrorCheck] at hok
      split at hok
      · split at hok <;> cases hok
      · simp_all
    have he := h.received_nil
    rw [h.state, h.received, ne_eq, hnil]
    cases hs : s.state <;> simp_all [mayRecv, canRecv, RingBuffer.isEmpty, State.toSpec]
  refine .of_step ?_ (Spec.step_receive (by decide) hrd hst)
  exact { h with
    rcvNxt := fun hc hl => by rw [hnxt]; exact h.rcvNxt hc hl
    rcvWnd := fun hc hl => by simp only [rcvWnd, hnxt]; exact h.rcvWnd hc hl
    received := rfl
    receivedEarly := fun hs => by have := h.receivedEarly hs; simp only; omega
    held := fun hc => by
      exact (h.held hc).trans (heldOctets_congr (s := s)
        (s' := { s with rxBuffer := rx, remoteSeqNo := s.remoteSeqNo.add data.size })
        rfl h.assemblerFits hu).symm
    owed := by simpa only [abortReset, hnxt] using h.owed
    invariants := hi }

theorem refines_recv {α : Type} {f : ByteArray → Nat × α} {a : α}
    (hcap : s.txBuffer.capacity ≤ 2 ^ 30) (h : s.Refines t) (hl : s.recv f = .ok (s', a)) :
    Simulates t [label now (.receive (.ok (s.recvTaken f).toList))] s' := by
  have hr := refines_iff.mp h
  have hi := (LStep.recv (now := now) hl).invariants hcap hr.invariants
  have hw := hr.rxWellFormed
  simp only [recv, bind, Except.bind] at hl
  split at hl
  · cases hl
  · rename_i hok
    cases hl
    exact refines_dequeue hr hok (RingBuffer.contents_dequeueMany hw _)
      (by rw [Nat.add_comm]; exact (RingBuffer.len_dequeueMany ..).symm) (fun _ => RingBuffer.getUnallocated_dequeueMany hw _) hi

theorem refines_recvSlice {n : Nat} {data : ByteArray} (hcap : s.txBuffer.capacity ≤ 2 ^ 30)
    (h : s.Refines t) (hl : s.recvSlice n = .ok (s', data)) :
    Simulates t [label now (.receive (.ok data.toList))] s' := by
  have hr := refines_iff.mp h
  have hi := (LStep.recvSlice (now := now) hl).invariants hcap hr.invariants
  have hw := hr.rxWellFormed
  simp only [recvSlice, bind, Except.bind] at hl
  split at hl
  · cases hl
  · rename_i hok
    cases hl
    exact refines_dequeue hr hok (RingBuffer.contents_dequeueSlice hw _)
      (by rw [Nat.add_comm]; exact (RingBuffer.len_dequeueSlice ..).symm) (fun _ => RingBuffer.getUnallocated_dequeueSlice hw _) hi

theorem refines_recvError {e : RecvError} (h : s.Refines t) (hl : s.recvErrorCheck = .error e) :
    Simulates t [label now (.receive (.error (s.recvError e)))] s := by
  have hr := refines_iff.mp h
  have hts := hr.state
  have hf := hr.finMatches
  have hm : s.mayRecv = false ∧ e = if s.rxFinReceived then .finished else .invalidState := by
    simp only [recvErrorCheck] at hl
    split at hl
    · split at hl <;> cases hl <;> simp_all
    · cases hl
  obtain ⟨hm, rfl⟩ := hm
  have hnil : s.state = .closeWait → t.received = [] := by
    intro hs
    rw [hr.received, RingBuffer.contents_eq_nil hr.rxWellFormed]
    simpa [mayRecv, hs, canRecv, RingBuffer.isEmpty] using hm
  cases hs : s.state <;> simp only [hs, State.toSpec] at hts <;>
    simp only [mayRecv, hs, Bool.true_eq_false] at hm <;>
    simp only [finMatchesState, hs, Bool.not_eq_true'] at hf
  case closed =>
    have : s.recvError (if s.rxFinReceived then .finished else .invalidState) =
        .connectionDoesNotExist := by
      split <;> simp [recvError, hs]
    rw [this]
    exact .of_same h (Spec.step_receive_noConnection hts)
  case closeWait =>
    simp only [hf, recvError, hs]
    exact .of_same h (Spec.step_receive_closing (by simp [hts, hnil hs]))
  case listen | synSent | synReceived =>
    simp only [hf, recvError, hs, refusedError]
    exact .of_same h (Spec.step_receive_refused (by decide) (by simp [hts]))
  all_goals
    simp only [hf, recvError, hs]
    exact .of_same h (Spec.step_receive_closing (by simp [hts]))

/-! ## CLOSE (§3.10.4) -/

theorem refines_close (hcap : s.txBuffer.capacity ≤ 2 ^ 30) (h : s.Refines t)
    (hl : s.closeErrorCheck = .ok ()) : Simulates t [label now (.close (.ok ()))] s.close := by
  have hr := refines_iff.mp h
  have hts := hr.state
  have hi := (LStep.close (now := now) hl).invariants hcap hr.invariants
  have hnil := RingBuffer.contents_eq_nil hr.rxWellFormed
  simp only [closeErrorCheck] at hl
  cases hs : s.state <;> simp only [hs, State.toSpec] at hts <;> simp only [hs, reduceCtorEq] at hl
  case listen =>
    have hcl : s.close = { s with state := .closed } := by simp only [close, hs]
    rw [hcl] at hi ⊢
    have ht : s.tuple = none := by
      have := hr.tupleMatches
      simp only [tupleMatchesState, hs, Bool.and_eq_true, Option.isNone_iff_eq_none] at this
      exact this.1
    refine .of_step (relatedParts_closed rfl rfl rfl ?_ ?_ hi) (Spec.step_close_listen hts)
    · exact (hnil.mpr (hr.received_nil (.inl hs))).symm
    · simp [abortReset, ht]
  case synSent =>
    have hcl : s.close = { s with state := .closed } := by simp only [close, hs]
    rw [hcl] at hi ⊢
    have hc : s.state ≠ .closed := by simp [hs]
    have hlis : s.state ≠ .listen := by simp [hs]
    obtain ⟨tp, htp⟩ := hr.tuple_isSome hc hlis
    refine .of_step (relatedParts_closed rfl rfl rfl ?_ ?_ hi)
      (Spec.step_close_synSent (by decide) hts)
    · exact (hnil.mpr (hr.received_nil (.inr (.inl hs)))).symm
    · simp [abortReset, htp, Tcb.deleted, hr.oweReset_owed htp hc hlis,
        (hr.sndNxt hc hlis).1, rcvNxt]
  case synReceived =>
    have hcl : s.close = { s with closeQueued := true } := by simp only [close, hs]
    rw [hcl] at hi ⊢
    refine .of_step ?_ (Spec.step_close_synReceived (by decide) hts)
    exact { hr with closeQueued := fun _ => ⟨rfl, fun _ => hs⟩, invariants := hi }
  case established =>
    have hcl : s.close = { s with state := .finWait1, timer := s.closeTimer } := by simp only [close, hs]
    rw [hcl] at hi ⊢
    exact .of_step (hr.finQueued (.inl hs) (.inl rfl) hi) (Spec.step_close_established hts)
  case closeWait =>
    have hcl : s.close = { s with state := .lastAck, timer := s.closeTimer } := by simp only [close, hs]
    rw [hcl] at hi ⊢
    exact .of_step (hr.finQueued (.inr hs) (.inr rfl) hi) (Spec.step_close_closeWait hts)
  case finWait1 | finWait2 =>
    have hcl : s.close = s := by simp only [close, hs]
    rw [hcl]
    exact .of_same h (Spec.step_close_finWait (by simp [hts]))

theorem refines_closeError {e : CloseError} (h : s.Refines t)
    (hl : s.closeErrorCheck = .error e) :
    Simulates t [label now (.close (.error (closeError e)))] s := by
  have hts := (refines_iff.mp h).state
  simp only [closeErrorCheck] at hl
  cases hs : s.state <;> simp only [hs, State.toSpec] at hts <;>
    simp only [hs, reduceCtorEq, Except.error.injEq] at hl <;> subst hl
  case closed => exact .of_same h (Spec.step_close_noConnection hts)
  all_goals exact .of_same h (Spec.step_close_closing (by simp [hts]))

/-! ## ABORT (§3.10.5) -/

theorem refines_abort (hcap : s.txBuffer.capacity ≤ 2 ^ 30) (h : s.Refines t)
    (hl : s.abortErrorCheck = .ok ()) : Simulates t [label now (.abort (.ok ()))] s.abort := by
  have hr := refines_iff.mp h
  have hi := (LStep.abort (now := now) hl).invariants hcap hr.invariants
  have hc : s.state ≠ .closed := by
    intro hs; simp [abortErrorCheck, hs] at hl
  by_cases hlis : s.state = .listen
  · have ht : s.tuple = none := by
      have := hr.tupleMatches
      simp only [tupleMatchesState, hlis, Bool.and_eq_true, Option.isNone_iff_eq_none] at this
      exact this.1
    refine .of_step (t' := t.deletedKeepingUnread)
      (relatedParts_closed rfl rfl rfl hr.received ?_ hi)
      (Spec.step_abort_listen (rs := kept) (by decide) (by rw [hr.state, hlis]; rfl))
    simp [abortReset, abort, ht]
  · obtain ⟨tp, htp⟩ := hr.tuple_isSome hc hlis
    refine .of_step (relatedParts_closed rfl rfl rfl ?_ ?_ hi)
      (Spec.step_abort (rs := kept) (by decide) (by decide) (by rw [hr.state]; exact toSpec_ne_closed hc)
        (by rw [hr.state]; cases hs : s.state <;> simp_all [State.toSpec]))
    · simp only [Tcb.deletedKeepingUnread, RelatedParts.oweReset_received, hr.received, abort]
    · simp [abortReset, abort, htp, Tcb.deletedKeepingUnread, hr.oweReset_owed htp hc hlis,
        (hr.sndNxt hc hlis).1, rcvNxt]

theorem refines_abortError {e : AbortError} (h : s.Refines t)
    (hl : s.abortErrorCheck = .error e) :
    Simulates t [label now (.abort (.error (abortError e)))] s := by
  have hts := (refines_iff.mp h).state
  cases e
  have hc : s.state = .closed := by
    simp only [abortErrorCheck] at hl
    split at hl
    · assumption
    · cases hl
  exact .of_same h (Spec.step_abort_noConnection (by rw [hts, hc]; rfl))

/-! ## STATUS (§3.10.6) -/

/-- `Socket.state` is what STATUS answers: "connection does not exist" in
CLOSED, and the state's name in any other. -/
theorem refines_status (h : s.Refines t) :
    Spec.Step kept t (label now (.status
      (if s.state = .closed then .error .connectionDoesNotExist else .ok s.state.toSpec))) t := by
  have hts := (refines_iff.mp h).state
  split
  · rename_i hc
    exact Spec.step_status_noConnection (by rw [hts, hc]; rfl)
  · rename_i hc
    rw [← hts]
    exact Spec.step_status (by rw [hts]; exact toSpec_ne_closed hc)

/-! ## `reset`, as a user timeout (§3.10.8) -/

theorem refines_reset (hcap : s.txBuffer.capacity ≤ 2 ^ 30) (h : s.Refines t) :
    Simulates t [label now (.timeout .user)] s.reset := by
  have hi := (LStep.reset (now := now)).invariants hcap (refines_iff.mp h).invariants
  refine .of_step (relatedParts_closed rfl rfl rfl ?_ ?_ hi) Spec.step_userTimeout
  · exact (RingBuffer.contents_clear _).symm
  · simp [abortReset, Socket.reset]

/-! ## The setters and `bind`

They show no label, and the spec stays where it is. -/

theorem refines_setTimeout {d : Option Duration} (h : s.Refines t) :
    Simulates t [] (s.setTimeout d) := ⟨t, h, .nil⟩

theorem refines_setAckDelay {d : Option Duration} (h : s.Refines t) :
    Simulates t [] (s.setAckDelay d) := ⟨t, h, .nil⟩

theorem refines_setNagleEnabled {enabled : Bool} (h : s.Refines t) :
    Simulates t [] (s.setNagleEnabled enabled) := ⟨t, h, .nil⟩

theorem refines_setTimestamps {enabled : Bool} (h : s.Refines t) :
    Simulates t [] (s.setTimestamps enabled) := ⟨t, h, .nil⟩

theorem refines_setHopLimit {hopLimit : Option UInt8} (h : s.Refines t) :
    Simulates t [] (s.setHopLimit hopLimit) := by
  refine ⟨t, ?_, .nil⟩
  simp only [setHopLimit]; split <;> exact h

theorem refines_setCongestionControl {c : CongestionControl} (h : s.Refines t) :
    Simulates t [] (s.setCongestionControl c) := by
  refine ⟨t, ?_, .nil⟩
  cases c <;> exact h

/-- The keep-alive is the idle timer's, and TIME-WAIT runs the close timer. -/
theorem refines_setKeepAlive {interval : Option Duration} (h : s.Refines t) :
    Simulates t [] (s.setKeepAlive interval) := by
  refine ⟨t, ?_, .nil⟩
  simp only [setKeepAlive]
  split
  · have hr := refines_iff.mp h
    refine refines_iff.mpr { hr with
      timeWait := fun hs => ?_
      invariants := ?_ }
    · have := hr.timeWait hs
      cases ht : s.timer <;> simp_all [Timer.setKeepAlive]
    -- Only the last two invariants look at the timer.
    · have := invariants_iff.mp hr.invariants
      rw [invariants_iff]
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ :=
        this
      refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, ?_, ?_⟩
      · simpa only [setKeepAlive, ‹interval.isSome = true›, ↓reduceIte] using
          (Step.setKeepAlive (interval := interval)).closeTimerMatchesState h17 h18
      · simpa only [setKeepAlive, ‹interval.isSome = true›, ↓reduceIte] using
          (Step.setKeepAlive (interval := interval)).probeTimerMatchesWindow h17 h18
  · exact h

theorem refines_bind {ep : ListenEndpoint} (h : s.Refines t) (hc : s.state = .closed) :
    Simulates t [] { s with listenEndpoint := ep } := by
  have hr := refines_iff.mp h
  refine ⟨t, refines_iff.mpr { hr with
    endpoints := fun hs => absurd hc hs
    origin := fun hs => ?_
    invariants := ?_ }, .nil⟩
  · simp [hc] at hs
  · have := hr.invariants
    rw [invariants_iff] at this ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, h10, h11, h12, h13, h14, h15, _, h17, h18⟩ := this
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, by simp [tupleMatchesState, hc], h10, h11, h12, h13,
      h14, h15, by simp [passiveOpenAcked, hc], h17, h18⟩

end Smollet.TCP.Socket
