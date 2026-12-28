import Smollet.TCP.Refinement.Calls
import Smollet.TCP.Refinement.ArriveConnected
import Smollet.TCP.Refinement.Dispatch

/-!
# The engine refines RFC 9293

`Socket.refines` is the headline theorem of ADR 0017. Whatever a step of the
engine shows, the spec allows, with the relaxations of `Spec.kept`. It puts
together the theorem of each step: the user calls (`Refinement.Calls`), a
segment's arrival (`refines_process`), the timers (`refines_prepare`) and sending
(`refines_dispatch`). `refines_new` gives the socket a run starts from.
-/

namespace Smollet.TCP.Socket

open Smollet.Storage
open Smollet.Spec (Steps Tcb)

variable {s s' : Socket} {t : Tcb}

/-- A new socket is related to the initial TCB. -/
theorem refines_new (rx tx : Nat) : (new rx tx).Refines {} := by
  refine refines_iff.mpr (relatedParts_closed rfl rfl rfl ?_ ?_ ?_)
  · exact ((RingBuffer.contents_eq_nil (RingBuffer.wellFormed_new rx)).mpr rfl).symm
  · simp [abortReset, new]
  · exact invariants_iff.mpr ⟨
    new_buffersWellFormed rx tx, new_assemblerWellFormed rx tx, new_assemblerFitsWindow rx tx,
    new_advertisedFitsBuffer rx tx, new_sendSequence rx tx, new_receiveSequence rx tx,
    new_windowScalesInRange rx tx, new_remoteMssInRange rx tx, new_tupleMatchesState rx tx,
    new_finMatchesState rx tx, new_sentFitsQueue rx tx, new_maxSndWndInRange rx tx,
    new_windowFitsScale rx tx, new_heldBeforeEdge rx tx, new_queuesMatchState rx tx,
    new_passiveOpenAcked rx tx, new_closeTimerMatchesState rx tx,
    new_probeTimerMatchesWindow rx tx⟩

/-- **The engine refines RFC 9293.** From a socket related to a TCB, each step of
the engine leads to a socket related to a TCB that the spec reaches, by one step
for each label the engine's step shows.

It assumes a transmit buffer of at most 2³⁰ bytes, which `Stack.new` enforces, and
an assembler that can hold something, as `Socket.new`'s can. No step changes either
capacity (`Step.txBuffer_capacity`, `Step.assembler_capacity`). -/
theorem refines {ls : List Spec.Label} (hcap : s.txBuffer.capacity ≤ 2 ^ 30)
    (hasm : 0 < s.assembler.capacity) (h : s.Refines t) (hstep : LStep s ls s') :
    ∃ t', s'.Refines t' ∧ Steps Spec.kept t ls t' := by
  cases hstep with
  | process ha hr => exact refines_process hcap hasm h ha hr
  | prepare => exact refines_prepare hcap h
  | dispatch => exact refines_dispatch hcap h
  | listen hl => exact refines_listen hcap h hl
  | listenError hl => exact refines_listenError h hl
  | connect hl => exact refines_connect hcap h hl
  | connectError hl => exact refines_connectError h hl
  | reset => exact refines_reset hcap h
  | close hl => exact refines_close hcap h hl
  | closeError hl => exact refines_closeError h hl
  | abort hl => exact refines_abort hcap h hl
  | abortError hl => exact refines_abortError h hl
  | sendSlice hl => exact refines_sendSlice hcap h hl
  | sendSliceError hl => exact refines_sendSliceError h hl
  | recv hl => exact refines_recv hcap h hl
  | recvSlice hl => exact refines_recvSlice hcap h hl
  | recvError hl => exact refines_recvError h hl
  | setTimeout => exact refines_setTimeout h
  | setAckDelay => exact refines_setAckDelay h
  | setNagleEnabled => exact refines_setNagleEnabled h
  | setKeepAlive => exact refines_setKeepAlive h
  | setHopLimit => exact refines_setHopLimit h
  | setCongestionControl => exact refines_setCongestionControl h
  | setTimestamps => exact refines_setTimestamps h
  | bind hc => exact refines_bind h hc

end Smollet.TCP.Socket
