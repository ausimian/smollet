import Smollet.Storage.RingBufferContents
import Smollet.TCP.Invariants.Assembler
import Smollet.TCP.Invariants.Buffers
import Smollet.TCP.Invariants.ReceiveSequence
import Smollet.TCP.Invariants.HeldData
import Smollet.TCP.Invariants.ReceiveWindow
import Smollet.TCP.Invariants.RemoteMss
import Smollet.TCP.Invariants.SendSequence
import Smollet.TCP.Invariants.SentQueue
import Smollet.TCP.Invariants.State
import Smollet.TCP.Invariants.Timers
import Smollet.TCP.Invariants.WindowScale
import Smollet.TCP.Refinement

/-!
# The parts of the refinement relation

`Socket.related` lists the relation's parts as `Bool`s, for the check to
name the one that fails. The simulation proofs take them as propositions,
the fields of `Socket.RelatedParts` (`refines_iff`), and get the invariants
of the next socket from the M3 proofs (`LStep.invariants`).
-/

namespace Smollet.TCP.Socket

open Smollet.Storage

/-- `Socket.related` but for the invariants, each part a proposition. A phase
of `process` leaves a socket this holds of, though only a whole step is known to
keep the invariants (`Step.invariants`). -/
structure Linked (s : Socket) (t : Spec.Tcb) : Prop where
  state : t.state = s.state.toSpec
  closeQueued : s.state ≠ .closed →
    t.closeQueued = s.closeQueued ∧ (s.closeQueued = true → s.state = .synReceived)
  endpoints : s.state ≠ .closed → t.localSocket = s.localSocket ∧
    t.remote = if s.state = .listen then none else s.tuple.map (·.remoteEp.toSpec)
  origin : s.state = .listen ∨ s.state = .synSent ∨ s.state = .synReceived → t.origin = s.origin
  synAcked : s.state ≠ .closed → s.state ≠ .listen → t.synAcked = s.synAcked
  iss : s.state ≠ .closed → s.synAcked = false → t.iss = s.localSeqNo
  sndUna : s.state ≠ .closed → s.state ≠ .listen → t.sndUna = s.localSeqNo
  sndNxt : s.state ≠ .closed → s.state ≠ .listen →
    t.sndNxt = s.sndMax ∧
      (s.synAcked = true ∨ s.sndMax = s.localSeqNo ∨ s.sndMax = s.localSeqNo.add 1)
  sending : s.state ≠ .closed → s.state ≠ .listen →
    SeqNum.sle s.localSeqNo s.remoteLastSeq = true ∧ SeqNum.sle s.remoteLastSeq s.sndMax = true
  sndWnd : match t.sndWnd with
    | some w => w = s.remoteWinLen ∧ t.sndWl1 = s.sndWl1 ∧ t.sndWl2 = s.sndWl2
    | none => s.state = .closed ∨ s.state = .listen ∨ s.synAcked = false
  maxSndWnd : s.state ≠ .closed → s.state ≠ .listen → t.maxSndWnd = s.maxSndWnd
  rcvNxt : s.state ≠ .closed → s.state ≠ .listen → t.rcvNxt = s.rcvNxt
  rcvWnd : s.state ≠ .closed → s.state ≠ .listen → t.rcvWnd = s.rcvWnd
  rcvWndListen : s.state = .listen → t.rcvWnd = 0
  received : t.received = s.rxBuffer.contents.bytes
  receivedEarly : s.state = .listen ∨ s.state = .synReceived → s.rxBuffer.len = 0
  held : s.state ≠ .closed → t.held = s.heldOctets
  sendQueue : s.state ≠ .closed → t.sendQueue = s.txBuffer.contents.bytes
  sndMss : s.synReceived = true → s.remoteMss ≤ t.sndMss
  scales : s.synReceived = true → s.synAcked = true →
    t.sndShift = (s.remoteWinScale.getD 0).toNat ∧ t.rcvShift = s.remoteWinShift.toNat
  scaleOffered : s.state = .synSent → s.sndMax ≠ s.localSeqNo →
    t.ourScale = some s.remoteWinShift.toNat
  scalesOffered : s.state = .synReceived →
    t.peerScale = s.remoteWinScale.map (·.toNat) ∧
      (s.remoteWinScale = none → s.remoteWinShift = 0) ∧
      (s.remoteWinScale.isSome = true → s.sndMax ≠ s.localSeqNo →
        t.ourScale = some s.remoteWinShift.toNat)
  timeWait : s.state = .timeWait → match s.timer with
    | .close e => t.timeWaitFrom + Spec.msl * 2 ≤ e
    | _ => False
  owed : ∀ p ∈ s.abortReset, p ∈ t.owed

/-- `Socket.related`, each part a proposition. -/
structure RelatedParts (s : Socket) (t : Spec.Tcb) : Prop extends Linked s t where
  invariants : s.invariants.all (·.2) = true

theorem refines_iff {s : Socket} {t : Spec.Tcb} : s.Refines t ↔ RelatedParts s t := by
  have hi : (s.invariants.map fun (name, ok) => (s!"invariant: {name}", ok)).all (·.2) =
      s.invariants.all (·.2) := by
    simp [List.all_map, Function.comp_def]
  simp only [Refines, related, List.all_append, hi, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, Bool.or_eq_true]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22⟩, h23⟩
    refine { toLinked := ?_, invariants := h23 }
    constructor <;>
      simp_all [ByteArray.toList_eq_bytes, RingBuffer.isEmpty] <;> grind
  · intro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, h23, h24⟩, h25⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      h25⟩ <;> simp_all [ByteArray.toList_eq_bytes, RingBuffer.isEmpty] <;>
      first | grind | (cases hw : s.remoteWinScale <;> simp_all <;> grind)

/-! ## The invariants -/

/-- The invariants, one by one. -/
theorem invariants_iff {s : Socket} : s.invariants.all (·.2) = true ↔
    s.buffersWellFormed = true ∧ s.assemblerWellFormed = true ∧ s.assemblerFitsWindow = true ∧
      s.advertisedFitsBuffer = true ∧ s.sendSequence = true ∧ s.receiveSequence = true ∧
      s.windowScalesInRange = true ∧ s.remoteMssInRange = true ∧ s.tupleMatchesState = true ∧
      s.finMatchesState = true ∧ s.sentFitsQueue = true ∧ s.maxSndWndInRange = true ∧
      s.windowFitsScale = true ∧ s.heldBeforeEdge = true ∧ s.queuesMatchState = true ∧
      s.passiveOpenAcked = true ∧ s.closeTimerMatchesState = true ∧
      s.probeTimerMatchesWindow = true := by
  simp [Socket.invariants]

/-- Every step keeps every invariant, with a transmit buffer of at most 2³⁰
bytes, as `Stack.new` ensures. -/
theorem Step.invariants {s s' : Socket} (h : Step s s') (hcap : s.txBuffer.capacity ≤ 2 ^ 30)
    (hi : s.invariants.all (·.2) = true) : s'.invariants.all (·.2) = true := by
  rw [invariants_iff] at hi ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := hi
  exact ⟨h.buffersWellFormed h1, h.assemblerWellFormed h2, h.assemblerFitsWindow h7 h10 h6 h4 h3,
    h.advertisedFitsBuffer h7 h10 h6 h4, h.sendSequence hcap h1 h5, h.receiveSequence h7 h10 h6,
    h.windowScalesInRange h7, h.remoteMssInRange h8, h.tupleMatchesState h9, h.finMatchesState h10,
    h.sentFitsQueue hcap h1 h5 h15 h11, h.maxSndWndInRange h7 h12,
    h.windowFitsScale h7 h10 h6 h4 h15 h14 h13, h.heldBeforeEdge h7 h10 h6 h4 h15 h13 h14,
    h.queuesMatchState hcap h1 h5 h11 h15, h.passiveOpenAcked h11 h15 h16,
    h.closeTimerMatchesState h17 h18, h.probeTimerMatchesWindow h17 h18⟩

theorem LStep.invariants {s s' : Socket} {ls : List Spec.Label} (h : LStep s ls s')
    (hcap : s.txBuffer.capacity ≤ 2 ^ 30) (hi : s.invariants.all (·.2) = true) :
    s'.invariants.all (·.2) = true := by
  rcases h.toStep with h | rfl
  · exact h.invariants hcap hi
  · exact hi

namespace RelatedParts

variable {s : Socket} {t : Spec.Tcb}

theorem rxWellFormed (h : RelatedParts s t) : s.rxBuffer.wellFormed = true := by
  have := (invariants_iff.mp h.invariants).1
  simp only [buffersWellFormed, Bool.and_eq_true] at this
  exact this.1

theorem txWellFormed (h : RelatedParts s t) : s.txBuffer.wellFormed = true := by
  have := (invariants_iff.mp h.invariants).1
  simp only [buffersWellFormed, Bool.and_eq_true] at this
  exact this.2

theorem assemblerFits (h : RelatedParts s t) : s.assemblerFitsWindow = true :=
  (invariants_iff.mp h.invariants).2.2.1

theorem receiveSequence (h : RelatedParts s t) : s.receiveSequence = true :=
  (invariants_iff.mp h.invariants).2.2.2.2.2.1

theorem tupleMatches (h : RelatedParts s t) : s.tupleMatchesState = true :=
  (invariants_iff.mp h.invariants).2.2.2.2.2.2.2.2.1

theorem finMatches (h : RelatedParts s t) : s.finMatchesState = true :=
  (invariants_iff.mp h.invariants).2.2.2.2.2.2.2.2.2.1

/-- Nothing is received before ESTABLISHED. -/
theorem received_nil (h : RelatedParts s t)
    (hs : s.state = .listen ∨ s.state = .synSent ∨ s.state = .synReceived) :
    s.rxBuffer.len = 0 := by
  rcases hs with hs | hs | hs
  · exact h.receivedEarly (.inl hs)
  · have := h.receiveSequence
    simp only [Socket.receiveSequence, hs, Bool.and_eq_true] at this
    simpa using this.1
  · exact h.receivedEarly (.inr hs)

/-- `t` has a remote socket in every state but CLOSED and LISTEN. -/
theorem tuple_isSome (h : RelatedParts s t) (hc : s.state ≠ .closed) (hl : s.state ≠ .listen) :
    ∃ tp, s.tuple = some tp := by
  have := h.tupleMatches
  rw [← Option.isSome_iff_exists]
  cases hs : s.state <;> simp_all [tupleMatchesState]

end RelatedParts

/-! ## The octets held out of order -/

theorem range_le_total {cs : List Contig} {pos : Nat} {r : Nat × Nat}
    (h : r ∈ Assembler.ranges.go pos cs) : r.2 ≤ pos + (cs.map Contig.total).sum := by
  induction cs generalizing pos with
  | nil => simp [Assembler.ranges.go] at h
  | cons c rest ih =>
    simp only [Assembler.ranges.go, List.mem_cons] at h
    simp only [List.map_cons, List.sum_cons]
    rcases h with rfl | h
    · simp only; omega
    · have := ih h; omega

/-- The octets held depend on the assembler and on the free space it
records. -/
theorem heldOctets_congr {s s' : Socket} (ha : s'.assembler = s.assembler)
    (hf : s.assemblerFitsWindow = true)
    (hu : ∀ o < s.rxBuffer.window, s'.rxBuffer.getUnallocated o 1 = s.rxBuffer.getUnallocated o 1) :
    s'.heldOctets = s.heldOctets := by
  simp only [heldOctets, ha]
  apply List.map_congr_left
  intro o _
  split
  · rename_i h
    rw [List.any_eq_true] at h
    obtain ⟨r, hr, hro⟩ := h
    simp only [assemblerFitsWindow, decide_eq_true_eq] at hf
    have hb := range_le_total hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hro
    rw [hu o (by omega)]
  · rfl

theorem heldOctets_of_empty {s : Socket} (h : s.assembler.contigs = []) : s.heldOctets = [] := by
  simp [heldOctets, Assembler.ranges, Assembler.ranges.go, h]

end Smollet.TCP.Socket
