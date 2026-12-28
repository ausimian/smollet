import Smollet.TCP.Refinement.Timers

/-!
# The segments `prepare` builds

`dispatch` sends the segment `prepare` builds, if there is one. This module says
what that segment is in each state, which is what the spec's `emit` checks.
-/

set_option experimental.vcgen true

namespace Smollet.TCP.Socket

open Smollet.Storage Std.WP
open Smollet.Wire (Control TcpRepr)

variable {s : Socket} {cx : Context}

/-- The segment goes from the socket's own endpoint to its peer. -/
theorem prepare_addressed {tp : Tuple} (ht : s.tuple = some tp) :
    ∀ sent, (s.prepare cx).2 = some sent →
      sent.packet.src = tp.localEp.addr ∧ sent.packet.dst = tp.remoteEp.addr ∧
      sent.packet.segment.srcPort = tp.localEp.port ∧
      sent.packet.segment.dstPort = tp.remoteEp.port := by
  generalize hr : s.prepare cx = r
  apply Id.of_run_eq_wp hr
  vcgen [prepare]
  all_goals ((try intro _ _); rename_i hsent; cases hsent)
  all_goals (clear hr; cases Option.some.inj (ht.symm.trans (by with_reducible assumption)))
  all_goals simp +zetaDelta only

/-- `prepare` builds a segment only from a connection. -/
theorem prepare_isSome {sent : Sent} (h : (s.prepare cx).2 = some sent) :
    ∃ tp, s.tuple = some tp ∧ (s.prepare cx).1.tuple = some tp := by
  rcases s.prepare_fst_when cx with ⟨ht, -⟩ | ⟨tp, ht, ⟨ha, -⟩ | ⟨-, hr⟩ | ⟨-, -, -, hr⟩⟩
  · have : s.prepare cx = (s, none) := by unfold prepare; simp only [ht]; rfl
    rw [this] at h; cases h
  · have : s.prepare cx = (s.reset, none) := by
      unfold prepare; simp only [ht, ha, Bool.not_false, ↓reduceIte]; rfl
    rw [this] at h; cases h
  · exact ⟨tp, ht, by rw [hr, runTimers_tuple, ht]⟩
  · rw [hr] at h; cases h

/-- What is sent before the connection is synchronized, and after an abort. -/
def Opening (p : Socket) (seg : TcpRepr) : Prop :=
  match p.state with
  | .closed => seg.control = .rst ∧ seg.seqNumber = p.sndMax ∧ seg.ackNumber = some p.rcvNxt ∧
      seg.maxSegSize = none ∧ seg.windowScale = none ∧ seg.payload = ByteArray.empty
  | .listen => False
  | .synSent => seg.control = .syn ∧ seg.seqNumber = p.localSeqNo ∧ seg.ackNumber = none ∧
      seg.windowLen = sat16 p.rxBuffer.window ∧ seg.windowScale = some p.remoteWinShift ∧
      seg.payload = ByteArray.empty
  | .synReceived => seg.control = .syn ∧ seg.seqNumber = p.localSeqNo ∧
      seg.ackNumber = some p.rcvNxt ∧ seg.windowLen = sat16 p.rxBuffer.window ∧
      seg.windowScale = p.remoteWinScale.map (fun _ => p.remoteWinShift) ∧
      seg.payload = ByteArray.empty
  | _ => seg.control ≠ .syn ∧ seg.control ≠ .rst ∧ seg.ackNumber = some p.rcvNxt ∧
      seg.windowLen = p.scaledWindow ∧ seg.maxSegSize = none ∧ seg.windowScale = none

theorem Opening.closed {p : Socket} {seg : TcpRepr} (h : p.state = .closed)
    (hseg : seg.control = .rst ∧ seg.seqNumber = p.sndMax ∧ seg.ackNumber = some p.rcvNxt ∧
      seg.maxSegSize = none ∧ seg.windowScale = none ∧ seg.payload = ByteArray.empty) :
    Opening p seg := by
  simpa only [Opening, h] using hseg

theorem Opening.synSent {p : Socket} {seg : TcpRepr} (h : p.state = .synSent)
    (hseg : seg.control = .syn ∧ seg.seqNumber = p.localSeqNo ∧ seg.ackNumber = none ∧
      seg.windowLen = sat16 p.rxBuffer.window ∧ seg.windowScale = some p.remoteWinShift ∧
      seg.payload = ByteArray.empty) :
    Opening p seg := by
  simpa only [Opening, h] using hseg

theorem Opening.synReceived {p : Socket} {seg : TcpRepr} (h : p.state = .synReceived)
    (hseg : seg.control = .syn ∧ seg.seqNumber = p.localSeqNo ∧ seg.ackNumber = some p.rcvNxt ∧
      seg.windowLen = sat16 p.rxBuffer.window ∧
      seg.windowScale = p.remoteWinScale.map (fun _ => p.remoteWinShift) ∧
      seg.payload = ByteArray.empty) :
    Opening p seg := by
  simpa only [Opening, h] using hseg

theorem Opening.connected {p : Socket} {seg : TcpRepr} {st : State} (h : p.state = st)
    (hs : st ≠ .closed ∧ st ≠ .listen ∧ st ≠ .synSent ∧ st ≠ .synReceived)
    (hseg : seg.control ≠ .syn ∧ seg.control ≠ .rst ∧ seg.ackNumber = some p.rcvNxt ∧
      seg.windowLen = p.scaledWindow ∧ seg.maxSegSize = none ∧ seg.windowScale = none) :
    Opening p seg := by
  subst h
  unfold Opening
  split <;> simp_all

/-- Closes a goal with a hypothesis that takes one control flag for another. -/
local macro "flag_absurd" : tactic => `(tactic| first
  | exact absurd (by with_reducible assumption : (Control.fin == Control.syn) = true) (by decide)
  | exact absurd (by with_reducible assumption : (Control.psh == Control.syn) = true) (by decide)
  | exact absurd (by with_reducible assumption : (Control.none == Control.syn) = true) (by decide)
  | exact absurd (by with_reducible assumption : (Control.rst == Control.syn) = true) (by decide)
  | exact absurd rfl (by with_reducible assumption : ¬(Control.syn == Control.syn) = true))

theorem prepare_opening (s : Socket) (cx : Context) :
    ∀ sent, (s.prepare cx).2 = some sent → Opening (s.prepare cx).1 sent.packet.segment := by
  generalize hr : s.prepare cx = r
  apply Id.of_run_eq_wp hr
  vcgen [prepare]
  all_goals ((try intro _ _); rename_i hsent; cases hsent)
  all_goals clear hr
  -- One control flag is not another.
  all_goals try flag_absurd
  all_goals first
    | (with_reducible refine Opening.connected (by assumption) (by decide) ?_
       simp +zetaDelta only [rcvNxt, ne_eq, reduceCtorEq, not_false_eq_true, and_self]
       done)
    -- A keep-alive has no SYN and no RST.
    | (have hk : isKeepAlive = true := by with_reducible assumption
       simp +zetaDelta only [TcpRepr.isEmpty, show (Control.rst == Control.none) = false from rfl,
         show (Control.rst == Control.psh) = false from rfl,
         show (Control.syn == Control.none) = false from rfl,
         show (Control.syn == Control.psh) = false from rfl, Bool.or_false, Bool.and_false,
         Bool.false_and, Bool.false_eq_true] at hk
       done)
    | skip
  all_goals first
    | (with_reducible refine Opening.closed (by assumption) ?_
       simp +zetaDelta only [rcvNxt, and_self, TcpRepr.isEmpty, ↓reduceIte,
         show (Control.rst == Control.none) = false from rfl,
         show (Control.rst == Control.psh) = false from rfl, Bool.or_false, Bool.and_false,
         Bool.false_eq_true]
       done)
    | (with_reducible refine Opening.synSent (by assumption) ?_
       simp +zetaDelta only [and_self, TcpRepr.isEmpty, reduceCtorEq, ↓reduceIte,
         show (Control.syn == Control.none) = false from rfl,
         show (Control.syn == Control.psh) = false from rfl, Bool.or_false, Bool.and_false,
         Bool.false_eq_true]
       done)
    | (with_reducible refine Opening.synReceived (by assumption) ?_
       simp +zetaDelta only [rcvNxt, and_self, TcpRepr.isEmpty, reduceCtorEq, ↓reduceIte,
         show (Control.syn == Control.none) = false from rfl,
         show (Control.syn == Control.psh) = false from rfl, Bool.or_false, Bool.and_false,
         Bool.false_eq_true]
       done)
    | (simp_all +zetaDelta only [beq_self_eq_true, not_true_eq_false, reduceCtorEq, beq_iff_eq]; done)

/-! ## Once connected

`prepare_sendsQueuedData` says that text is the queued bytes at its sequence
number, inside the window. These give the rest. -/

theorem size_getAllocated_le (b : RingBuffer) (off n : Nat) : (b.getAllocated off n).size ≤ n :=
  Nat.le_trans (RingBuffer.size_getAllocated b off n) (Nat.min_le_left _ _)

section
variable {p : Socket} {a : Std.Net.IPAddr} {b c o : Nat}

private theorem effectiveMss_le : p.effectiveMss cx a o ≤ p.remoteMss :=
  Nat.le_trans (Nat.sub_le _ _) (Nat.min_le_right _ _)

private theorem retx_le_mss : min (min (p.effectiveMss cx a o) b) c ≤ p.remoteMss :=
  Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans (Nat.min_le_left _ _) effectiveMss_le)

private theorem data_le_mss : min (min b (p.effectiveMss cx a o)) c ≤ p.remoteMss :=
  Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans (Nat.min_le_right _ _) effectiveMss_le)

private theorem probe_le_mss : min b (p.effectiveMss cx a o) ≤ p.remoteMss :=
  Nat.le_trans (Nat.min_le_right _ _) effectiveMss_le

end

/-- No more text than the peer's MSS allows, but for a keep-alive's octet. -/
theorem prepare_text_le_mss (s : Socket) (cx : Context) :
    ∀ sent, (s.prepare cx).2 = some sent →
      sent.isKeepAlive = true ∨ sent.packet.segment.payload.size ≤ (s.prepare cx).1.remoteMss := by
  generalize hr : s.prepare cx = r
  apply Id.of_run_eq_wp hr
  vcgen [prepare]
  all_goals ((try intro _ _); rename_i hsent; cases hsent)
  all_goals clear hr
  all_goals first
    | exact Or.inl (by with_reducible assumption : isKeepAlive = true)
    | (refine Or.inr ?_
       simp +zetaDelta only [↓reduceIte, Bool.false_eq_true, ByteArray.size_empty, Nat.zero_le]
       first
         | done
         | (with_reducible refine Nat.le_trans (size_getAllocated_le _ _ _) ?_
            first
              | with_reducible exact retx_le_mss
              | with_reducible exact data_le_mss
              | with_reducible exact probe_le_mss))

/-- A zero-window probe carries one octet at most, and its timer has expired. An
aborted socket sends none. -/
theorem prepare_probe (s : Socket) (cx : Context) :
    ∀ sent, (s.prepare cx).2 = some sent → sent.isZeroWindowProbe = false ∨
      sent.packet.segment.control ≠ .fin ∧ sent.packet.segment.payload.size ≤ 1 ∧
        (s.prepare cx).1.timer.shouldZeroWindowProbe cx.now = true ∧
        (s.prepare cx).1.state ≠ .closed := by
  generalize hr : s.prepare cx = r
  apply Id.of_run_eq_wp hr
  vcgen [prepare]
  all_goals ((try intro _ _); rename_i hsent; cases hsent)
  all_goals clear hr
  all_goals first
    | exact Or.inl rfl
    | (have ht := by with_reducible exact ‹(_ && !Socket.owesAck _) = true›
       simp only [Bool.and_eq_true] at ht
       refine Or.inr ⟨?_, ?_, ht.1.2, fun hc => ?_⟩
       · simp +zetaDelta only [reduceCtorEq, not_false_eq_true]
       · simp +zetaDelta only [↓reduceIte]
         first
           | exact Nat.le_refl 1
           | exact Nat.le_trans (size_getAllocated_le _ _ _) (Nat.min_le_left _ _)
       · simp_all only [reduceCtorEq])

private theorem keepAlive_seq {e : Bool} {a q : SeqNum} {d : Decidable (e = true)} (h : e = true) :
    (if e = true then a else q).sub 1 = a.sub 1 := by rw [ite_eq_left h]

/-- A keep-alive goes just before SND.NXT with one octet, and only while nothing
is outstanding. -/
theorem prepare_keepAlive (s : Socket) (cx : Context) :
    ∀ sent, (s.prepare cx).2 = some sent → sent.isKeepAlive = false ∨
      sent.packet.segment.control ≠ .fin ∧ sent.packet.segment.payload.size = 1 ∧
        sent.packet.segment.seqNumber = (s.prepare cx).1.ackSeq.sub 1 ∧
        (s.prepare cx).1.sndMax = (s.prepare cx).1.localSeqNo := by
  generalize hr : s.prepare cx = r
  apply Id.of_run_eq_wp hr
  vcgen [prepare]
  all_goals ((try intro _ _); rename_i hsent; cases hsent)
  all_goals clear hr
  all_goals first
    | exact Or.inl (Bool.eq_false_iff.mpr (by with_reducible assumption : ¬isKeepAlive = true))
    | (have hk : isKeepAlive = true := by with_reducible assumption
       simp +zetaDelta only [Bool.and_eq_true, beq_iff_eq] at hk
       obtain ⟨⟨⟨-, he⟩, -⟩, hn⟩ := hk
       refine Or.inr ⟨?_, ?_, ?_, hn⟩
       · first
           | (simp +zetaDelta only [reduceCtorEq, not_false_eq_true]; done)
           | (simp +zetaDelta only [TcpRepr.isEmpty,
               show (Control.fin == Control.none) = false from rfl,
               show (Control.fin == Control.psh) = false from rfl, Bool.or_false, Bool.and_false,
               Bool.false_eq_true] at he
              done)
       · simp +zetaDelta only; rfl
       · simp +zetaDelta only [TcpRepr.isEmpty, ↓reduceIte] at he ⊢
         exact keepAlive_seq he)

private theorem ackAlone_seq {e : Bool} {a q : SeqNum} {d : Decidable (e = true)} :
    e = false ∨ (if e = true then a else q) = a := by cases e <;> simp

private theorem seq_cases {p : Socket} {e : Bool} {q : SeqNum} {d : Decidable (e = true)}
    (h : q = p.localSeqNo ∨ q = p.remoteLastSeq ∨ q = p.sndMax) :
    (if e = true then p.ackSeq else q) = p.localSeqNo ∨
      (if e = true then p.ackSeq else q) = p.remoteLastSeq ∨
      (if e = true then p.ackSeq else q) = p.sndMax := by
  split
  · unfold ackSeq; split
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  · exact h

/-- A segment starts at SND.UNA, where sending resumes, or at SND.NXT, but for a
keep-alive. -/
theorem prepare_seq (s : Socket) (cx : Context) :
    ∀ sent, (s.prepare cx).2 = some sent → sent.isKeepAlive = true ∨
      sent.packet.segment.seqNumber = (s.prepare cx).1.localSeqNo ∨
      sent.packet.segment.seqNumber = (s.prepare cx).1.remoteLastSeq ∨
      sent.packet.segment.seqNumber = (s.prepare cx).1.sndMax := by
  generalize hr : s.prepare cx = r
  apply Id.of_run_eq_wp hr
  vcgen [prepare]
  all_goals ((try intro _ _); rename_i hsent; cases hsent)
  all_goals clear hr
  all_goals first
    | exact Or.inl (by with_reducible assumption : isKeepAlive = true)
    | (refine Or.inr ?_
       simp +zetaDelta only
       first
         | exact seq_cases (.inl rfl)
         | exact seq_cases (.inr (.inl rfl))
         | exact seq_cases (.inr (.inr rfl)))

/-- An ACK with nothing else in it goes at SND.NXT, or before a zero-window
probe's octet (`ackSeq`). -/
theorem prepare_ackAlone (s : Socket) (cx : Context) :
    ∀ sent, (s.prepare cx).2 = some sent → sent.isKeepAlive = true ∨
      sent.packet.segment.isEmpty = false ∨
        sent.packet.segment.seqNumber = (s.prepare cx).1.ackSeq := by
  generalize hr : s.prepare cx = r
  apply Id.of_run_eq_wp hr
  vcgen [prepare]
  all_goals ((try intro _ _); rename_i hsent; cases hsent)
  all_goals clear hr
  all_goals first
    | exact Or.inl (by with_reducible assumption : isKeepAlive = true)
    | (refine Or.inr ?_
       simp +zetaDelta only [TcpRepr.isEmpty, ↓reduceIte]
       exact ackAlone_seq)

/-- Our FIN goes after the last octet queued, sent before or with the rest of the
text. It goes inside the window, or alone as a zero-window probe. -/
theorem prepare_fin (s : Socket) (cx : Context) :
    ∀ sent, (s.prepare cx).2 = some sent → sent.packet.segment.control ≠ .fin ∨
      let p := (s.prepare cx).1
      let seg := sent.packet.segment
      p.wantsFin = true ∧ sent.isKeepAlive = false ∧
        (seg.seqNumber = p.localSeqNo ∧ 0 + seg.payload.size = p.txBuffer.len ∨
          seg.seqNumber = p.remoteLastSeq ∧ p.flightSize + seg.payload.size = p.txBuffer.len) ∧
        (p.finMayGo = true ∨
          seg.payload.size = 0 ∧ p.timer.shouldZeroWindowProbe cx.now = true) := by
  generalize hr : s.prepare cx = r
  apply Id.of_run_eq_wp hr
  vcgen [prepare]
  all_goals ((try intro _ _); rename_i hsent; cases hsent)
  all_goals clear hr
  all_goals first
    | (refine Or.inl ?_
       simp +zetaDelta only [reduceCtorEq, not_false_eq_true]
       done)
    | flag_absurd
    -- A keep-alive has no FIN.
    | (have hk : isKeepAlive = true := by with_reducible assumption
       simp +zetaDelta only [TcpRepr.isEmpty, show (Control.fin == Control.none) = false from rfl,
         show (Control.fin == Control.psh) = false from rfl, Bool.or_false, Bool.and_false,
         Bool.false_and, Bool.false_eq_true] at hk
       done)
    | (rename_i hlen hf _ hk _
       simp only [Bool.and_eq_true] at hf
       refine Or.inr ⟨hf.1, Bool.eq_false_iff.mpr hk, ?_, ?_⟩
       · have hlen := beq_iff_eq.mp hlen
         simp +zetaDelta only [TcpRepr.isEmpty, show (Control.fin == Control.none) = false from rfl,
           show (Control.fin == Control.psh) = false from rfl, Bool.or_false, Bool.and_false,
           Bool.false_eq_true, ↓reduceIte, true_and] at hlen ⊢
         first
           | exact Or.inl hlen
           | exact Or.inr hlen
       · first
           | exact Or.inl hf.2
           | (have ht := by with_reducible exact ‹(_ && !Socket.owesAck _) = true›
              simp only [Bool.and_eq_true] at ht
              have he := hf.2
              simp only [ByteArray.isEmpty, beq_iff_eq] at he
              exact Or.inr ⟨he, ht.1.2⟩))

end Smollet.TCP.Socket
