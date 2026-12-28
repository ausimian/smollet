import Smollet.Spec.Rfc9293

/-!
# SEGMENT ARRIVES in LISTEN and SYN-SENT, computed

As `Smollet.Spec.Calls` does for the user calls: the successors of
§3.10.7.2 and §3.10.7.3, one lemma for each class of segments, and the step
that sends a segment owed, for the proofs of
`Smollet.TCP.Refinement.ArriveOpen`. Those a relaxation allows are stated
for any `rs` that holds it.
-/

namespace Smollet.Spec

open Tcb (contiguous sendMssOf)

variable {rs : List Relaxation} {t : Tcb} {now : Instant} {p : Packet} {iss : SeqNum}

/-! ## LISTEN (§3.10.7.2) -/

/-- A segment with no SYN, ACK or RST is dropped. -/
theorem step_arrive_listen_other (h : t.state = .listen) (hm : t.localSocket.matches p.dst = true)
    (hr : p.seg.rst = false) (ha : p.seg.ack = none) (hs : p.seg.syn = false) :
    Step rs t ⟨now, .arrive p iss⟩ t := by
  simp [Step, next, Tcb.arrive, Tcb.arriveListen, h, hm, hr, ha, hs]

/-- The TCB a SYN takes LISTEN to. -/
def Tcb.synInListen (rs : List Relaxation) (t : Tcb) (p : Packet) (iss : SeqNum) : Tcb :=
  { t with
    state := .synReceived, localSocket := { t.localSocket with addr := some p.dst.addr },
    remote := some p.src, irs := p.seg.seq, rcvNxt := p.seg.seq.add 1,
    iss, sndUna := iss, sndNxt := iss, synAcked := false, sndWnd := none,
    maxSndWnd := p.seg.wnd.toNat,
    sndMss := sendMssOf rs p.seg p.src.addr, peerScale := p.seg.scale }

theorem step_arrive_listen_syn (h : t.state = .listen) (hm : t.localSocket.matches p.dst = true)
    (hr : p.seg.rst = false) (ha : p.seg.ack = none) (hs : p.seg.syn = true) :
    Step rs t ⟨now, .arrive p iss⟩ (t.synInListen rs p iss) := by
  simp [Step, next, Tcb.arrive, Tcb.arriveListen, Tcb.synInListen, h, hm, hr, ha, hs]

/-! ## SYN-SENT (§3.10.7.3) -/

/-- Whether an ACK is one §3.10.7.3 resets: SEG.ACK =< ISS or SEG.ACK >
SND.NXT. -/
def Tcb.badAck (t : Tcb) (ack : SeqNum) : Bool := SeqNum.sle ack t.iss || SeqNum.slt t.sndNxt ack

/-- An RST with an unacceptable ACK is dropped. -/
theorem step_arrive_synSent_badRst {ack : SeqNum} (h : t.state = .synSent)
    (hm : t.receives p = true) (ha : p.seg.ack = some ack) (hb : t.badAck ack = true)
    (hr : p.seg.rst = true) : Step rs t ⟨now, .arrive p iss⟩ t := by
  simp only [Tcb.badAck] at hb
  simp [Step, next, Tcb.arrive, Tcb.arriveSynSent, h, hm, ha, hb, hr]

/-- Any other unacceptable ACK owes a reset. -/
theorem step_arrive_synSent_badAck {ack : SeqNum} (h : t.state = .synSent)
    (hm : t.receives p = true) (ha : p.seg.ack = some ack) (hb : t.badAck ack = true)
    (hr : p.seg.rst = false) : Step rs t ⟨now, .arrive p iss⟩ (t.owe (p.resetFor ack)) := by
  simp only [Tcb.badAck] at hb
  simp [Step, next, Tcb.arrive, Tcb.arriveSynSent, h, hm, ha, hb, hr]

/-- An RST with no ACK is dropped. -/
theorem step_arrive_synSent_rstNoAck (h : t.state = .synSent) (hm : t.receives p = true)
    (ha : p.seg.ack = none) (hr : p.seg.rst = true) : Step rs t ⟨now, .arrive p iss⟩ t := by
  simp [Step, next, Tcb.arrive, Tcb.arriveSynSent, h, hm, ha, hr]

/-- An RST that acknowledges our SYN deletes the TCB. -/
theorem step_arrive_synSent_rst {ack : SeqNum} (h : t.state = .synSent)
    (hm : t.receives p = true) (ha : p.seg.ack = some ack) (hb : t.badAck ack = false)
    (hr : p.seg.rst = true) : Step rs t ⟨now, .arrive p iss⟩ t.deleted := by
  simp only [Tcb.badAck] at hb
  simp [Step, next, Tcb.arrive, Tcb.arriveSynSent, h, hm, ha, hb, hr]

/-- A segment with neither SYN nor RST, and no unacceptable ACK, is dropped. -/
theorem step_arrive_synSent_other (h : t.state = .synSent) (hm : t.receives p = true)
    (hb : ∀ ack, p.seg.ack = some ack → t.badAck ack = false) (hr : p.seg.rst = false)
    (hs : p.seg.syn = false) : Step rs t ⟨now, .arrive p iss⟩ t := by
  cases ha : p.seg.ack with
  | none => simp [Step, next, Tcb.arrive, Tcb.arriveSynSent, h, hm, ha, hr, hs]
  | some ack =>
    have hb := hb ack ha
    simp only [Tcb.badAck] at hb
    simp [Step, next, Tcb.arrive, Tcb.arriveSynSent, h, hm, ha, hb, hr, hs]

/-- What a SYN sets in SYN-SENT, with its ACK or without. -/
def Tcb.synInSynSent (rs : List Relaxation) (t : Tcb) (p : Packet) : Tcb :=
  { t with irs := p.seg.seq, rcvNxt := p.seg.seq.add 1,
           sndMss := sendMssOf rs p.seg p.src.addr, peerScale := p.seg.scale }

/-- A bare SYN is a simultaneous open. Its text may be dropped. -/
theorem step_arrive_synSent_syn (h : t.state = .synSent) (hm : t.receives p = true)
    (ha : p.seg.ack = none) (hr : p.seg.rst = false) (hs : p.seg.syn = true) :
    Step rs t ⟨now, .arrive p iss⟩
      ({ t.synInSynSent rs p with state := .synReceived }.takeWindow p.seg.wnd.toNat p.seg.seq
        t.iss) := by
  simp only [Step, next, Tcb.arrive, Tcb.arriveSynSent, Tcb.synInSynSent, h, hm, ha, hr, hs]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split <;> simp

/-- Our SYN is acknowledged: ESTABLISHED. With nothing held at RCV.NXT, and by
`synAckTextDropped` (ADR 0020), nothing is received. -/
theorem step_arrive_synSent_synAck {ack : SeqNum} (hrs : rs.contains .synAckTextDropped = true)
    (h : t.state = .synSent) (hm : t.receives p = true) (ha : p.seg.ack = some ack)
    (hb : t.badAck ack = false) (hr : p.seg.rst = false) (hs : p.seg.syn = true)
    (hf : p.seg.fin = false) (hh : contiguous t.held = ([], t.held)) :
    Step rs t ⟨now, .arrive p iss⟩
      ({ t.synInSynSent rs p with
          state := .established, sndUna := ack, synAcked := true,
          sendQueue := t.sendQueue.drop (SeqNum.dist (t.iss.add 1) ack) }.takeWindow
        p.seg.wnd.toNat p.seg.seq ack) := by
  simp only [Tcb.badAck] at hb
  have hrs : .synAckTextDropped ∈ rs := by simpa using hrs
  simp [Step, next, Tcb.arrive, Tcb.arriveSynSent, Tcb.synInSynSent, h, hm, ha, hb, hr, hs, hrs,
    Tcb.andThen, Tcb.trim, Tcb.takeWindow, Tcb.processText, Tcb.processFin, State.takesText,
    Tcb.deliver, Tcb.overlays, Tcb.overlay, Tcb.overwrite, hh, hf, Tcb.Phase.tcb, SeqNum.add_zero,
    SeqNum.sle_refl, SeqNum.dist_self]

/-! ## Sending a segment owed -/

/-- A segment just owed may be sent, whatever else was owed. -/
theorem step_transmit_owed {q : Packet} (hp : p.pays q = true) :
    ∃ owed, Step rs (t.owe q) ⟨now, .transmit p⟩ { t with owed } := by
  have hf : ((t.owe q).owed.find? p.pays).isSome = true := by
    simp [Tcb.owe, List.find?_append, hp]
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hf
  refine ⟨(t.owe q).owed.erase r, ?_⟩
  simp only [Step, next, Tcb.transmit, hr]
  exact List.mem_append_left _ (by simp [Tcb.owe])

end Smollet.Spec
