import Smollet.Storage.AssemblerCovers
import Smollet.TCP.Refinement.Parts

/-!
# Receiving text

`Socket.receive` takes a segment's text as the spec's seventh step does
(`Spec.Tcb.processText`, RFC 9293 §3.10.7.4). The engine keeps the octets held
out of order in the receive buffer's free space, and the assembler records
where they are. The spec keeps them in a list, `Tcb.held`, which
`Socket.heldOctets` reads out of the engine.

`receive_mem_processText` is the result: from a TCB that holds what the socket
does, `processText` allows the TCB that holds what `receive` leaves. The engine
does one of three things.

- It writes the text over the octets held and queues what is then contiguous.
  The spec calls this `overwrite`, one of the choices in `overlays`
  (`overwrite_mem_overlays`), followed by `contiguous`
  (`contiguous_overwrite_heldOctets`).
- It refuses the text, because the assembler has no room for another range.
  This happens only to text past RCV.NXT (`Assembler.addThenRemoveFront_error`),
  which the spec lets a receiver drop.
- There is no text, and it does nothing.

`queuedBy` is how far RCV.NXT moves. `finInOrder` tests the peer's FIN against
RCV.NXT moved that far (`finInOrder_eq`), as `processFin` does.
-/

namespace Smollet.Spec.Tcb

/-! ## The spec's list of octets -/

/-- The octet at offset `o` once `bytes` replace what was held at `off`. An
octet not yet received is `some none`, and `none` is past the end. -/
theorem getElem?_overwrite {held : List (Option UInt8)} {off : Nat} {bytes : List UInt8}
    (hb : bytes ≠ []) (o : Nat) :
    (overwrite held off bytes)[o]? =
      if off ≤ o ∧ o < off + bytes.length then some bytes[o - off]?
      else if o < held.length then held[o]?
      else if o < off then some none else none := by
  simp only [overwrite, List.isEmpty_iff, hb, ↓reduceIte, List.getElem?_append, List.length_append,
    List.length_take, List.length_map, List.length_replicate, List.getElem?_take,
    List.getElem?_drop, List.getElem?_map, List.getElem?_replicate]
  by_cases h₁ : off ≤ o ∧ o < off + bytes.length
  · rw [ite_eq_left h₁, ite_eq_left (by omega), ite_eq_right (by omega),
      show o - min off (held.length + (off - held.length)) = o - off by omega,
      List.getElem?_eq_getElem (by omega)]
    rfl
  · rw [ite_eq_right h₁]
    by_cases h₂ : o < off
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left h₂]
      by_cases h₃ : o < held.length
      · rw [ite_eq_left h₃, ite_eq_left h₃]
      · rw [ite_eq_right h₃, ite_eq_right h₃, ite_eq_left (by omega), ite_eq_left h₂]
    · rw [ite_eq_right (by omega), show off + bytes.length +
        (o - (min off (held.length + (off - held.length)) + bytes.length)) = o by omega]
      by_cases h₃ : o < held.length
      · rw [ite_eq_left h₃, ite_eq_left h₃]
      · rw [ite_eq_right h₃, ite_eq_right h₃, ite_eq_right (by omega), ite_eq_right h₂]

/-- Replacing the octets held is one of the choices the spec allows. -/
theorem overwrite_mem_overlays (held : List (Option UInt8)) (off : Nat) (bytes : List UInt8) :
    overwrite held off bytes ∈ overlays held off bytes := by
  simp only [overlays]
  split
  · rename_i h
    simp [eq_of_beq h]
  · simp

/-- Octets received at the front are all taken off by `contiguous`. -/
theorem contiguous_append (ready : List UInt8) (rest : List (Option UInt8)) :
    contiguous (ready.map some ++ rest) =
      (ready ++ (contiguous rest).1, (contiguous rest).2) := by
  induction ready with
  | nil => rfl
  | cons b bs ih => simp only [List.map_cons, List.cons_append, contiguous, ih]

end Smollet.Spec.Tcb

namespace Smollet.TCP.Socket

open Smollet.Storage
open Smollet.Spec (Tcb)

variable {s : Socket} {cx : Context} {src dst : Std.Net.IPAddr} {repr : Wire.TcpRepr}
  {payload : ByteArray} {offset : Nat}

/-! ## The octets the engine holds -/

theorem length_heldOctets (s : Socket) :
    s.heldOctets.length = Assembler.reach s.assembler.contigs := by
  simp only [heldOctets, List.length_map, List.length_range, Assembler.ranges_end]

/-- An offset the assembler covers holds the byte in the receive buffer's free
space there. -/
theorem heldOctets_of_covers {o : Nat} (h : Assembler.Covers s.assembler.contigs o)
    (ho : o < Assembler.reach s.assembler.contigs) :
    s.heldOctets[o]? = some (s.rxBuffer.getUnallocated o 1).toList.head? := by
  simp only [heldOctets, Assembler.ranges_end, List.getElem?_map, List.getElem?_range ho,
    Option.map_some, (Assembler.ranges_any _ _).mpr h, ↓reduceIte]

/-- An offset in one of the assembler's holes holds nothing yet. -/
theorem heldOctets_of_not_covers {o : Nat} (h : ¬ Assembler.Covers s.assembler.contigs o)
    (ho : o < Assembler.reach s.assembler.contigs) : s.heldOctets[o]? = some none := by
  simp only [heldOctets, Assembler.ranges_end, List.getElem?_map, List.getElem?_range ho,
    Option.map_some]
  rw [ite_eq_right (mt (Assembler.ranges_any _ _).mp h)]

/-- Nothing held is at RCV.NXT: the assembler keeps a hole before every
range. -/
theorem contiguous_heldOctets (h : s.assembler.wellFormed = true) :
    Tcb.contiguous s.heldOctets = ([], s.heldOctets) := by
  have h0 (ho : 0 < Assembler.reach s.assembler.contigs) : s.heldOctets[0]? = some none := by
    refine heldOctets_of_not_covers ?_ ho
    have hc := ((Assembler.wellFormed_iff _).mp h).2
    cases hcs : s.assembler.contigs with
    | nil => simp
    | cons c rest =>
      have := (hc c (by simp [hcs])).2
      simp only [Assembler.covers_cons, Contig.total]
      omega
  rw [← length_heldOctets] at h0
  cases hh : s.heldOctets with
  | nil => rfl
  | cons a rest =>
    simp only [hh, List.length_cons, Nat.zero_lt_succ, List.getElem?_cons_zero,
      Option.some.injEq, forall_const] at h0
    subst h0
    rfl

/-! ## Text that is taken -/

/-- Writing the text into the free space and queuing what the assembler says is
contiguous does what the spec's `overwrite` and `contiguous` do. `s'` is the
socket after both. -/
theorem contiguous_overwrite_heldOctets {s' : Socket} {n : Nat}
    (hrx : s.rxBuffer.wellFormed = true) (hwf : s.assembler.wellFormed = true)
    (hf : s.assemblerFitsWindow = true) (hs : payload.size ≠ 0)
    (hfit : offset + payload.size ≤ s.rxBuffer.window)
    (hok : s.assembler.addThenRemoveFront offset payload.size = .ok (s'.assembler, n))
    (hrx' : s'.rxBuffer = (s.rxBuffer.writeUnallocated offset payload).1.enqueueUnallocated n) :
    ∃ ready : List UInt8,
      Tcb.contiguous (Tcb.overwrite s.heldOctets offset payload.bytes) = (ready, s'.heldOctets) ∧
        s'.rxBuffer.contents.bytes = s.rxBuffer.contents.bytes ++ ready ∧ ready.length = n := by
  obtain ⟨hfront, hrest, hreach⟩ :=
    Assembler.addThenRemoveFront_covers (Nat.pos_of_ne_zero hs) hok
  have hr : Assembler.reach s.assembler.contigs ≤ s.rxBuffer.window :=
    (assemblerFitsWindow_iff s).mp hf
  have hw := RingBuffer.window_writeUnallocated s.rxBuffer offset payload
  obtain ⟨ready, hready, hlen, hget⟩ := RingBuffer.contents_enqueueUnallocated
    (RingBuffer.wellFormed_writeUnallocated hrx offset payload) (n := n) (by omega)
  have hbytes : payload.bytes ≠ [] := by
    rw [← List.length_pos_iff, ByteArray.length_bytes]; omega
  -- What the spec holds at an offset that is covered once the text is written.
  have key (o : Nat) (ho : o < max (Assembler.reach s.assembler.contigs) (offset + payload.size))
      (hc : Assembler.Covers s.assembler.contigs o ∨ offset ≤ o ∧ o < offset + payload.size) :
      (Tcb.overwrite s.heldOctets offset payload.bytes)[o]? =
        some ((s.rxBuffer.writeUnallocated offset payload).1.getUnallocated o 1).toList.head? := by
    rw [Tcb.getElem?_overwrite hbytes, ByteArray.length_bytes,
      RingBuffer.getUnallocated_writeUnallocated hrx hfit (by omega), length_heldOctets]
    by_cases hin : offset ≤ o ∧ o < offset + payload.size
    · rw [ite_eq_left hin, ite_eq_left hin]
    · have hc := hc.resolve_right hin
      have ho' := Assembler.lt_reach_of_covers hc
      rw [ite_eq_right hin, ite_eq_right hin, ite_eq_left ho', heldOctets_of_covers hc ho']
  have hover : Tcb.overwrite s.heldOctets offset payload.bytes =
      ready.map some ++ s'.heldOctets := by
    apply List.ext_getElem?
    intro o
    rw [List.getElem?_append, List.length_map, hlen]
    by_cases hon : o < n
    · rw [ite_eq_left hon, key o (by omega) (hfront o hon), List.getElem?_map, ← hget o hon,
        List.getElem?_eq_getElem (by omega)]
      rfl
    · rw [ite_eq_right hon]
      have ho : o - n + n = o := by omega
      by_cases hor : o - n < Assembler.reach s'.assembler.contigs
      · by_cases hc : Assembler.Covers s'.assembler.contigs (o - n)
        · have hc' := (hrest _).mp hc
          rw [ho] at hc'
          rw [heldOctets_of_covers hc hor, key o (by omega) hc', hrx',
            RingBuffer.getUnallocated_enqueueUnallocated (by omega), ho]
        · have hc' := mt (hrest _).mpr hc
          rw [ho, not_or] at hc'
          rw [heldOctets_of_not_covers hc hor, Tcb.getElem?_overwrite hbytes,
            ByteArray.length_bytes, ite_eq_right hc'.2, length_heldOctets]
          split
          · exact heldOctets_of_not_covers hc'.1 (by assumption)
          · rw [ite_eq_left (by omega)]
      · rw [List.getElem?_eq_none (l := s'.heldOctets) (by rw [length_heldOctets]; omega),
          Tcb.getElem?_overwrite hbytes, ByteArray.length_bytes, length_heldOctets,
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  refine ⟨ready, ?_, ?_, hlen⟩
  · rw [hover, Tcb.contiguous_append,
      contiguous_heldOctets (Assembler.wellFormed_addThenRemoveFront hwf hok), List.append_nil]
  · rw [hrx', hready, RingBuffer.contents_writeUnallocated hrx hfit]

/-! ## `receive` -/

/-- How many octets `receive` queues, and so how far it moves RCV.NXT. None are
queued when the assembler refuses the text. -/
def queuedBy (s : Socket) (payload : ByteArray) (offset : Nat) : Nat :=
  match s.assembler.addThenRemoveFront offset payload.size with
  | .ok (_, n) => n
  | .error _ => 0

/-- The FIN is taken if it is the peer's first and lies at RCV.NXT once
`receive` has queued the segment's text. -/
theorem finInOrder_eq (s : Socket) (repr : Wire.TcpRepr) (payload : ByteArray) (offset : Nat) :
    s.finInOrder repr payload offset =
      (!s.rxFinReceived &&
        repr.seqNumber.add repr.payload.size == s.rcvNxt.add (s.queuedBy payload offset)) := rfl

/-- `queuedBy` depends on the assembler alone, which the steps between
`finInOrder` and `receive` leave as it was. -/
theorem queuedBy_congr {s' : Socket} (h : s'.assembler = s.assembler) :
    s'.queuedBy payload offset = s.queuedBy payload offset := by
  simp only [queuedBy, h]

theorem receive_of_empty (h : payload.size = 0) :
    s.receive cx src dst repr payload offset = (s, none) := by
  simp [receive, h]

/-- Text the assembler refuses is dropped, and answered with an ACK. -/
theorem receive_of_error {e : TooManyHoles} (hs : payload.size ≠ 0)
    (h : s.assembler.addThenRemoveFront offset payload.size = .error e) :
    s.receive cx src dst repr payload offset = s.ackReply cx src dst repr := by
  simp only [receive, beq_iff_eq, hs, ↓reduceIte, h]

/-- The assembler and the receive buffer that `receive` leaves when it takes the
text. The sequence number the buffer starts at stays. -/
theorem receive_of_ok {a' : Assembler} {n : Nat} (hs : payload.size ≠ 0)
    (h : s.assembler.addThenRemoveFront offset payload.size = .ok (a', n)) :
    (s.receive cx src dst repr payload offset).1.assembler = a' ∧
      (s.receive cx src dst repr payload offset).1.rxBuffer =
        (s.rxBuffer.writeUnallocated offset payload).1.enqueueUnallocated n ∧
      (s.receive cx src dst repr payload offset).1.remoteSeqNo = s.remoteSeqNo := by
  have h0 (b : RingBuffer) : (if n != 0 then b.enqueueUnallocated n else b) =
      b.enqueueUnallocated n := by
    split
    · rfl
    · rename_i hn
      obtain rfl : n = 0 := by simpa using hn
      simp [RingBuffer.enqueueUnallocated]
  simp only [receive, beq_iff_eq, hs, ↓reduceIte, h, h0]
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl⟩

/-- What `receive` leaves, in the spec's terms. The spec chooses `held`: either
the text replaces what was held, or the text is dropped, which only text past
RCV.NXT is. `contiguous` then gives the octets that are queued and those that
are still held.

The assembler must have room for one range (`hcap`). With room for none it
refuses even the text at RCV.NXT. -/
theorem receive_text (hrx : s.rxBuffer.wellFormed = true) (hwf : s.assembler.wellFormed = true)
    (hf : s.assemblerFitsWindow = true) (hcap : 0 < s.assembler.capacity)
    (hfit : payload.size = 0 ∨ offset + payload.size ≤ s.rxBuffer.window) :
    ∃ held, (held = Tcb.overwrite s.heldOctets offset payload.bytes ∨
        held = s.heldOctets ∧ payload.size ≠ 0 ∧ offset ≠ 0) ∧
      (s.receive cx src dst repr payload offset).1.rxBuffer.contents.bytes =
        s.rxBuffer.contents.bytes ++ (Tcb.contiguous held).1 ∧
      (s.receive cx src dst repr payload offset).1.heldOctets = (Tcb.contiguous held).2 ∧
      s.queuedBy payload offset = (Tcb.contiguous held).1.length := by
  by_cases hs : payload.size = 0
  · have hb : payload.bytes = [] := by
      rw [← List.length_eq_zero_iff, ByteArray.length_bytes, hs]
    refine ⟨s.heldOctets, .inl (by simp [Tcb.overwrite, hb]), ?_⟩
    rw [receive_of_empty hs, contiguous_heldOctets hwf, queuedBy, hs,
      Assembler.addThenRemoveFront_zero hwf]
    simp
  · cases h : s.assembler.addThenRemoveFront offset payload.size with
    | error e =>
      refine ⟨s.heldOctets, .inr ⟨rfl, hs, Assembler.addThenRemoveFront_error hcap h⟩, ?_⟩
      have hh : (s.ackReply cx src dst repr).1.heldOctets = s.heldOctets := rfl
      rw [receive_of_error hs h, hh, contiguous_heldOctets hwf, queuedBy, h]
      simp [ackReply_fst]
    | ok r =>
      obtain ⟨a', n⟩ := r
      obtain ⟨ha, hb, -⟩ := receive_of_ok (cx := cx) (src := src) (dst := dst) (repr := repr) hs h
      obtain ⟨ready, h₁, h₂, h₃⟩ := contiguous_overwrite_heldOctets hrx hwf hf hs
        (hfit.resolve_left hs) (ha ▸ h) hb
      refine ⟨_, .inl rfl, ?_⟩
      rw [h₁, h₂, queuedBy, h]
      exact ⟨rfl, rfl, h₃.symm⟩

/-- The spec's seventh step allows what `receive` does. If the TCB holds the
octets the socket does and `tr` carries the same text, one of the successors
`processText` lists holds the octets `receive` leaves, with RCV.NXT moved over
those queued and the window's right edge where it was. -/
theorem receive_mem_processText {t : Tcb} {tr : Spec.Tcb.Trimmed}
    (hrx : s.rxBuffer.wellFormed = true) (hwf : s.assembler.wellFormed = true)
    (hf : s.assemblerFitsWindow = true) (hcap : 0 < s.assembler.capacity)
    (hfit : payload.size = 0 ∨ offset + payload.size ≤ s.rxBuffer.window)
    (ht : t.state.takesText = true) (hrec : t.received = s.rxBuffer.contents.bytes)
    (hheld : t.held = s.heldOctets) (hoff : tr.off = offset) (htext : tr.text = payload.bytes) :
    .more { t with
      received := (s.receive cx src dst repr payload offset).1.rxBuffer.contents.bytes
      held := (s.receive cx src dst repr payload offset).1.heldOctets
      rcvNxt := t.rcvNxt.add (s.queuedBy payload offset)
      rcvWnd := t.rcvWnd - s.queuedBy payload offset } ∈ t.processText tr := by
  obtain ⟨held, hh, h₁, h₂, h₃⟩ := receive_text (cx := cx) (src := src) (dst := dst)
    (repr := repr) hrx hwf hf hcap hfit
  rw [h₁, h₂, h₃, ← hrec]
  simp only [Tcb.processText, ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hheld, hoff, htext]
  rcases hh with rfl | ⟨rfl, hs, h0⟩
  · have hm : Tcb.Phase.more (Tcb.deliver { t with
        held := Tcb.overwrite s.heldOctets offset payload.bytes }) ∈
        (Tcb.overlays s.heldOctets offset payload.bytes).map fun held =>
          .more (Tcb.deliver { t with held }) :=
      List.mem_map_of_mem (Tcb.overwrite_mem_overlays ..)
    split
    · exact hm
    · exact List.mem_append_left _ hm
  · have hb : payload.bytes.isEmpty = false := by
      rw [Bool.eq_false_iff, ne_eq, List.isEmpty_iff, ← List.length_eq_zero_iff,
        ByteArray.length_bytes]
      exact hs
    rw [ite_eq_right (by simp [h0, hb])]
    apply List.mem_append_right
    rw [contiguous_heldOctets hwf, ← hheld]
    simp [SeqNum.add_zero]

/-- `receive` moves RCV.NXT over the octets it queues. -/
theorem receive_rcvNxt (hwf : s.assembler.wellFormed = true) (hf : s.assemblerFitsWindow = true)
    (hfit : payload.size = 0 ∨ offset + payload.size ≤ s.rxBuffer.window) :
    (s.receive cx src dst repr payload offset).1.rcvNxt =
      s.rcvNxt.add (s.queuedBy payload offset) := by
  by_cases hs : payload.size = 0
  · rw [receive_of_empty hs, queuedBy, hs, Assembler.addThenRemoveFront_zero hwf]
    exact (SeqNum.add_zero _).symm
  · cases h : s.assembler.addThenRemoveFront offset payload.size with
    | error e =>
      rw [receive_of_error hs h, queuedBy, h]
      exact (SeqNum.add_zero _).symm
    | ok r =>
      obtain ⟨a', n⟩ := r
      obtain ⟨-, hb, hq⟩ := receive_of_ok (cx := cx) (src := src) (dst := dst) (repr := repr) hs h
      have hreach := Assembler.addThenRemoveFront_reach h
      have hr := (assemblerFitsWindow_iff s).mp hf
      have hn : min n (s.rxBuffer.writeUnallocated offset payload).1.window = n := by
        rw [RingBuffer.window_writeUnallocated]; omega
      simp only [rcvNxt, hb, hq, RingBuffer.len_enqueueUnallocated, hn,
        RingBuffer.len_writeUnallocated, SeqNum.add_add, queuedBy, h]

end Smollet.TCP.Socket
