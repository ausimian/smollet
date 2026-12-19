import Smollet.Wire.IPv4

/-!
# ICMPv4 messages

Mirrors smoltcp 0.14.0's `wire::icmpv4::Repr`: echo request and reply,
destination unreachable and time exceeded. Parsing:

- requires the 8-byte header and a valid checksum (always verified),
- accepts an echo request or reply only with code 0, and a destination
  unreachable or time exceeded message with any code,
- rejects every other type.

Quirks kept from smoltcp:

- The packet quoted in an error message is checked with
  `Ipv4Packet::new_checked`, which wants the whole packet its length field
  describes. The usual quote, a header and the first 8 bytes of a longer
  packet, is therefore rejected; only a complete one parses. The quote's
  version and checksum are not checked, and it may be a fragment.
- The quoted header's `payloadLen` is the length of the quoted bytes after
  it, not its length field.
- Emitting an error message writes the quoted header afresh with
  `Ipv4Repr.emit` (no options, DF set, identification 0), with its length
  field from `payloadLen`, which may exceed the quoted bytes. smoltcp's
  protocol-unreachable reply relies on this: it quotes at most 528 bytes but
  keeps the original length.

`parse_emit` proves that parsing an emitted message recovers it, for echo
messages always and for error messages whose quote is complete.
-/

namespace Smollet.Wire

open Std.Net (IPv4Addr)
open Checksum

-- Codes of a destination unreachable message: smoltcp's
-- `Icmpv4DstUnreachable`, kept as the byte on the wire.
namespace DstUnreachable
def protoUnreachable : UInt8 := 2
def portUnreachable : UInt8 := 3
def fragRequired : UInt8 := 4
end DstUnreachable

/-- An ICMPv4 message. Mirrors smoltcp's `icmpv4::Repr`; the codes of error
messages are the bytes on the wire, where smoltcp has enums with an
`Unknown` case. -/
inductive Icmpv4Repr where
  | echoRequest (ident seqNo : UInt16) (data : ByteArray)
  | echoReply (ident seqNo : UInt16) (data : ByteArray)
  | dstUnreachable (reason : UInt8) (header : Ipv4Repr) (data : ByteArray)
  | timeExceeded (reason : UInt8) (header : Ipv4Repr) (data : ByteArray)
  deriving Inhabited

namespace Icmpv4Repr

/-- `ByteArray` has no `DecidableEq`; compare the bytes. -/
instance : BEq Icmpv4Repr where
  beq
    | .echoRequest i s d, .echoRequest i' s' d' => i == i' && s == s' && d.data == d'.data
    | .echoReply i s d, .echoReply i' s' d' => i == i' && s == s' && d.data == d'.data
    | .dstUnreachable r h d, .dstUnreachable r' h' d' => r == r' && h == h' && d.data == d'.data
    | .timeExceeded r h d, .timeExceeded r' h' d' => r == r' && h == h' && d.data == d'.data
    | _, _ => false

/-- The type and code bytes. -/
def typeCode : Icmpv4Repr → UInt8 × UInt8
  | .echoRequest .. => (8, 0)
  | .echoReply .. => (0, 0)
  | .dstUnreachable reason .. => (3, reason)
  | .timeExceeded reason .. => (11, reason)

/-- The bytes between the checksum and the data: identifier and sequence
number, or four unused bytes and the quoted header. -/
def fields : Icmpv4Repr → List UInt8
  | .echoRequest ident seqNo _ | .echoReply ident seqNo _ => u16Bytes ident ++ u16Bytes seqNo
  | .dstUnreachable _ header _ | .timeExceeded _ header _ => [0, 0, 0, 0] ++ header.headerBytes

/-- The data: an echo's payload, or the bytes quoted after the header. -/
def data : Icmpv4Repr → ByteArray
  | .echoRequest _ _ d | .echoReply _ _ d | .dstUnreachable _ _ d | .timeExceeded _ _ d => d

/-- The message's length: smoltcp's `buffer_len`. -/
def bufferLen (r : Icmpv4Repr) : Nat := 4 + r.fields.length + r.data.size

/-- The checksum: the complement of the sum with the field zeroed. -/
def checksum (r : Icmpv4Repr) : UInt16 :=
  ~~~ ofSum (sumWords ([r.typeCode.1, r.typeCode.2] ++ [0, 0] ++ r.fields)
    + sumFrom r.data r.data.size 0 0)

/-- Emit the message, checksum filled. -/
def emit (r : Icmpv4Repr) : ByteArray :=
  ofBytes ([r.typeCode.1, r.typeCode.2] ++ u16Bytes r.checksum ++ r.fields) ++ r.data

/-- Parse a quoted packet as smoltcp's `Ipv4Packet::new_checked` and the
fields it reads: the header, and the bytes after it. -/
def parseQuoted (d : ByteArray) : Except ParseError (Ipv4Repr × ByteArray) := do
  let len := d.size
  if len < 20 then throw .truncated
  let hl := ((rd8 d 0).toNat % 16) * 4
  let total := (rd16 d 2).toNat
  if len < hl then throw .truncated
  if total < hl then throw .malformed
  if len < total then throw .truncated
  if hl < 20 then throw .malformed
  let payload := d.extract hl len
  -- RFC 792 quotes exactly 8 bytes of the payload; smoltcp wants at least 8.
  if payload.size < 8 then throw .truncated
  return ({ src := rdAddr d 12, dst := rdAddr d 16, protocol := ⟨rd8 d 9⟩,
            payloadLen := payload.size, hopLimit := rd8 d 8 }, payload)

/-- Parse a message. -/
def parse (b : ByteArray) : Except ParseError Icmpv4Repr := do
  if b.size < 8 then throw .truncated
  if Checksum.data b != 0xFFFF then throw .badChecksum
  let ty := rd8 b 0
  let code := rd8 b 1
  let rest := b.extract 8 b.size
  if ty == 8 && code == 0 then return .echoRequest (rd16 b 4) (rd16 b 6) rest
  if ty == 0 && code == 0 then return .echoReply (rd16 b 4) (rd16 b 6) rest
  if ty == 3 then
    let (header, data) ← parseQuoted rest
    return .dstUnreachable code header data
  if ty == 11 then
    let (header, data) ← parseQuoted rest
    return .timeExceeded code header data
  throw .unsupported

/-! ## Round trip -/

/-- A message that can be emitted faithfully: an error message's quote is
complete, at least 8 bytes long, and short enough for its length field. -/
def WellFormed : Icmpv4Repr → Prop
  | .echoRequest .. | .echoReply .. => True
  | .dstUnreachable _ header data | .timeExceeded _ header data =>
    header.WellFormed ∧ header.payloadLen = data.size ∧ 8 ≤ data.size

theorem length_fields_even (r : Icmpv4Repr) : r.fields.length % 2 = 0 := by
  cases r <;> simp [fields, u16Bytes, Ipv4Repr.length_headerBytes]

theorem length_fields_ge (r : Icmpv4Repr) : 4 ≤ r.fields.length := by
  cases r <;> simp [fields, u16Bytes, Ipv4Repr.length_headerBytes]

theorem bytes_emit (r : Icmpv4Repr) :
    r.emit.bytes = [r.typeCode.1, r.typeCode.2] ++ u16Bytes r.checksum ++ r.fields ++
      r.data.bytes := by
  simp [emit]

theorem size_emit (r : Icmpv4Repr) : r.emit.size = 4 + r.fields.length + r.data.size := by
  simp [emit, u16Bytes]; omega

theorem verify_emit (r : Icmpv4Repr) : Checksum.data r.emit = 0xFFFF := by
  apply UInt16.toNat_inj.mp
  rw [Checksum.toNat_data, List.take_of_length_le (by simp)]
  have hpre : [r.typeCode.1, r.typeCode.2].length % 2 = 0 := by simp
  have hz : ([r.typeCode.1, r.typeCode.2] ++ [0, 0] ++ r.fields).length % 2 = 0 := by
    have := length_fields_even r; simp; omega
  have hc : r.checksum = ~~~ ofSum (sumWords ([r.typeCode.1, r.typeCode.2] ++ [0, 0] ++
      (r.fields ++ r.data.bytes))) := by
    rw [checksum, sumFrom_full, ← sumWords_append hz]; simp
  have := Checksum.verify_fill [r.typeCode.1, r.typeCode.2] (r.fields ++ r.data.bytes) hpre
  rw [← hc] at this
  rw [bytes_emit]; simpa using this

theorem rd8_emit_lt (r : Icmpv4Repr) (i : Nat) (hi : i < 4 + r.fields.length) :
    rd8 r.emit i = ([r.typeCode.1, r.typeCode.2] ++ u16Bytes r.checksum ++ r.fields).getD i 0 := by
  rw [rd8_eq_getD, bytes_emit, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp [u16Bytes]; omega)]

theorem extract_emit (r : Icmpv4Repr) :
    r.emit.extract 8 r.emit.size = ofBytes (r.fields.drop 4) ++ r.data := by
  apply ByteArray.eq_of_bytes
  have := length_fields_ge r
  rw [ByteArray.bytes_extract, bytes_emit,
    List.take_of_length_le (by simp [size_emit, u16Bytes]; omega)]
  have e : [r.typeCode.1, r.typeCode.2] ++ u16Bytes r.checksum ++ r.fields ++ r.data.bytes =
      ([r.typeCode.1, r.typeCode.2] ++ u16Bytes r.checksum ++ r.fields.take 4) ++
        (r.fields.drop 4 ++ r.data.bytes) := by
    simp only [List.append_assoc]; rw [← List.append_assoc (r.fields.take 4), List.take_append_drop]
  rw [e, List.drop_append_of_le_length (by simp [u16Bytes]; omega),
    List.drop_of_length_le (by simp [u16Bytes]; omega)]
  simp

theorem parseQuoted_emit (h : Ipv4Repr) (d : ByteArray) (hwf : h.WellFormed)
    (hlen : h.payloadLen = d.size) (h8 : 8 ≤ d.size) :
    parseQuoted (h.emit d) = .ok (h, d) := by
  have h2 := Ipv4Repr.emit_totalLen h d hwf
  rw [hlen] at h2
  have hs := Ipv4Repr.size_emit h d
  simp only [parseQuoted, hs, Ipv4Repr.emit_verIhl, h2, Ipv4Repr.emit_hopLimit,
    Ipv4Repr.emit_protocol, Ipv4Repr.emit_src, Ipv4Repr.emit_dst]
  have e1 : ((0x45 : UInt8).toNat % 16) * 4 = 20 := by decide
  simp only [e1, Ipv4Repr.emit_payload]
  simp only [show ¬ (20 + d.size < 20) by omega, show ¬ (20 + d.size < 20 + d.size) by omega,
    show ¬ (d.size < 8) by omega, show ¬ (20 < 20) by omega, ↓reduceIte]
  rcases h with ⟨src, dst, ⟨proto⟩, plen, hop⟩
  simp only at hlen
  subst hlen
  rfl

theorem parse_emit (r : Icmpv4Repr) (hwf : r.WellFormed) : parse r.emit = .ok r := by
  have hsize := size_emit r
  have hge := length_fields_ge r
  have hcs := verify_emit r
  have hx := extract_emit r
  have rd := rd8_emit_lt r
  cases r with
  | echoRequest ident seqNo d =>
    simp only [fields, data, typeCode] at hsize hx rd
    have hx' : (echoRequest ident seqNo d).emit.extract 8 (echoRequest ident seqNo d).emit.size = d := by
      rw [hx]; apply ByteArray.eq_of_bytes; simp [u16Bytes]
    have hlt : ¬ ((echoRequest ident seqNo d).emit.size < 8) := by
      rw [hsize]; simp [u16Bytes]
    have e0 : rd8 (echoRequest ident seqNo d).emit 0 = 8 := by rw [rd _ (by simp [u16Bytes])]; rfl
    have e1 : rd8 (echoRequest ident seqNo d).emit 1 = 0 := by rw [rd _ (by simp [u16Bytes])]; rfl
    have e4 : rd16 (echoRequest ident seqNo d).emit 4 = ident := by
      simp only [rd16, rd _ (by simp [u16Bytes] : 4 < _), rd _ (by simp [u16Bytes] : 4 + 1 < _)]
      simp [u16Bytes]
    have e6 : rd16 (echoRequest ident seqNo d).emit 6 = seqNo := by
      simp only [rd16, rd _ (by simp [u16Bytes] : 6 < _), rd _ (by simp [u16Bytes] : 6 + 1 < _)]
      simp [u16Bytes]
    simp only [parse, hlt, hcs, e0, e1, e4, e6, hx']
    simp (config := { decide := true }) only [↓reduceIte]
    rfl
  | echoReply ident seqNo d =>
    simp only [fields, data, typeCode] at hsize hx rd
    have hx' : (echoReply ident seqNo d).emit.extract 8 (echoReply ident seqNo d).emit.size = d := by
      rw [hx]; apply ByteArray.eq_of_bytes; simp [u16Bytes]
    have hlt : ¬ ((echoReply ident seqNo d).emit.size < 8) := by
      rw [hsize]; simp [u16Bytes]
    have e0 : rd8 (echoReply ident seqNo d).emit 0 = 0 := by rw [rd _ (by simp [u16Bytes])]; rfl
    have e1 : rd8 (echoReply ident seqNo d).emit 1 = 0 := by rw [rd _ (by simp [u16Bytes])]; rfl
    have e4 : rd16 (echoReply ident seqNo d).emit 4 = ident := by
      simp only [rd16, rd _ (by simp [u16Bytes] : 4 < _), rd _ (by simp [u16Bytes] : 4 + 1 < _)]
      simp [u16Bytes]
    have e6 : rd16 (echoReply ident seqNo d).emit 6 = seqNo := by
      simp only [rd16, rd _ (by simp [u16Bytes] : 6 < _), rd _ (by simp [u16Bytes] : 6 + 1 < _)]
      simp [u16Bytes]
    simp only [parse, hlt, hcs, e0, e1, e4, e6, hx']
    simp (config := { decide := true }) only [↓reduceIte]
    rfl
  | dstUnreachable reason h d =>
    obtain ⟨hwf, hlen, h8⟩ := hwf
    simp only [fields, data, typeCode] at hsize hx rd
    have hq : ofBytes (([0, 0, 0, 0] ++ h.headerBytes).drop 4) ++ d = h.emit d := by
      simp [Ipv4Repr.emit]
    rw [hq] at hx
    have hlt : ¬ ((dstUnreachable reason h d).emit.size < 8) := by
      rw [hsize]; simp; omega
    have e0 : rd8 (dstUnreachable reason h d).emit 0 = 3 := by
      rw [rd _ (by simp [Ipv4Repr.length_headerBytes])]; rfl
    have e1 : rd8 (dstUnreachable reason h d).emit 1 = reason := by
      rw [rd _ (by simp [Ipv4Repr.length_headerBytes])]; rfl
    simp only [parse, hlt, hcs, e0, e1, hx, parseQuoted_emit h d hwf hlen h8]
    simp (config := { decide := true }) only [↓reduceIte]
    rfl
  | timeExceeded reason h d =>
    obtain ⟨hwf, hlen, h8⟩ := hwf
    simp only [fields, data, typeCode] at hsize hx rd
    have hq : ofBytes (([0, 0, 0, 0] ++ h.headerBytes).drop 4) ++ d = h.emit d := by
      simp [Ipv4Repr.emit]
    rw [hq] at hx
    have hlt : ¬ ((timeExceeded reason h d).emit.size < 8) := by
      rw [hsize]; simp; omega
    have e0 : rd8 (timeExceeded reason h d).emit 0 = 11 := by
      rw [rd _ (by simp [Ipv4Repr.length_headerBytes])]; rfl
    have e1 : rd8 (timeExceeded reason h d).emit 1 = reason := by
      rw [rd _ (by simp [Ipv4Repr.length_headerBytes])]; rfl
    simp only [parse, hlt, hcs, e0, e1, hx, parseQuoted_emit h d hwf hlen h8]
    simp (config := { decide := true }) only [↓reduceIte]
    rfl

end Icmpv4Repr

end Smollet.Wire
