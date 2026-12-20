import Smollet.Wire.IPv6
import Smollet.Wire.TCP

/-!
# ICMPv6 messages

Mirrors smoltcp 0.14.0's `wire::icmpv6::Repr`: echo request and reply, and
the four error messages, destination unreachable, packet too big, time
exceeded and parameter problem. The interface sends echo replies and
parameter problems; it reads only echo requests. Parsing:

- requires the 8-byte header and a valid checksum over smoltcp's IPv6
  pseudo-header (always verified);
- accepts an echo request or reply, and a packet too big message, only with
  code 0, and the other error messages with any code;
- rejects every other type.

Quirks kept from smoltcp:

- An error message's quote needs only its 40-byte IPv6 header. Its version
  is not checked, and its payload length is read from its field, not from
  the bytes quoted, which may be fewer (ICMPv4's quote, by contrast, must
  be whole).
- An error message is at most IPv6's minimum MTU less the IPv6 header,
  1240 bytes: `bufferLen` caps it there, and `emit` quotes at most 1192
  bytes after the quoted header. `data` is the quote `emit` writes.
- The quoted header is written afresh with `Ipv6Repr.emit` (traffic class
  and flow label 0), with its payload length field from `payloadLen`.

Where smollet differs, with the same bytes on the wire:

- smoltcp's `emit` leaves the four unused bytes of a destination
  unreachable or time exceeded message as the buffer had them; they are
  written as zeros here, as RFC 4443 asks. The interface sends neither.
- The codes are the bytes on the wire, where smoltcp has enums with an
  `Unknown` case.

smoltcp's `Repr` also has neighbour discovery messages (with an Ethernet or
802.15.4 medium), MLD messages and RPL. An IP medium has no neighbour
discovery in smoltcp either. MLD reports and queries parse there, but the
interface ignores them without `multicast`; here they are rejected, with
the same result (ADR 0012 leaves MLD out).

`parse_emit` proves that parsing an emitted message recovers it: echo
messages always, and error messages whose quoted header can be emitted and
whose quote fits.
-/

namespace Smollet.Wire

open Std.Net (IPv6Addr)
open Checksum

-- Codes of a destination unreachable message: smoltcp's
-- `Icmpv6DstUnreachable`, kept as the byte on the wire.
namespace Icmpv6DstUnreachable
def noRoute : UInt8 := 0
def adminProhibit : UInt8 := 1
def beyondScope : UInt8 := 2
def addrUnreachable : UInt8 := 3
def portUnreachable : UInt8 := 4
def failedPolicy : UInt8 := 5
def rejectRoute : UInt8 := 6
end Icmpv6DstUnreachable

-- Codes of a parameter problem message: smoltcp's `Icmpv6ParamProblem`.
namespace Icmpv6ParamProblem
def erroneousHdrField : UInt8 := 0
def unrecognizedNxtHdr : UInt8 := 1
def unrecognizedOption : UInt8 := 2
end Icmpv6ParamProblem

-- Codes of a time exceeded message: smoltcp's `Icmpv6TimeExceeded`.
namespace Icmpv6TimeExceeded
def hopLimitExceeded : UInt8 := 0
def fragReassemExceeded : UInt8 := 1
end Icmpv6TimeExceeded

/-- An ICMPv6 message. Mirrors smoltcp's `icmpv6::Repr` without neighbour
discovery, MLD and RPL. -/
inductive Icmpv6Repr where
  | dstUnreachable (reason : UInt8) (header : Ipv6Repr) (data : ByteArray)
  | pktTooBig (mtu : UInt32) (header : Ipv6Repr) (data : ByteArray)
  | timeExceeded (reason : UInt8) (header : Ipv6Repr) (data : ByteArray)
  | paramProblem (reason : UInt8) (pointer : UInt32) (header : Ipv6Repr) (data : ByteArray)
  | echoRequest (ident seqNo : UInt16) (data : ByteArray)
  | echoReply (ident seqNo : UInt16) (data : ByteArray)
  deriving Inhabited

namespace Icmpv6Repr

/-- `ByteArray` has no `DecidableEq`; compare the bytes. -/
instance : BEq Icmpv6Repr where
  beq
    | .dstUnreachable r h d, .dstUnreachable r' h' d' => r == r' && h == h' && d.data == d'.data
    | .pktTooBig m h d, .pktTooBig m' h' d' => m == m' && h == h' && d.data == d'.data
    | .timeExceeded r h d, .timeExceeded r' h' d' => r == r' && h == h' && d.data == d'.data
    | .paramProblem r p h d, .paramProblem r' p' h' d' =>
      r == r' && p == p' && h == h' && d.data == d'.data
    | .echoRequest i s d, .echoRequest i' s' d' => i == i' && s == s' && d.data == d'.data
    | .echoReply i s d, .echoReply i' s' d' => i == i' && s == s' && d.data == d'.data
    | _, _ => false

/-- The longest message an error is, smoltcp's `MAX_ERROR_PACKET_LEN`: IPv6's
minimum MTU of 1280 less its 40-byte header. -/
def maxErrorLen : Nat := 1280 - Ipv6Repr.headerLen

/-- The most bytes an error message quotes after the quoted header: what is
left of `maxErrorLen` after the 8-byte ICMPv6 header and that header. -/
def maxQuote : Nat := maxErrorLen - 8 - Ipv6Repr.headerLen

/-- The type and code bytes. -/
def typeCode : Icmpv6Repr → UInt8 × UInt8
  | .dstUnreachable reason .. => (1, reason)
  | .pktTooBig .. => (2, 0)
  | .timeExceeded reason .. => (3, reason)
  | .paramProblem reason .. => (4, reason)
  | .echoRequest .. => (128, 0)
  | .echoReply .. => (129, 0)

/-- The bytes between the checksum and the data: the identifier and
sequence number; or the unused field, the MTU or the pointer, and the
quoted header. -/
def fields : Icmpv6Repr → List UInt8
  | .echoRequest ident seqNo _ | .echoReply ident seqNo _ => u16Bytes ident ++ u16Bytes seqNo
  | .dstUnreachable _ header _ | .timeExceeded _ header _ => [0, 0, 0, 0] ++ header.headerBytes
  | .pktTooBig mtu header _ => u32Bytes mtu ++ header.headerBytes
  | .paramProblem _ pointer header _ => u32Bytes pointer ++ header.headerBytes

/-- The data `emit` writes: an echo's payload, or at most `maxQuote` bytes
of an error message's quote. -/
def data : Icmpv6Repr → ByteArray
  | .echoRequest _ _ d | .echoReply _ _ d => d
  | .dstUnreachable _ _ d | .pktTooBig _ _ d | .timeExceeded _ _ d | .paramProblem _ _ _ d =>
    d.extract 0 maxQuote

/-- The message's length: smoltcp's `buffer_len`, which caps an error
message at `maxErrorLen`. -/
def bufferLen (r : Icmpv6Repr) : Nat := 4 + r.fields.length + r.data.size

/-- The checksum, over smoltcp's IPv6 pseudo-header and the message with the
field zeroed. -/
def checksum (r : Icmpv6Repr) (src dst : IPv6Addr) : UInt16 :=
  ~~~ combine [pseudoHeader (.v6 src) (.v6 dst) .icmpv6 r.bufferLen,
    ofSum (sumWords ([r.typeCode.1, r.typeCode.2] ++ [0, 0] ++ r.fields)
      + sumFrom r.data r.data.size 0 0)]

/-- Emit the message from `src` to `dst`, checksum filled. -/
def emit (r : Icmpv6Repr) (src dst : IPv6Addr) : ByteArray :=
  ofBytes ([r.typeCode.1, r.typeCode.2] ++ u16Bytes (r.checksum src dst) ++ r.fields) ++ r.data

/-- Parse a quoted packet as smoltcp's `create_packet_from_payload` does: its
40-byte header must be there, unchecked, and the rest is the quote. -/
def parseQuoted (d : ByteArray) : Except ParseError (Ipv6Repr × ByteArray) := do
  if d.size < Ipv6Repr.headerLen then throw .truncated
  return ({ src := rdAddr6 d 8, dst := rdAddr6 d 24, nextHeader := ⟨rd8 d 6⟩,
            payloadLen := (rd16 d 4).toNat, hopLimit := rd8 d 7 },
          d.extract Ipv6Repr.headerLen d.size)

/-- Parse a message received from `src` for `dst`, as smoltcp's
`Packet::new_checked` and `Repr::parse` do. Every type smoltcp knows needs
the 8-byte header, and every other type fails, so a shorter message fails
whatever its type. -/
def parse (src dst : IPv6Addr) (b : ByteArray) : Except ParseError Icmpv6Repr := do
  if b.size < 8 then throw .truncated
  if combine [pseudoHeader (.v6 src) (.v6 dst) .icmpv6 b.size, Checksum.data b] != 0xFFFF then
    throw .badChecksum
  let ty := rd8 b 0
  let code := rd8 b 1
  let rest := b.extract 8 b.size
  if ty == 1 then
    let (header, d) ← parseQuoted rest
    return .dstUnreachable code header d
  if ty == 2 && code == 0 then
    let (header, d) ← parseQuoted rest
    return .pktTooBig (rd32 b 4) header d
  if ty == 3 then
    let (header, d) ← parseQuoted rest
    return .timeExceeded code header d
  if ty == 4 then
    let (header, d) ← parseQuoted rest
    return .paramProblem code (rd32 b 4) header d
  if ty == 128 && code == 0 then return .echoRequest (rd16 b 4) (rd16 b 6) rest
  if ty == 129 && code == 0 then return .echoReply (rd16 b 4) (rd16 b 6) rest
  throw .unsupported

/-! ## Round trip -/

/-- A message that can be emitted faithfully: an error message's quoted
header has a payload length that fits its field, and its quote fits
`maxQuote`. The quote need not be as long as the header says. -/
def WellFormed : Icmpv6Repr → Prop
  | .echoRequest .. | .echoReply .. => True
  | .dstUnreachable _ header d | .pktTooBig _ header d | .timeExceeded _ header d
  | .paramProblem _ _ header d => header.WellFormed ∧ d.size ≤ maxQuote

theorem length_fields_even (r : Icmpv6Repr) : r.fields.length % 2 = 0 := by
  cases r <;> simp [fields, u16Bytes, u32Bytes, Ipv6Repr.length_headerBytes]

theorem length_fields_ge (r : Icmpv6Repr) : 4 ≤ r.fields.length := by
  cases r <;> simp [fields, u16Bytes, u32Bytes, Ipv6Repr.length_headerBytes]

theorem bytes_emit (r : Icmpv6Repr) (src dst : IPv6Addr) :
    (r.emit src dst).bytes = [r.typeCode.1, r.typeCode.2] ++ u16Bytes (r.checksum src dst) ++
      r.fields ++ r.data.bytes := by
  simp [emit]

theorem size_emit (r : Icmpv6Repr) (src dst : IPv6Addr) : (r.emit src dst).size = r.bufferLen := by
  simp [emit, bufferLen, u16Bytes]; omega

theorem verify_emit (r : Icmpv6Repr) (src dst : IPv6Addr) :
    combine [pseudoHeader (.v6 src) (.v6 dst) .icmpv6 (r.emit src dst).size,
      Checksum.data (r.emit src dst)] = 0xFFFF := by
  rw [Checksum.data_eq, size_emit, bytes_emit]
  have hpre : [r.typeCode.1, r.typeCode.2].length % 2 = 0 := by simp
  have hz : ([r.typeCode.1, r.typeCode.2] ++ [0, 0] ++ r.fields).length % 2 = 0 := by
    have := length_fields_even r; simp; omega
  have hc : r.checksum src dst = ~~~ combine [pseudoHeader (.v6 src) (.v6 dst) .icmpv6 r.bufferLen,
      ofSum (sumWords ([r.typeCode.1, r.typeCode.2] ++ [0, 0] ++ (r.fields ++ r.data.bytes)))] := by
    rw [checksum, sumFrom_full, ← sumWords_append hz]; simp
  have := verify_fill_pseudo (pseudoHeader (.v6 src) (.v6 dst) .icmpv6 r.bufferLen)
    [r.typeCode.1, r.typeCode.2] (r.fields ++ r.data.bytes) hpre
  simp only at this
  rw [← hc] at this
  simpa using this

theorem rd8_emit_lt (r : Icmpv6Repr) (src dst : IPv6Addr) (i : Nat) (hi : i < 4 + r.fields.length) :
    rd8 (r.emit src dst) i =
      ([r.typeCode.1, r.typeCode.2] ++ u16Bytes (r.checksum src dst) ++ r.fields).getD i 0 := by
  rw [rd8_eq_getD, bytes_emit, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp [u16Bytes]; omega)]

theorem extract_emit (r : Icmpv6Repr) (src dst : IPv6Addr) :
    (r.emit src dst).extract 8 (r.emit src dst).size = ofBytes (r.fields.drop 4) ++ r.data := by
  apply ByteArray.eq_of_bytes
  have := length_fields_ge r
  rw [ByteArray.bytes_extract, bytes_emit,
    List.take_of_length_le (by simp [size_emit, bufferLen, u16Bytes]; omega)]
  have e : [r.typeCode.1, r.typeCode.2] ++ u16Bytes (r.checksum src dst) ++ r.fields ++ r.data.bytes =
      ([r.typeCode.1, r.typeCode.2] ++ u16Bytes (r.checksum src dst) ++ r.fields.take 4) ++
        (r.fields.drop 4 ++ r.data.bytes) := by
    simp only [List.append_assoc]; rw [← List.append_assoc (r.fields.take 4), List.take_append_drop]
  rw [e, List.drop_append_of_le_length (by simp [u16Bytes]; omega),
    List.drop_of_length_le (by simp [u16Bytes]; omega)]
  simp

theorem parseQuoted_emit (h : Ipv6Repr) (d : ByteArray) (hwf : h.WellFormed) :
    parseQuoted (h.emit d) = .ok (h, d) := by
  have hp := Ipv6Repr.emit_payloadLen h d hwf
  simp only [parseQuoted, Ipv6Repr.headerLen, Ipv6Repr.size_emit, Ipv6Repr.emit_src,
    Ipv6Repr.emit_dst, Ipv6Repr.emit_nextHeader, Ipv6Repr.emit_hopLimit, hp,
    Ipv6Repr.emit_payload, show ¬ (40 + d.size < 40) by omega, ↓reduceIte]
  rfl

/-- A quote that fits `maxQuote` is emitted whole. -/
theorem extract_maxQuote (d : ByteArray) (h : d.size ≤ maxQuote) : d.extract 0 maxQuote = d := by
  apply ByteArray.eq_of_bytes
  rw [ByteArray.bytes_extract, List.take_of_length_le (by simpa using h), List.drop_zero]

/-- The rest of an emitted error message is its quoted packet. -/
theorem quote_emit (header : Ipv6Repr) (d : ByteArray) (pre : List UInt8) (hpre : pre.length = 4)
    (hq : d.size ≤ maxQuote) :
    ofBytes ((pre ++ header.headerBytes).drop 4) ++ d.extract 0 maxQuote = header.emit d := by
  rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append,
    extract_maxQuote d hq]
  rfl

theorem parse_emit (r : Icmpv6Repr) (src dst : IPv6Addr) (hwf : r.WellFormed) :
    parse src dst (r.emit src dst) = .ok r := by
  have hsize := size_emit r src dst
  have hge := length_fields_ge r
  have hcs := verify_emit r src dst
  have hx := extract_emit r src dst
  have rd := rd8_emit_lt r src dst
  have hlt : ¬ ((r.emit src dst).size < 8) := by rw [hsize, bufferLen]; omega
  cases r with
  | echoRequest ident seqNo d =>
    simp only [fields, data, typeCode] at hx rd
    have hx' : ((echoRequest ident seqNo d).emit src dst).extract 8
        ((echoRequest ident seqNo d).emit src dst).size = d := by
      rw [hx]; apply ByteArray.eq_of_bytes; simp [u16Bytes]
    have e0 : rd8 ((echoRequest ident seqNo d).emit src dst) 0 = 128 := by
      rw [rd _ (by simp [u16Bytes])]; rfl
    have e1 : rd8 ((echoRequest ident seqNo d).emit src dst) 1 = 0 := by
      rw [rd _ (by simp [u16Bytes])]; rfl
    have e4 : rd16 ((echoRequest ident seqNo d).emit src dst) 4 = ident := by
      simp only [rd16, rd _ (by simp [u16Bytes] : 4 < _), rd _ (by simp [u16Bytes] : 4 + 1 < _)]
      simp [u16Bytes]
    have e6 : rd16 ((echoRequest ident seqNo d).emit src dst) 6 = seqNo := by
      simp only [rd16, rd _ (by simp [u16Bytes] : 6 < _), rd _ (by simp [u16Bytes] : 6 + 1 < _)]
      simp [u16Bytes]
    simp only [parse, hlt, hcs, e0, e1, e4, e6, hx']
    simp (config := { decide := true }) only [↓reduceIte]
    rfl
  | echoReply ident seqNo d =>
    simp only [fields, data, typeCode] at hx rd
    have hx' : ((echoReply ident seqNo d).emit src dst).extract 8
        ((echoReply ident seqNo d).emit src dst).size = d := by
      rw [hx]; apply ByteArray.eq_of_bytes; simp [u16Bytes]
    have e0 : rd8 ((echoReply ident seqNo d).emit src dst) 0 = 129 := by
      rw [rd _ (by simp [u16Bytes])]; rfl
    have e1 : rd8 ((echoReply ident seqNo d).emit src dst) 1 = 0 := by
      rw [rd _ (by simp [u16Bytes])]; rfl
    have e4 : rd16 ((echoReply ident seqNo d).emit src dst) 4 = ident := by
      simp only [rd16, rd _ (by simp [u16Bytes] : 4 < _), rd _ (by simp [u16Bytes] : 4 + 1 < _)]
      simp [u16Bytes]
    have e6 : rd16 ((echoReply ident seqNo d).emit src dst) 6 = seqNo := by
      simp only [rd16, rd _ (by simp [u16Bytes] : 6 < _), rd _ (by simp [u16Bytes] : 6 + 1 < _)]
      simp [u16Bytes]
    simp only [parse, hlt, hcs, e0, e1, e4, e6, hx']
    simp (config := { decide := true }) only [↓reduceIte]
    rfl
  | dstUnreachable reason h d =>
    obtain ⟨hwf, hq⟩ := hwf
    simp only [fields, data, typeCode] at hx rd
    rw [quote_emit h d _ (by simp) hq] at hx
    have e0 : rd8 ((dstUnreachable reason h d).emit src dst) 0 = 1 := by
      rw [rd _ (by simp [Ipv6Repr.length_headerBytes])]; rfl
    have e1 : rd8 ((dstUnreachable reason h d).emit src dst) 1 = reason := by
      rw [rd _ (by simp [Ipv6Repr.length_headerBytes])]; rfl
    simp only [parse, hlt, hcs, e0, e1, hx, parseQuoted_emit h d hwf]
    simp (config := { decide := true }) only [↓reduceIte]
    rfl
  | pktTooBig mtu h d =>
    obtain ⟨hwf, hq⟩ := hwf
    simp only [fields, data, typeCode] at hx rd
    rw [quote_emit h d _ (by simp [u32Bytes]) hq] at hx
    have e0 : rd8 ((pktTooBig mtu h d).emit src dst) 0 = 2 := by
      rw [rd _ (by simp [u32Bytes, Ipv6Repr.length_headerBytes])]; rfl
    have e1 : rd8 ((pktTooBig mtu h d).emit src dst) 1 = 0 := by
      rw [rd _ (by simp [u32Bytes, Ipv6Repr.length_headerBytes])]; rfl
    have e4 : rd32 ((pktTooBig mtu h d).emit src dst) 4 = mtu := by
      simp only [rd32, rd _ (by simp [u32Bytes, Ipv6Repr.length_headerBytes] : 4 < _),
        rd _ (by simp [u32Bytes, Ipv6Repr.length_headerBytes] : 4 + 1 < _),
        rd _ (by simp [u32Bytes, Ipv6Repr.length_headerBytes] : 4 + 2 < _),
        rd _ (by simp [u32Bytes, Ipv6Repr.length_headerBytes] : 4 + 3 < _)]
      simp [u16Bytes, u32Bytes]
    simp only [parse, hlt, hcs, e0, e1, e4, hx, parseQuoted_emit h d hwf]
    simp (config := { decide := true }) only [↓reduceIte]
    rfl
  | timeExceeded reason h d =>
    obtain ⟨hwf, hq⟩ := hwf
    simp only [fields, data, typeCode] at hx rd
    rw [quote_emit h d _ (by simp) hq] at hx
    have e0 : rd8 ((timeExceeded reason h d).emit src dst) 0 = 3 := by
      rw [rd _ (by simp [Ipv6Repr.length_headerBytes])]; rfl
    have e1 : rd8 ((timeExceeded reason h d).emit src dst) 1 = reason := by
      rw [rd _ (by simp [Ipv6Repr.length_headerBytes])]; rfl
    simp only [parse, hlt, hcs, e0, e1, hx, parseQuoted_emit h d hwf]
    simp (config := { decide := true }) only [↓reduceIte]
    rfl
  | paramProblem reason pointer h d =>
    obtain ⟨hwf, hq⟩ := hwf
    simp only [fields, data, typeCode] at hx rd
    rw [quote_emit h d _ (by simp [u32Bytes]) hq] at hx
    have e0 : rd8 ((paramProblem reason pointer h d).emit src dst) 0 = 4 := by
      rw [rd _ (by simp [u32Bytes, Ipv6Repr.length_headerBytes])]; rfl
    have e1 : rd8 ((paramProblem reason pointer h d).emit src dst) 1 = reason := by
      rw [rd _ (by simp [u32Bytes, Ipv6Repr.length_headerBytes])]; rfl
    have e4 : rd32 ((paramProblem reason pointer h d).emit src dst) 4 = pointer := by
      simp only [rd32, rd _ (by simp [u32Bytes, Ipv6Repr.length_headerBytes] : 4 < _),
        rd _ (by simp [u32Bytes, Ipv6Repr.length_headerBytes] : 4 + 1 < _),
        rd _ (by simp [u32Bytes, Ipv6Repr.length_headerBytes] : 4 + 2 < _),
        rd _ (by simp [u32Bytes, Ipv6Repr.length_headerBytes] : 4 + 3 < _)]
      simp [u16Bytes, u32Bytes]
    simp only [parse, hlt, hcs, e0, e1, e4, hx, parseQuoted_emit h d hwf]
    simp (config := { decide := true }) only [↓reduceIte]
    rfl

end Icmpv6Repr

end Smollet.Wire
