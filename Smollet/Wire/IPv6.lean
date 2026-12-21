import Smollet.Addr
import Smollet.Wire.IPv4

/-!
# IPv6 packets

Mirrors smoltcp 0.14.0's `wire::ipv6::Packet` and `Repr`. Parsing, as
`Repr::parse` does:

- checks lengths as `Packet::check_len` does: at least 40 bytes, and at
  least 40 plus the payload length field;
- then requires version 6;
- keeps the source and destination, the next header, the payload length and
  the hop limit. The traffic class and flow label are not kept.

The payload is the payload length's bytes after the header, as smoltcp's
`Packet::payload` gives it: bytes past it, such as a link's padding, are
ignored.

Emission writes the 40-byte header with version 6, a traffic class and flow
label of 0, and the payload length field from `Ipv6Repr.payloadLen`.

The next header is not looked at here: an extension header such as
hop-by-hop is part of the payload, and `payloadLen` counts it, as in
smoltcp. Jumbograms are left out (ADR 0012): a payload length of 0 is an
empty payload, whatever the next header.

`parse_emit` proves that parsing an emitted packet recovers the header
representation and the payload. `parse_payload_size`, in
`Smollet.TCP.Step` beside IPv4's, bounds the payload `parse` returns.
-/

namespace Smollet.Wire

open Std.Net (IPv6Addr)

/-- Read an IPv6 address at offset `i`: eight 16-bit segments, each high
byte first, as `Smollet.ipv6Bytes` writes them. -/
@[inline] def rdAddr6 (b : ByteArray) (i : Nat) : IPv6Addr :=
  ⟨#v[rd16 b i, rd16 b (i + 2), rd16 b (i + 4), rd16 b (i + 6), rd16 b (i + 8),
    rd16 b (i + 10), rd16 b (i + 12), rd16 b (i + 14)]⟩

theorem shiftRight_toUInt8_eq_hi8 (s : UInt16) : (s >>> 8).toUInt8 = hi8 s := by
  apply UInt8.toNat_inj.mp
  have := s.toNat_lt
  have h : 2 ^ ((8 : UInt16).toNat % 16) = 256 := by decide
  simp only [UInt16.toNat_toUInt8, UInt16.toNat_shiftRight, toNat_hi8, Nat.shiftRight_eq_div_pow, h]
  omega

theorem toUInt8_eq_lo8 (s : UInt16) : s.toUInt8 = lo8 s := by
  apply UInt8.toNat_inj.mp
  simp only [UInt16.toNat_toUInt8, toNat_lo8]

/-- The address's bytes, as `ipv6Bytes` gives them, high byte first. -/
theorem ipv6Bytes_eq (a : IPv6Addr) :
    ipv6Bytes a =
      [hi8 a.segments[0], lo8 a.segments[0], hi8 a.segments[1], lo8 a.segments[1],
        hi8 a.segments[2], lo8 a.segments[2], hi8 a.segments[3], lo8 a.segments[3],
        hi8 a.segments[4], lo8 a.segments[4], hi8 a.segments[5], lo8 a.segments[5],
        hi8 a.segments[6], lo8 a.segments[6], hi8 a.segments[7], lo8 a.segments[7]] := by
  simp only [ipv6Bytes, shiftRight_toUInt8_eq_hi8]
  simp only [toUInt8_eq_lo8]

@[simp] theorem length_ipv6Bytes (a : IPv6Addr) : (ipv6Bytes a).length = 16 := by
  simp [ipv6Bytes_eq]

/-- A high-level IPv6 header. Mirrors smoltcp's `ipv6::Repr`, whose fields
these are; the traffic class and flow label are not among them. -/
structure Ipv6Repr where
  src : IPv6Addr
  dst : IPv6Addr
  /-- The next header field: an upper-layer protocol such as TCP or ICMPv6,
  or an extension header such as hop-by-hop. -/
  nextHeader : IpProtocol
  /-- The payload length field: the bytes after the 40-byte header,
  extension headers included. -/
  payloadLen : Nat
  hopLimit : UInt8
  deriving DecidableEq, Inhabited

namespace Ipv6Repr

/-- The header's length, smoltcp's `HEADER_LEN`. IPv6 has no options in
its fixed header. -/
def headerLen : Nat := 40

/-- The length of the header `emit` writes, smoltcp's `buffer_len`. -/
def bufferLen (_ : Ipv6Repr) : Nat := headerLen

/-- The 40 header bytes. The first four, version 6 then the traffic class
and flow label, are `0x60, 0, 0, 0`: smoltcp's `emit` sets both to 0.

The payload length field is `payloadLen` modulo 2¹⁶, as smoltcp's
`payload_len as u16` truncates it (without `segmentation-offload`):
`WellFormed` rules out a longer payload. -/
def headerBytes (r : Ipv6Repr) : List UInt8 :=
  [0x60, 0x00, 0x00, 0x00] ++ u16Bytes (UInt16.ofNat r.payloadLen) ++
    [r.nextHeader.val, r.hopLimit] ++ ipv6Bytes r.src ++ ipv6Bytes r.dst

/-- Emit a packet: the header followed by `payload`. The header's payload
length field is computed from `r.payloadLen`, which should equal
`payload.size`. -/
def emit (r : Ipv6Repr) (payload : ByteArray) : ByteArray :=
  ofBytes r.headerBytes ++ payload

/-- The fixed header's fields, read without checks: `b` must hold the 40
bytes. -/
@[inline] def readHeader (b : ByteArray) : Ipv6Repr :=
  { src := rdAddr6 b 8, dst := rdAddr6 b 24, nextHeader := ⟨rd8 b 6⟩,
    payloadLen := (rd16 b 4).toNat, hopLimit := rd8 b 7 }

/-- Parse an IPv6 packet into its header representation and payload, as
smoltcp's `Packet::new_checked` and `Repr::parse` do.

- The lengths are checked before the version, as `check_len` runs first:
  at least 40 bytes, then at least 40 plus the payload length.
- The payload is the payload length's bytes after the header. Bytes past
  it are ignored.
- The traffic class and flow label are not kept.
- The next header is kept whatever its number, an extension header's
  included.

smoltcp has a single error; a short buffer is `truncated` here and another
version `malformed`. -/
def parse (b : ByteArray) : Except ParseError (Ipv6Repr × ByteArray) := do
  let len := b.size
  -- `check_len`: the fixed header, then the payload length after it
  if len < 40 then throw .truncated
  let payloadLen := (rd16 b 4).toNat
  if len < 40 + payloadLen then throw .truncated
  if (rd8 b 0).toNat / 16 != 6 then throw .malformed
  return (readHeader b, b.extract 40 (40 + payloadLen))

/-! ## Round trip -/

/-- A representation that can be emitted faithfully: its payload length fits
the 16-bit field. -/
def WellFormed (r : Ipv6Repr) : Prop := r.payloadLen < 2 ^ 16

theorem headerBytes_eq (r : Ipv6Repr) :
    r.headerBytes =
      [0x60, 0x00, 0x00, 0x00, hi8 (UInt16.ofNat r.payloadLen), lo8 (UInt16.ofNat r.payloadLen),
        r.nextHeader.val, r.hopLimit,
        hi8 r.src.segments[0], lo8 r.src.segments[0], hi8 r.src.segments[1], lo8 r.src.segments[1],
        hi8 r.src.segments[2], lo8 r.src.segments[2], hi8 r.src.segments[3], lo8 r.src.segments[3],
        hi8 r.src.segments[4], lo8 r.src.segments[4], hi8 r.src.segments[5], lo8 r.src.segments[5],
        hi8 r.src.segments[6], lo8 r.src.segments[6], hi8 r.src.segments[7], lo8 r.src.segments[7],
        hi8 r.dst.segments[0], lo8 r.dst.segments[0], hi8 r.dst.segments[1], lo8 r.dst.segments[1],
        hi8 r.dst.segments[2], lo8 r.dst.segments[2], hi8 r.dst.segments[3], lo8 r.dst.segments[3],
        hi8 r.dst.segments[4], lo8 r.dst.segments[4], hi8 r.dst.segments[5], lo8 r.dst.segments[5],
        hi8 r.dst.segments[6], lo8 r.dst.segments[6], hi8 r.dst.segments[7],
        lo8 r.dst.segments[7]] := by
  simp [headerBytes, u16Bytes, ipv6Bytes_eq]

theorem length_headerBytes (r : Ipv6Repr) : r.headerBytes.length = 40 := by
  simp [headerBytes_eq]

theorem bytes_emit (r : Ipv6Repr) (payload : ByteArray) :
    (r.emit payload).bytes = r.headerBytes ++ payload.bytes := by
  simp [emit]

theorem size_emit (r : Ipv6Repr) (payload : ByteArray) :
    (r.emit payload).size = 40 + payload.size := by
  simp [emit, length_headerBytes]

theorem rd8_emit (r : Ipv6Repr) (payload : ByteArray) (i : Nat) (hi : i < 40) :
    rd8 (r.emit payload) i = r.headerBytes.getD i 0 := by
  rw [rd8_eq_getD, bytes_emit, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp [length_headerBytes]; omega)]

theorem rd16_emit (r : Ipv6Repr) (payload : ByteArray) (i : Nat) (hi : i + 1 < 40) :
    rd16 (r.emit payload) i = be16 (r.headerBytes.getD i 0) (r.headerBytes.getD (i + 1) 0) := by
  rw [rd16, rd8_emit _ _ _ (by omega), rd8_emit _ _ _ hi]

/-- An address whose segments are read back from the bytes `ipv6Bytes`
wrote is the address. -/
theorem addr_of_segments (a : IPv6Addr) :
    (⟨#v[be16 (hi8 a.segments[0]) (lo8 a.segments[0]), be16 (hi8 a.segments[1]) (lo8 a.segments[1]),
      be16 (hi8 a.segments[2]) (lo8 a.segments[2]), be16 (hi8 a.segments[3]) (lo8 a.segments[3]),
      be16 (hi8 a.segments[4]) (lo8 a.segments[4]), be16 (hi8 a.segments[5]) (lo8 a.segments[5]),
      be16 (hi8 a.segments[6]) (lo8 a.segments[6]),
      be16 (hi8 a.segments[7]) (lo8 a.segments[7])]⟩ : IPv6Addr) = a := by
  rcases a with ⟨s⟩
  simp only [be16_hi8_lo8, IPv6Addr.mk.injEq]
  apply Vector.ext
  intro k hk
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

/-! The fields of an emitted header, as `parse` reads them. -/

theorem emit_version (r : Ipv6Repr) (payload : ByteArray) : rd8 (r.emit payload) 0 = 0x60 := by
  rw [rd8_emit _ _ _ (by omega), headerBytes_eq]; rfl

theorem emit_payloadLen (r : Ipv6Repr) (payload : ByteArray) (hwf : r.WellFormed) :
    (rd16 (r.emit payload) 4).toNat = r.payloadLen := by
  unfold WellFormed at hwf
  have len : (UInt16.ofNat r.payloadLen).toNat = r.payloadLen := by
    simp [UInt16.toNat_ofNat']; omega
  rw [rd16_emit _ _ _ (by omega), headerBytes_eq]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, toNat_be16, toNat_hi8, toNat_lo8, len]
  omega

theorem emit_nextHeader (r : Ipv6Repr) (payload : ByteArray) :
    rd8 (r.emit payload) 6 = r.nextHeader.val := by
  rw [rd8_emit _ _ _ (by omega), headerBytes_eq]; rfl

theorem emit_hopLimit (r : Ipv6Repr) (payload : ByteArray) :
    rd8 (r.emit payload) 7 = r.hopLimit := by
  rw [rd8_emit _ _ _ (by omega), headerBytes_eq]; rfl

theorem emit_src (r : Ipv6Repr) (payload : ByteArray) : rdAddr6 (r.emit payload) 8 = r.src := by
  conv => rhs; rw [← addr_of_segments r.src]
  simp only [rdAddr6, rd16_emit _ _ _ (by omega : 8 + 1 < 40), rd16_emit _ _ _ (by omega : 8 + 2 + 1 < 40),
    rd16_emit _ _ _ (by omega : 8 + 4 + 1 < 40), rd16_emit _ _ _ (by omega : 8 + 6 + 1 < 40),
    rd16_emit _ _ _ (by omega : 8 + 8 + 1 < 40), rd16_emit _ _ _ (by omega : 8 + 10 + 1 < 40),
    rd16_emit _ _ _ (by omega : 8 + 12 + 1 < 40), rd16_emit _ _ _ (by omega : 8 + 14 + 1 < 40),
    headerBytes_eq]
  rfl

theorem emit_dst (r : Ipv6Repr) (payload : ByteArray) : rdAddr6 (r.emit payload) 24 = r.dst := by
  conv => rhs; rw [← addr_of_segments r.dst]
  simp only [rdAddr6, rd16_emit _ _ _ (by omega : 24 + 1 < 40),
    rd16_emit _ _ _ (by omega : 24 + 2 + 1 < 40), rd16_emit _ _ _ (by omega : 24 + 4 + 1 < 40),
    rd16_emit _ _ _ (by omega : 24 + 6 + 1 < 40), rd16_emit _ _ _ (by omega : 24 + 8 + 1 < 40),
    rd16_emit _ _ _ (by omega : 24 + 10 + 1 < 40), rd16_emit _ _ _ (by omega : 24 + 12 + 1 < 40),
    rd16_emit _ _ _ (by omega : 24 + 14 + 1 < 40), headerBytes_eq]
  rfl

theorem emit_payload (r : Ipv6Repr) (payload : ByteArray) :
    (r.emit payload).extract 40 (40 + payload.size) = payload := by
  apply ByteArray.eq_of_bytes
  rw [ByteArray.bytes_extract, bytes_emit, List.take_of_length_le (by simp [length_headerBytes]),
    List.drop_append_of_le_length (by simp [length_headerBytes]),
    List.drop_of_length_le (by simp [length_headerBytes]), List.nil_append]

theorem parse_emit (r : Ipv6Repr) (payload : ByteArray) (hwf : r.WellFormed)
    (hlen : r.payloadLen = payload.size) :
    parse (r.emit payload) = .ok (r, payload) := by
  have h4 := emit_payloadLen r payload hwf
  rw [hlen] at h4
  simp only [parse, readHeader, size_emit, emit_version, h4, emit_nextHeader, emit_hopLimit,
    emit_src, emit_dst, emit_payload]
  simp (config := { decide := true }) only [show ¬ (40 + payload.size < 40) by omega,
    show ¬ (40 + payload.size < 40 + payload.size) by omega, ↓reduceIte]
  rcases r with ⟨src, dst, ⟨nh⟩, plen, hop⟩
  simp only at hlen
  subst hlen
  rfl

end Ipv6Repr

end Smollet.Wire
