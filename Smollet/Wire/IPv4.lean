import Std.Net.Addr
import Smollet.Checksum

/-!
# IPv4 packets

Mirrors smoltcp 0.14.0's `wire::ipv4::Repr`. Parsing:

- checks lengths in the order `Packet::check_len` does,
- requires version 4 and a valid header checksum (always verified),
- rejects fragments: smolnet builds smoltcp without `proto-ipv4-fragmentation`,
- ignores DSCP, ECN, identification and TTL policy.

Emission writes a 20-byte header with no options, DF set, identification 0
and a filled checksum.

`parse_emit` proves that parsing an emitted packet recovers the header
representation and the payload.
-/

namespace Smollet.Wire

open Std.Net (IPv4Addr)

/-- Why a packet failed to parse. smoltcp has a single error; these
distinguish causes for diagnostics only. -/
inductive ParseError where
  | truncated
  | malformed
  | badChecksum
  | unsupported
  deriving DecidableEq, Repr, Inhabited

/-- An IP protocol number (the IPv4 `protocol` / IPv6 `next header` field).
Mirrors smoltcp's `IpProtocol`, whose names are below. It holds any number:
one without a name is carried as is, as smoltcp's `Unknown` carries it. -/
structure IpProtocol where
  val : UInt8
  deriving DecidableEq, Repr, Inhabited

namespace IpProtocol
def hopByHop : IpProtocol := ⟨0⟩
def icmp : IpProtocol := ⟨1⟩
def igmp : IpProtocol := ⟨2⟩
def tcp : IpProtocol := ⟨6⟩
def udp : IpProtocol := ⟨17⟩
def ipv6Route : IpProtocol := ⟨43⟩
def ipv6Frag : IpProtocol := ⟨44⟩
def ipSecEsp : IpProtocol := ⟨50⟩
def ipSecAh : IpProtocol := ⟨51⟩
def icmpv6 : IpProtocol := ⟨58⟩
def ipv6NoNxt : IpProtocol := ⟨59⟩
def ipv6Opts : IpProtocol := ⟨60⟩
end IpProtocol

/-- Read an IPv4 address at offset `i`. -/
@[inline] def rdAddr (b : ByteArray) (i : Nat) : IPv4Addr :=
  ⟨#v[rd8 b i, rd8 b (i + 1), rd8 b (i + 2), rd8 b (i + 3)]⟩

/-- The four octets of an address, as a list. -/
@[inline] def addrBytes (a : IPv4Addr) : List UInt8 := a.octets.toList

@[simp] theorem length_addrBytes (a : IPv4Addr) : (addrBytes a).length = 4 := by
  simp [addrBytes]

theorem addrBytes_eq (a : IPv4Addr) :
    addrBytes a = [a.octets[0], a.octets[1], a.octets[2], a.octets[3]] := by
  rcases a with ⟨⟨⟨l⟩, hl⟩⟩
  simp only [List.size_toArray] at hl
  match l, hl with
  | [_, _, _, _], _ => rfl

/-- A high-level IPv4 header. Mirrors smoltcp's `ipv4::Repr`. -/
structure Ipv4Repr where
  src : IPv4Addr
  dst : IPv4Addr
  protocol : IpProtocol
  payloadLen : Nat
  hopLimit : UInt8
  deriving DecidableEq, Inhabited

namespace Ipv4Repr

/-- Length of the emitted header. smoltcp never emits options. -/
def headerLen : Nat := 20

/-- Header bytes before the checksum field. -/
def preChecksum (r : Ipv4Repr) : List UInt8 :=
  let total : UInt16 := UInt16.ofNat (headerLen + r.payloadLen)
  [0x45, 0x00] ++ u16Bytes total ++ [0x00, 0x00, 0x40, 0x00, r.hopLimit, r.protocol.val]

/-- Header bytes after the checksum field. -/
def postChecksum (r : Ipv4Repr) : List UInt8 := addrBytes r.src ++ addrBytes r.dst

/-- The header checksum: the complement of the sum with the field zeroed. -/
def headerChecksum (r : Ipv4Repr) : UInt16 :=
  ~~~ Checksum.ofSum (Checksum.sumWords (r.preChecksum ++ [0, 0] ++ r.postChecksum))

/-- The 20 header bytes. -/
def headerBytes (r : Ipv4Repr) : List UInt8 :=
  r.preChecksum ++ u16Bytes r.headerChecksum ++ r.postChecksum

/-- Emit a packet: the header followed by `payload`. The header's length field
is computed from `r.payloadLen`, which should equal `payload.size`. -/
def emit (r : Ipv4Repr) (payload : ByteArray) : ByteArray :=
  ofBytes r.headerBytes ++ payload

/-- Parse an IPv4 packet into its header representation and payload. -/
def parse (b : ByteArray) : Except ParseError (Ipv4Repr × ByteArray) := do
  let len := b.size
  if len < 20 then throw .truncated
  let verIhl := rd8 b 0
  let hl := (verIhl.toNat % 16) * 4
  let total := (rd16 b 2).toNat
  if len < hl then throw .truncated
  if total < hl then throw .malformed
  if len < total then throw .truncated
  if hl < 20 then throw .malformed
  if verIhl.toNat / 16 != 4 then throw .malformed
  if Checksum.data b hl != 0xFFFF then throw .badChecksum
  let flgOff := (rd16 b 6).toNat
  -- more-fragments set, or a non-zero fragment offset
  if flgOff / 8192 % 2 == 1 || flgOff % 8192 != 0 then throw .unsupported
  return ({ src := rdAddr b 12
            dst := rdAddr b 16
            protocol := ⟨rd8 b 9⟩
            payloadLen := total - hl
            hopLimit := rd8 b 8 },
          b.extract hl total)

/-! ## Round trip -/

/-- A representation that can be emitted faithfully. -/
def WellFormed (r : Ipv4Repr) : Prop := headerLen + r.payloadLen < 2 ^ 16

theorem length_headerBytes (r : Ipv4Repr) : r.headerBytes.length = 20 := by
  simp [headerBytes, preChecksum, postChecksum, u16Bytes]

theorem headerBytes_eq (r : Ipv4Repr) :
    r.headerBytes =
      [0x45, 0x00, hi8 (UInt16.ofNat (headerLen + r.payloadLen)),
        lo8 (UInt16.ofNat (headerLen + r.payloadLen)), 0x00, 0x00, 0x40, 0x00,
        r.hopLimit, r.protocol.val, hi8 r.headerChecksum, lo8 r.headerChecksum,
        r.src.octets[0], r.src.octets[1], r.src.octets[2], r.src.octets[3],
        r.dst.octets[0], r.dst.octets[1], r.dst.octets[2], r.dst.octets[3]] := by
  simp [headerBytes, preChecksum, postChecksum, u16Bytes, addrBytes_eq]

theorem rdAddr_eq {b : ByteArray} {i : Nat} {a : IPv4Addr}
    (h0 : rd8 b i = a.octets[0]) (h1 : rd8 b (i + 1) = a.octets[1])
    (h2 : rd8 b (i + 2) = a.octets[2]) (h3 : rd8 b (i + 3) = a.octets[3]) :
    rdAddr b i = a := by
  rcases a with ⟨o⟩
  simp only [rdAddr, h0, h1, h2, h3, IPv4Addr.mk.injEq]
  apply Vector.ext
  intro k hk
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem bytes_emit (r : Ipv4Repr) (payload : ByteArray) :
    (r.emit payload).bytes = r.headerBytes ++ payload.bytes := by
  simp [emit]

theorem size_emit (r : Ipv4Repr) (payload : ByteArray) :
    (r.emit payload).size = 20 + payload.size := by
  simp [emit, length_headerBytes]

theorem rd8_emit (r : Ipv4Repr) (payload : ByteArray) (i : Nat) (hi : i < 20) :
    rd8 (r.emit payload) i = r.headerBytes.getD i 0 := by
  rw [rd8_eq_getD, bytes_emit, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp [length_headerBytes]; omega)]

/-! The fields of an emitted header, as `parse` reads them. -/

theorem emit_verIhl (r : Ipv4Repr) (payload : ByteArray) : rd8 (r.emit payload) 0 = 0x45 := by
  rw [rd8_emit _ _ _ (by omega), headerBytes_eq]; rfl

theorem emit_totalLen (r : Ipv4Repr) (payload : ByteArray) (hwf : r.WellFormed) :
    (rd16 (r.emit payload) 2).toNat = 20 + r.payloadLen := by
  unfold WellFormed headerLen at hwf
  have tot : (UInt16.ofNat (headerLen + r.payloadLen)).toNat = 20 + r.payloadLen := by
    simp [UInt16.toNat_ofNat', headerLen]; omega
  simp only [rd16, rd8_emit _ _ _ (by omega : 2 < 20), rd8_emit _ _ _ (by omega : 2 + 1 < 20),
    headerBytes_eq]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, toNat_be16, toNat_hi8, toNat_lo8, tot]
  omega

theorem emit_flags (r : Ipv4Repr) (payload : ByteArray) :
    (rd16 (r.emit payload) 6).toNat = 16384 := by
  simp only [rd16, rd8_emit _ _ _ (by omega : 6 < 20), rd8_emit _ _ _ (by omega : 6 + 1 < 20),
    headerBytes_eq]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, toNat_be16]
  decide

theorem emit_hopLimit (r : Ipv4Repr) (payload : ByteArray) :
    rd8 (r.emit payload) 8 = r.hopLimit := by
  rw [rd8_emit _ _ _ (by omega), headerBytes_eq]; rfl

theorem emit_protocol (r : Ipv4Repr) (payload : ByteArray) :
    rd8 (r.emit payload) 9 = r.protocol.val := by
  rw [rd8_emit _ _ _ (by omega), headerBytes_eq]; rfl

theorem emit_src (r : Ipv4Repr) (payload : ByteArray) : rdAddr (r.emit payload) 12 = r.src := by
  apply rdAddr_eq <;> (rw [rd8_emit _ _ _ (by omega), headerBytes_eq]; rfl)

theorem emit_dst (r : Ipv4Repr) (payload : ByteArray) : rdAddr (r.emit payload) 16 = r.dst := by
  apply rdAddr_eq <;> (rw [rd8_emit _ _ _ (by omega), headerBytes_eq]; rfl)

theorem emit_payload (r : Ipv4Repr) (payload : ByteArray) :
    (r.emit payload).extract 20 (20 + payload.size) = payload := by
  apply ByteArray.eq_of_bytes
  rw [ByteArray.bytes_extract, bytes_emit, List.take_of_length_le (by simp [length_headerBytes]),
    List.drop_append_of_le_length (by simp [length_headerBytes]),
    List.drop_of_length_le (by simp [length_headerBytes]), List.nil_append]

theorem parse_emit (r : Ipv4Repr) (payload : ByteArray) (hwf : r.WellFormed)
    (hlen : r.payloadLen = payload.size) :
    parse (r.emit payload) = .ok (r, payload) := by
  have hcs : Checksum.data (r.emit payload) 20 = 0xFFFF := by
    apply UInt16.toNat_inj.mp
    rw [Checksum.toNat_data, bytes_emit,
      List.take_append_of_le_length (by simp [length_headerBytes])]
    rw [List.take_of_length_le (by simp [length_headerBytes])]
    have hpre : r.preChecksum.length % 2 = 0 := by simp [preChecksum, u16Bytes]
    simpa [headerBytes, headerChecksum] using
      Checksum.verify_fill r.preChecksum r.postChecksum hpre
  have h2 := emit_totalLen r payload hwf
  rw [hlen] at h2
  simp only [parse, size_emit, emit_verIhl, h2, emit_flags, emit_hopLimit, emit_protocol,
    emit_src, emit_dst]
  have e1 : ((0x45 : UInt8).toNat % 16) * 4 = 20 := by decide
  simp only [e1, hcs, emit_payload]
  simp (config := { decide := true }) only [show ¬ (20 + payload.size < 20) by omega,
    show ¬ (20 + payload.size < 20 + payload.size) by omega, ↓reduceIte]
  rcases r with ⟨src, dst, ⟨proto⟩, plen, hop⟩
  simp only at hlen
  subst hlen
  simp only [Nat.add_sub_cancel_left]
  rfl

end Ipv4Repr

end Smollet.Wire
