import Smollet.Addr
import Smollet.Seq
import Smollet.Wire.IPv4

/-!
# TCP segments

Mirrors smoltcp 0.14.0's `wire::tcp`: `TcpOption::parse`, `Repr::parse`,
`Repr::header_len` and `Repr::emit`, including their quirks:

- A segment may carry at most one of SYN, FIN and RST. PSH is reported only
  when no other control flag is set, and is otherwise dropped.
- URG and the urgent pointer are ignored on receipt; emitted as zero.
  smollet keeps this departure from RFC 9293 for good (ADR 0018).
- A window scale above 14 is clamped to 14 (RFC 7323).
- A timestamp option whose length is not 10 is treated as unknown, not as an
  error.
- At most three SACK blocks are kept.
- SACK blocks are emitted only on ACK segments that do not also carry
  SACK-permitted, but `headerLen` always reserves room for them; the spare
  room is zero-filled, exactly as smoltcp does.

One representation differs from smoltcp's: `sackRanges` is a list of at most
three blocks, where smoltcp uses `[Option<(u32, u32)>; 3]`. smoltcp's `emit`
skips the `None` entries, so both describe the same wire bytes.

`Smollet.Wire.TCPRoundTrip` proves that parsing an emitted segment recovers
it, for any representation satisfying `TcpRepr.WellFormed`, between any two
addresses.
-/

namespace Smollet.Wire

open Std.Net (IPAddr)
open Checksum

/-! ## Pseudo-header -/

/-- The sum of the address's 16-bit words, from its octets or segments:
`sumWords (ipBytes a)` without building the bytes (`addrSum_eq`). The
pseudo-header takes it twice for every segment sent and received, and
building IPv6's 16 bytes each time cost IPv6 several per cent of its
throughput (#52). -/
def addrSum : IPAddr → Nat
  | .v4 a =>
    let o := a.octets
    o[0].toNat * 256 + o[1].toNat + (o[2].toNat * 256 + o[3].toNat)
  | .v6 a =>
    let s := a.segments
    s[0].toNat + s[1].toNat + s[2].toNat + s[3].toNat + s[4].toNat + s[5].toNat + s[6].toNat +
      s[7].toNat

private theorem toNat_hi_lo (x : UInt16) :
    (x >>> 8).toUInt8.toNat * 256 + x.toUInt8.toNat = x.toNat := by
  have := x.toNat_lt
  have h : 2 ^ ((8 : UInt16).toNat % 16) = 256 := by decide
  simp only [UInt16.toNat_toUInt8, UInt16.toNat_shiftRight, Nat.shiftRight_eq_div_pow, h]
  omega

theorem addrSum_eq (a : IPAddr) : addrSum a = sumWords (ipBytes a) := by
  cases a with
  | v4 a =>
    show _ = sumWords (addrBytes a)
    simp only [addrSum, addrBytes_eq, sumWords_cons_cons, sumWords_nil]
    omega
  | v6 a =>
    simp only [addrSum, ipBytes, ipv6Bytes, sumWords_cons_cons, sumWords_nil, toNat_hi_lo]
    omega

/-- The pseudo-header sum, as smoltcp's `checksum::pseudo_header`: the
addresses' bytes, then the protocol and the length.

- Between IPv4 addresses it is RFC 9293 §3.1's pseudo-header, as smoltcp's
  `pseudo_header_v4`.
- Between IPv6 addresses it is smoltcp's `pseudo_header_v6`, which lays out
  the protocol and length as IPv4's does. RFC 8200 §8.1 puts a 32-bit
  length and then the next header in the last eight bytes; their sum is the
  same for every length under 2¹⁶.
- smoltcp truncates the length to 16 bits for both families. IPv4's length
  field and IPv6's payload length field both bound it, since jumbograms are
  left out (ADR 0012).
- Between an IPv4 and an IPv6 address, where smoltcp's `pseudo_header`
  reaches `unreachable!()`, it is the same sum. No IP header carries such a
  pair, and the engine refuses one (`Socket.accepts`, `Socket.connect`), so
  `parse` and `emit` stay total without asking which pairs they are given.

The addresses are summed from their fields (`addrSum`); `pseudoHeader_eq`
gives the sum over their bytes. -/
def pseudoHeader (src dst : IPAddr) (proto : IpProtocol) (len : Nat) : UInt16 :=
  combine [ofSum (addrSum src), ofSum (addrSum dst),
    ofSum (sumWords ([0, proto.val] ++ u16Bytes (UInt16.ofNat len)))]

/-- The pseudo-header sum over the addresses' bytes, as smoltcp's
`pseudo_header` reads them. -/
theorem pseudoHeader_eq (src dst : IPAddr) (proto : IpProtocol) (len : Nat) :
    pseudoHeader src dst proto len =
      combine [ofSum (sumWords (ipBytes src)), ofSum (sumWords (ipBytes dst)),
        ofSum (sumWords ([0, proto.val] ++ u16Bytes (UInt16.ofNat len)))] := by
  simp only [pseudoHeader, addrSum_eq]

/-! ## Representation -/

/-- The control flag a segment carries. -/
inductive Control where
  | none
  | psh
  | syn
  | fin
  | rst
  deriving DecidableEq, Repr, Inhabited

/-- Sequence space a control flag occupies. -/
def Control.len : Control → Nat
  | .syn | .fin => 1
  | _ => 0

/-- The flag bits a control value sets in the flags word. -/
def Control.bits : Control → Nat
  | .none => 0
  | .psh => 0x08
  | .syn => 0x02
  | .fin => 0x01
  | .rst => 0x04

/-- The RFC 7323 timestamp option. -/
structure Timestamp where
  tsval : UInt32
  tsecr : UInt32
  deriving DecidableEq, Repr, Inhabited

/-- A high-level TCP segment. Mirrors smoltcp's `tcp::Repr`. The fields a
segment may leave out default to absent: no flag, ACK, options or payload. -/
structure TcpRepr where
  srcPort : UInt16
  dstPort : UInt16
  control : Control := .none
  seqNumber : SeqNum
  ackNumber : Option SeqNum := none
  windowLen : UInt16
  windowScale : Option UInt8 := none
  maxSegSize : Option UInt16 := none
  sackPermitted : Bool := false
  sackRanges : List (UInt32 × UInt32) := []
  timestamp : Option Timestamp := none
  payload : ByteArray := .empty
  deriving DecidableEq, Inhabited

/-! ## Options -/

/-- A single TCP option. Mirrors smoltcp's `TcpOption`. -/
inductive TcpOption where
  | endOfList
  | noOperation
  | maxSegmentSize (value : UInt16)
  | windowScale (shift : UInt8)
  | sackPermitted
  | sackRange (blocks : List (UInt32 × UInt32))
  | timestamp (tsval tsecr : UInt32)
  | unknown (kind : UInt8) (data : List UInt8)
  deriving DecidableEq, Repr

/-- Read up to `k` SACK blocks of eight bytes each. -/
def sackBlocks : Nat → List UInt8 → List (UInt32 × UInt32)
  | k + 1, a0 :: a1 :: a2 :: a3 :: b0 :: b1 :: b2 :: b3 :: rest =>
    (be32 a0 a1 a2 a3, be32 b0 b1 b2 b3) :: sackBlocks k rest
  | _, _ => []

/-- Decode an option of kind `kind` (not 0 or 1) whose length byte is `n`,
from its `n - 2` data bytes. -/
def decodeOption (kind : UInt8) (n : Nat) (data : List UInt8) : Except ParseError TcpOption :=
  match kind, n with
  | 2, 4 => pure (.maxSegmentSize (be16 (data.getD 0 0) (data.getD 1 0)))
  | 2, _ => throw .malformed
  | 3, 3 => pure (.windowScale (data.getD 0 0))
  | 3, _ => throw .malformed
  | 4, 2 => pure .sackPermitted
  | 4, _ => throw .malformed
  | 5, n =>
    if n < 10 ∨ (n - 2) % 8 ≠ 0 then throw .malformed
    else pure (.sackRange (sackBlocks 3 data))
  | 8, 10 =>
    pure (.timestamp (be32 (data.getD 0 0) (data.getD 1 0) (data.getD 2 0) (data.getD 3 0))
      (be32 (data.getD 4 0) (data.getD 5 0) (data.getD 6 0) (data.getD 7 0)))
  -- A timestamp of another length is unknown, as in smoltcp, not malformed.
  | _, _ => pure (.unknown kind data)

/-- Parse one option, returning it and the bytes after it.
Mirrors smoltcp's `TcpOption::parse`. -/
def parseOption : List UInt8 → Except ParseError (TcpOption × List UInt8)
  | [] => throw .truncated
  | kind :: rest =>
    if kind = 0 then pure (.endOfList, rest)
    else if kind = 1 then pure (.noOperation, rest)
    else match rest with
      | [] => throw .truncated
      | lenByte :: rest =>
        let n := lenByte.toNat
        if n < 2 ∨ rest.length < n - 2 then throw .truncated
        else do
          let opt ← decodeOption kind n (rest.take (n - 2))
          pure (opt, rest.drop (n - 2))

theorem parseOption_length {l : List UInt8} {o : TcpOption} {rest : List UInt8}
    (h : parseOption l = .ok (o, rest)) : rest.length < l.length := by
  match l with
  | [] => simp [parseOption] at h
  | kind :: tl =>
    simp only [parseOption] at h
    split at h
    · cases h; simp
    split at h
    · cases h; simp
    match tl with
    | [] => cases h
    | lenByte :: tl =>
      simp only at h
      split at h
      · cases h
      cases hd : decodeOption kind lenByte.toNat (tl.take (lenByte.toNat - 2)) with
      | error e => simp [hd] at h; cases h
      | ok v =>
        simp only [hd] at h
        cases h
        simp
        omega

/-- The options a segment carries, as `Repr::parse` collects them. -/
structure OptionSummary where
  maxSegSize : Option UInt16 := none
  windowScale : Option UInt8 := none
  sackPermitted : Bool := false
  sackRanges : List (UInt32 × UInt32) := []
  timestamp : Option Timestamp := none
  deriving DecidableEq, Repr, Inhabited

/-- Fold one option into the summary; `none` means stop (end-of-list). -/
def OptionSummary.step (acc : OptionSummary) : TcpOption → Option OptionSummary
  | .endOfList => none
  | .maxSegmentSize v => some { acc with maxSegSize := some v }
  | .windowScale v => some { acc with windowScale := some (if v > 14 then 14 else v) }
  | .sackPermitted => some { acc with sackPermitted := true }
  | .sackRange blocks => some { acc with sackRanges := blocks }
  | .timestamp tsval tsecr => some { acc with timestamp := some ⟨tsval, tsecr⟩ }
  | .noOperation | .unknown _ _ => some acc

/-- Parse an option list, stopping at end-of-list. Mirrors the loop in
smoltcp's `Repr::parse`. -/
def parseOptions (l : List UInt8) (acc : OptionSummary) : Except ParseError OptionSummary :=
  match l with
  | [] => pure acc
  | b :: bs =>
    match h : parseOption (b :: bs) with
    | .error e => throw e
    | .ok (opt, rest) =>
      have : rest.length < (b :: bs).length := parseOption_length h
      match acc.step opt with
      | none => pure acc
      | some acc => parseOptions rest acc
termination_by l.length

theorem parseOptions_nil (acc : OptionSummary) : parseOptions [] acc = .ok acc := by
  rw [parseOptions.eq_def]; rfl

theorem parseOptions_cons {b : UInt8} {bs : List UInt8} {opt : TcpOption} {rest : List UInt8}
    (acc : OptionSummary) (h : parseOption (b :: bs) = .ok (opt, rest)) :
    parseOptions (b :: bs) acc =
      match acc.step opt with
      | none => .ok acc
      | some acc => parseOptions rest acc := by
  rw [parseOptions.eq_def]
  simp only
  split <;> simp_all <;> rfl

namespace TcpRepr

/-! ## Emission -/

/-- Round up to a multiple of 4. -/
def roundUp4 (n : Nat) : Nat := (n + 3) / 4 * 4

/-- Header length before padding to a multiple of 4. -/
def unpaddedHeaderLen (r : TcpRepr) : Nat :=
  20 + (if r.maxSegSize.isSome then 4 else 0) + (if r.windowScale.isSome then 3 else 0)
    + (if r.sackPermitted then 2 else 0) + (if r.timestamp.isSome then 10 else 0)
    + (if r.sackRanges.isEmpty then 0 else 8 * r.sackRanges.length + 2)

/-- Header length, as smoltcp's `Repr::header_len`: always a multiple of 4, and
reserving space for SACK blocks even when they will not be emitted. -/
def headerLen (r : TcpRepr) : Nat := roundUp4 r.unpaddedHeaderLen

/-- Encode SACK blocks. -/
def sackBytes (blocks : List (UInt32 × UInt32)) : List UInt8 :=
  blocks.flatMap fun (l, r) => u32Bytes l ++ u32Bytes r

/-- The options smoltcp emits, in its order, before padding. -/
def optionBytes (r : TcpRepr) : List UInt8 :=
  (match r.maxSegSize with
    | some v => [2, 4] ++ u16Bytes v
    | none => [])
  ++ (match r.windowScale with
    | some v => [3, 3, v]
    | none => [])
  ++ (if r.sackPermitted then [4, 2]
      else if r.ackNumber.isSome ∧ ¬ r.sackRanges.isEmpty then
        [5, UInt8.ofNat (8 * r.sackRanges.length + 2)] ++ sackBytes r.sackRanges
      else [])
  ++ (match r.timestamp with
    | some ts => [8, 10] ++ u32Bytes ts.tsval ++ u32Bytes ts.tsecr
    | none => [])

/-- The option area, zero-padded (end-of-list) to the header length. -/
def paddedOptions (r : TcpRepr) : List UInt8 :=
  r.optionBytes ++ List.replicate (r.headerLen - 20 - r.optionBytes.length) 0

/-- The flags word: data offset in the top four bits, then the control bits. -/
def flagsWord (r : TcpRepr) : UInt16 :=
  UInt16.ofNat (r.headerLen / 4 * 4096 + r.control.bits + (if r.ackNumber.isSome then 0x10 else 0))

/-- Header bytes before the checksum field. -/
def preChecksum (r : TcpRepr) : List UInt8 :=
  u16Bytes r.srcPort ++ u16Bytes r.dstPort ++ u32Bytes r.seqNumber.val
    ++ u32Bytes (r.ackNumber.getD ⟨0⟩).val ++ u16Bytes r.flagsWord ++ u16Bytes r.windowLen

/-- Header bytes after the checksum field: urgent pointer and options. -/
def postChecksum (r : TcpRepr) : List UInt8 := [0, 0] ++ r.paddedOptions

/-- The checksum, from the pseudo-header and the segment with the field zeroed.
The payload is summed in place. -/
def checksum (r : TcpRepr) (src dst : IPAddr) : UInt16 :=
  ~~~ combine [pseudoHeader src dst .tcp (r.headerLen + r.payload.size),
    ofSum (sumWords (r.preChecksum ++ [0, 0] ++ r.postChecksum)
      + sumFrom r.payload r.payload.size 0 0)]

/-- The header bytes, checksum included. -/
def headerBytes (r : TcpRepr) (src dst : IPAddr) : List UInt8 :=
  r.preChecksum ++ u16Bytes (r.checksum src dst) ++ r.postChecksum

/-- Emit a segment between `src` and `dst`. -/
def emit (r : TcpRepr) (src dst : IPAddr) : ByteArray :=
  ofBytes (r.headerBytes src dst) ++ r.payload

/-! ## Parsing -/

/-- Parse a segment received from `src` for `dst`. Mirrors smoltcp's
`Repr::parse`, with the checksum always verified. -/
def parse (src dst : IPAddr) (b : ByteArray) : Except ParseError TcpRepr := do
  let len := b.size
  if len < 20 then throw .truncated
  let flags := (rd16 b 12).toNat
  let hl := flags / 4096 * 4
  if len < hl then throw .truncated
  if hl < 20 then throw .malformed
  let srcPort := rd16 b 0
  let dstPort := rd16 b 2
  if srcPort = 0 ∨ dstPort = 0 then throw .malformed
  if combine [pseudoHeader src dst .tcp len, data b] ≠ 0xFFFF then throw .badChecksum
  let fin := flags % 2 = 1
  let syn := flags / 2 % 2 = 1
  let rst := flags / 4 % 2 = 1
  let psh := flags / 8 % 2 = 1
  let ack := flags / 16 % 2 = 1
  let control ← match decide syn, decide fin, decide rst, decide psh with
    | false, false, false, false => pure Control.none
    | false, false, false, true => pure .psh
    | true, false, false, _ => pure .syn
    | false, true, false, _ => pure .fin
    | false, false, true, _ => pure .rst
    | _, _, _, _ => throw .malformed
  let opts ← parseOptions (b.extract 20 hl).bytes {}
  return {
    srcPort, dstPort, control
    seqNumber := ⟨rd32 b 4⟩
    ackNumber := if ack then some ⟨rd32 b 8⟩ else none
    windowLen := rd16 b 14
    windowScale := opts.windowScale
    maxSegSize := opts.maxSegSize
    sackPermitted := opts.sackPermitted
    sackRanges := opts.sackRanges
    timestamp := opts.timestamp
    payload := b.extract hl len }

/-- Sequence space the segment occupies. -/
def segmentLen (r : TcpRepr) : Nat := r.payload.size + r.control.len

end TcpRepr

end Smollet.Wire
