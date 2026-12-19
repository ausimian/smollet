import Smollet
import Tests.Harness

/-!
# Wire-format fixtures

Byte fixtures lifted from smoltcp 0.14.0's own `wire::ipv4`, `wire::icmpv4`
and `wire::tcp` unit tests, checking that the Lean encoders and decoders agree with smoltcp
byte for byte.
-/

namespace Smollet.Tests.Wire

open Smollet Smollet.Wire
open Std.Net (IPv4Addr)

def addr (a b c d : UInt8) : IPv4Addr := ⟨#v[a, b, c, d]⟩

def ba (l : List UInt8) : ByteArray := ofBytes l

def isOk {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

/-- Whether a parse succeeded with exactly `expected`. -/
def okEq {ε α : Type} [DecidableEq α] (r : Except ε α) (expected : α) : Bool :=
  match r with
  | .ok a => decide (a = expected)
  | .error _ => false

/-! ## IPv4 (smoltcp `wire::ipv4::test`) -/

def ipv4ReprBytes : List UInt8 :=
  [0x45, 0x00, 0x00, 0x18, 0x00, 0x00, 0x40, 0x00, 0x40, 0x01, 0xd2, 0x79, 0x11, 0x12, 0x13,
   0x14, 0x21, 0x22, 0x23, 0x24, 0xaa, 0x00, 0x00, 0xff]

def ipv4Payload : List UInt8 := [0xaa, 0x00, 0x00, 0xff]

def ipv4Repr : Ipv4Repr :=
  { src := addr 0x11 0x12 0x13 0x14, dst := addr 0x21 0x22 0x23 0x24
    protocol := .icmp, payloadLen := 4, hopLimit := 64 }

/-- smoltcp's fragment fixture: total length 30, fragment offset 0x203 × 8. -/
def ipv4FragmentBytes : List UInt8 :=
  [0x45, 0x00, 0x00, 0x1e, 0x01, 0x02, 0x62, 0x03, 0x1a, 0x01, 0xd5, 0x6e, 0x11, 0x12, 0x13,
   0x14, 0x21, 0x22, 0x23, 0x24, 0xaa, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xff]

def ipv4 : TestM Unit := do
  -- test_emit
  checkEq "emit" (ipv4Repr.emit (ba ipv4Payload)).bytes ipv4ReprBytes
  -- test_parse
  match Ipv4Repr.parse (ba ipv4ReprBytes) with
  | .ok (r, p) =>
    check "parse repr" (r == ipv4Repr)
    checkEq "parse payload" p.bytes ipv4Payload
  | .error e => check "parse" false s!"{repr e}"
  -- test_parse_bad_version
  checkEq "bad version" (isOk (Ipv4Repr.parse (ba (0x65 :: ipv4ReprBytes.tail)))) false
  -- test_parse_total_len_less_than_header_len
  checkEq "total < header" (isOk (Ipv4Repr.parse (ba (0x09 :: ipv4ReprBytes.tail)))) false
  -- the fragment fixture has a valid checksum but is a fragment
  checkEq "fragment checksum"
    (Checksum.data (ba ipv4FragmentBytes) 20) 0xFFFF
  checkEq "fragment rejected"
    (match Ipv4Repr.parse (ba ipv4FragmentBytes) with
      | .error .unsupported => true | _ => false) true
  -- truncated
  checkEq "truncated" (isOk (Ipv4Repr.parse (ba (ipv4ReprBytes.take 19)))) false
  -- corrupted checksum
  checkEq "bad checksum"
    (match Ipv4Repr.parse (ba (ipv4ReprBytes.set 11 0x7a)) with
      | .error .badChecksum => true | _ => false) true

/-! ## TCP (smoltcp `wire::tcp::test`) -/

def srcAddr := addr 192 168 1 1
def dstAddr := addr 192 168 1 2

def tcpPacketBytes : List UInt8 :=
  [0xbf, 0x00, 0x00, 0x50, 0x01, 0x23, 0x45, 0x67, 0x89, 0xab, 0xcd, 0xef, 0x60, 0x35, 0x01,
   0x23, 0x01, 0xb6, 0x02, 0x01, 0x03, 0x03, 0x0c, 0x01, 0xaa, 0x00, 0x00, 0xff]

def synPacketBytes : List UInt8 :=
  [0xbf, 0x00, 0x00, 0x50, 0x01, 0x23, 0x45, 0x67, 0x00, 0x00, 0x00, 0x00, 0x50, 0x02, 0x01,
   0x23, 0x7a, 0x8d, 0x00, 0x00, 0xaa, 0x00, 0x00, 0xff]

def payloadBytes : List UInt8 := [0xaa, 0x00, 0x00, 0xff]

def packetRepr : TcpRepr :=
  { srcPort := 48896, dstPort := 80, control := .syn, seqNumber := ⟨0x01234567⟩
    ackNumber := none, windowLen := 0x0123, windowScale := none, maxSegSize := none
    sackPermitted := false, sackRanges := [], timestamp := none, payload := ba payloadBytes }

def optParses (name : String) (opt : TcpOption) (bytes : List UInt8) : TestM Unit :=
  check name (okEq (parseOption bytes) (opt, []))

def tcp : TestM Unit := do
  -- test_deconstruct: the checksum verifies; FIN together with RST is rejected by Repr::parse
  checkEq "deconstruct checksum"
    (Checksum.combine [pseudoHeader srcAddr dstAddr .tcp 28, Checksum.data (ba tcpPacketBytes)])
    0xFFFF
  checkEq "fin+rst rejected"
    (match TcpRepr.parse srcAddr dstAddr (ba tcpPacketBytes) with
      | .error .malformed => true | _ => false) true
  -- test_emit
  checkEq "emit" (packetRepr.emit srcAddr dstAddr).bytes synPacketBytes
  -- test_parse
  check "parse" (okEq (TcpRepr.parse srcAddr dstAddr (ba synPacketBytes)) packetRepr)
  -- test_truncated
  checkEq "truncated" (isOk (TcpRepr.parse srcAddr dstAddr (ba (synPacketBytes.take 19)))) false
  -- test_header_len_multiple_of_4
  checkEq "header len multiple of 4" ({ packetRepr with windowScale := some 0 }.headerLen) 24
  -- test_tcp_options
  optParses "opt end" .endOfList [0x00]
  optParses "opt nop" .noOperation [0x01]
  optParses "opt mss" (.maxSegmentSize 1500) [0x02, 0x04, 0x05, 0xdc]
  optParses "opt ws" (.windowScale 12) [0x03, 0x03, 0x0c]
  optParses "opt sackperm" .sackPermitted [0x04, 0x02]
  optParses "opt sack 1" (.sackRange [(500, 1500)])
    [0x05, 0x0a, 0x00, 0x00, 0x01, 0xf4, 0x00, 0x00, 0x05, 0xdc]
  optParses "opt sack 2" (.sackRange [(875, 1225), (1500, 2500)])
    [0x05, 0x12, 0x00, 0x00, 0x03, 0x6b, 0x00, 0x00, 0x04, 0xc9, 0x00, 0x00, 0x05, 0xdc,
     0x00, 0x00, 0x09, 0xc4]
  optParses "opt sack 3"
    (.sackRange [(875000, 1225000), (1500000, 2500000), (876543210, 876654320)])
    [0x05, 0x1a, 0x00, 0x0d, 0x59, 0xf8, 0x00, 0x12, 0xb1, 0x28, 0x00, 0x16, 0xe3, 0x60,
     0x00, 0x26, 0x25, 0xa0, 0x34, 0x3e, 0xfc, 0xea, 0x34, 0x40, 0xae, 0xf0]
  optParses "opt timestamp" (.timestamp 5000000 7000000)
    [0x08, 0x0a, 0x00, 0x4c, 0x4b, 0x40, 0x00, 0x6a, 0xcf, 0xc0]
  optParses "opt unknown" (.unknown 12 [1, 2, 3]) [0x0c, 0x05, 0x01, 0x02, 0x03]
  -- test_malformed_tcp_options
  for (i, bytes) in [([] : List UInt8), [0xc], [0xc, 0x05, 0x01, 0x02], [0xc, 0x01],
      [0x2, 0x02], [0x3, 0x02]].zipIdx do
    let (bytes, i) := (i, bytes)
    checkEq s!"malformed option {i}" (isOk (parseOption bytes)) false
  -- test_tcp_options_summary
  let summary : OptionSummary :=
    { maxSegSize := some 1460, windowScale := some 7, sackPermitted := true }
  check "options summary"
    (okEq (parseOptions [0x02, 0x04, 0x05, 0xb4, 0x03, 0x03, 0x07, 0x04, 0x02, 0x01, 0x00, 0x00,
        0, 0, 0, 0] {}) summary)
  -- window scale is clamped to 14
  check "window scale clamp" (okEq (parseOptions [0x03, 0x03, 0x0f] {}) { windowScale := some 14 })
  -- a full SYN with options round-trips
  let syn : TcpRepr := { packetRepr with
    maxSegSize := some 1460, windowScale := some 7, sackPermitted := true
    timestamp := some ⟨1, 2⟩ }
  check "syn options round trip" (okEq (TcpRepr.parse srcAddr dstAddr (syn.emit srcAddr dstAddr)) syn)
  -- an ACK with SACK blocks round-trips
  let sack : TcpRepr := { packetRepr with
    control := .none, ackNumber := some ⟨0xfffffff0⟩
    sackRanges := [(1, 2), (3, 4)], timestamp := some ⟨5, 6⟩ }
  check "sack round trip" (okEq (TcpRepr.parse srcAddr dstAddr (sack.emit srcAddr dstAddr)) sack)

/-! ## Sequence numbers (smoltcp `SeqNumber`) -/

/-! ## ICMPv4 (smoltcp `wire::icmpv4::test`) -/

def echoPacketBytes : List UInt8 :=
  [0x08, 0x00, 0x8e, 0xfe, 0x12, 0x34, 0xab, 0xcd, 0xaa, 0x00, 0x00, 0xff]

def echoRepr : Icmpv4Repr := .echoRequest 0x1234 0xabcd (ba [0xaa, 0x00, 0x00, 0xff])

def icmpv4 : TestM Unit := do
  -- test_echo_emit
  checkEq "echo emit" echoRepr.emit.bytes echoPacketBytes
  checkEq "echo buffer_len" echoRepr.bufferLen 12
  -- test_echo_parse
  match Icmpv4Repr.parse (ba echoPacketBytes) with
  | .ok r => check "echo parse" (r == echoRepr)
  | .error e => check "echo parse" false s!"{repr e}"
  -- a reply differs only in its type, and so its checksum
  check "echo reply" (match Icmpv4Repr.parse (Icmpv4Repr.echoReply 7 9 .empty).emit with
    | .ok r => r == .echoReply 7 9 .empty
    | .error _ => false)
  -- test_check_len, and a bad checksum
  checkEq "time exceeded without a quote" (isOk (Icmpv4Repr.parse (ba [0x0b, 0x00, 0xf4, 0xff, 0, 0, 0, 0]))) false
  checkEq "check_len 4" (isOk (Icmpv4Repr.parse (ba [0x0b, 0x00, 0x00, 0x00]))) false
  checkEq "bad checksum" (isOk (Icmpv4Repr.parse (ba (echoPacketBytes.set 2 0)))) false
  -- an echo request with a non-zero code, or an unknown type, is rejected
  checkEq "echo code 1" (isOk (Icmpv4Repr.parse (ba [0x08, 0x01, 0xf7, 0xfe, 0, 0, 0, 0]))) false
  checkEq "unknown type" (isOk (Icmpv4Repr.parse (ba [0x05, 0x00, 0xfa, 0xff, 0, 0, 0, 0]))) false
  -- a destination unreachable message quoting a complete packet round-trips
  let quoted : Ipv4Repr := { ipv4Repr with payloadLen := 8 }
  let du := Icmpv4Repr.dstUnreachable DstUnreachable.protoUnreachable quoted (ba [1, 2, 3, 4, 5, 6, 7, 8])
  check "dst unreachable" (match Icmpv4Repr.parse du.emit with
    | .ok r => r == du
    | .error _ => false)
  checkEq "dst unreachable buffer_len" du.bufferLen 36
  -- smoltcp rejects the usual quote, whose length field exceeds the bytes quoted
  let truncated := Icmpv4Repr.dstUnreachable 3 { quoted with payloadLen := 100 } (ba [1, 2, 3, 4, 5, 6, 7, 8])
  checkEq "truncated quote" (isOk (Icmpv4Repr.parse truncated.emit)) false

def seq : TestM Unit := do
  let a : SeqNum := ⟨0x80000000⟩
  let b : SeqNum := ⟨0⟩
  -- At exactly 2³¹ apart, smoltcp's partial_cmp makes each less than the other
  -- and neither greater, so `max` returns its second argument and `min` its first.
  checkEq "antipode slt" (a.slt b, b.slt a) (true, true)
  checkEq "antipode sgt" (a.sgt b, b.sgt a) (false, false)
  checkEq "antipode max" (SeqNum.max a b) b
  checkEq "antipode min" (SeqNum.min a b) a
  -- Across the wrap.
  let x : SeqNum := ⟨0xfffffff0⟩
  let y := x.add 0x20
  checkEq "wrap" (y.val, x.slt y, y.sgt x, x.sge x, x.sgt x) (0x10, true, true, true, false)
  checkEq "wrap diff" (y.diff x) 0x20
  checkEq "wrap max" (SeqNum.max x y, SeqNum.max y x) (y, y)

end Smollet.Tests.Wire
