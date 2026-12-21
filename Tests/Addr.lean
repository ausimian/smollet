import Smollet
import Tests.Harness
import Tests.Vectors

/-!
# Address families

The core takes `IPAddr` and looks at the family in three places only (ADR
0012, #42): the IP header's length in the MSS, the checksum's
pseudo-header, and the bytes the initial sequence number hashes. The IPv6
vectors reach each place; these checks pin each for IPv6 against values
worked out independently of the code, and for IPv4 against what smollet
computed before the core took `IPAddr`. They also check the address
helpers, that a pair of addresses of two families is refused, and that the
vectors' reader reads and prints addresses as smoltcp does.
-/

namespace Smollet.Tests.Addr

open Smollet Smollet.Wire Smollet.TCP
open Std.Net (IPAddr IPv6Addr)

instance : Repr IPAddr := ⟨fun a _ => toString a⟩

def v4 (a b c d : UInt8) : IPAddr := .v4 ⟨#v[a, b, c, d]⟩

def v6 (a b c d e f g h : UInt16) : IPAddr := .v6 (IPv6Addr.ofParts a b c d e f g h)

/-- `fe80::1` and `fe80::2`, smoltcp's IPv6 test addresses. -/
def ll1 : IPAddr := v6 0xfe80 0 0 0 0 0 0 1
def ll2 : IPAddr := v6 0xfe80 0 0 0 0 0 0 2

def here : IPAddr := v4 192 168 1 1
def peer : IPAddr := v4 192 168 1 2

/-! ## Helpers -/

def helpers : TestM Unit := do
  -- IPv4-mapped addresses, which only the socket API uses.
  let a : Std.Net.IPv4Addr := ⟨#v[192, 168, 1, 2]⟩
  checkEq "mapped: ::ffff:192.168.1.2" (IPAddr.v6 (ipv4Mapped a)) (v6 0 0 0 0 0 0xffff 0xc0a8 0x0102)
  checkEq "mapped: unmapped back" ((unmapIpv4 (ipv4Mapped a)).map IPAddr.v4) (some (IPAddr.v4 a))
  checkEq "mapped: ::ffff:0.0.0.0" ((unmapIpv4 (IPv6Addr.ofParts 0 0 0 0 0 0xffff 0 0)).map IPAddr.v4)
    (some (v4 0 0 0 0))
  for (name, x) in [("::", IPv6Addr.ofParts 0 0 0 0 0 0 0 0), ("::1", IPv6Addr.ofParts 0 0 0 0 0 0 0 1),
      ("::fffe:1.2.3.4", IPv6Addr.ofParts 0 0 0 0 0 0xfffe 0x0102 0x0304),
      ("::1:ffff:1.2.3.4", IPv6Addr.ofParts 0 0 0 0 1 0xffff 0x0102 0x0304),
      ("fd00::ffff:1.2.3.4", IPv6Addr.ofParts 0xfd00 0 0 0 0 0xffff 0x0102 0x0304)] do
    checkEq s!"mapped: {name} is not" ((unmapIpv4 x).map IPAddr.v4) none
  checkEq "bytes: IPv4" (ipBytes peer) [192, 168, 1, 2]
  checkEq "bytes: IPv6, segments high byte first" (ipBytes (v6 0xfe80 0 0 0 0 0 0x1234 0xab01))
    [0xfe, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x12, 0x34, 0xab, 0x01]
  -- RFC 4291 §2.7.1: the low-order 24 bits appended to ff02::1:ff00:0/104.
  checkEq "solicited-node groups"
    ([IPv6Addr.ofParts 0xfe80 0 0 0 0 0 0 1, IPv6Addr.ofParts 0x2001 0xdb8 0 0 0 0 0x12ab 0xcdef,
      IPv6Addr.ofParts 0xfdbe 0 0 0 0 0 0xffff 0xffff].map (IPAddr.v6 ∘ solicitedNode))
    [v6 0xff02 0 0 0 0 1 0xff00 1, v6 0xff02 0 0 0 0 1 0xffab 0xcdef,
      v6 0xff02 0 0 0 0 1 0xffff 0xffff]
  checkEq "header lengths" (ipHeaderLen here, ipHeaderLen ll1) (20, 40)
  checkEq "unspecified"
    ([v4 0 0 0 0, v4 0 0 0 1, v6 0 0 0 0 0 0 0 0, v6 0 0 0 0 0 0 0 1].map isUnspecified)
    [true, false, true, false]
  checkEq "unicast"
    ([here, v4 255 255 255 255, v4 224 0 0 1, v4 0 0 0 0, ll1, v6 0xff02 0 0 0 0 0 0 1,
      v6 0 0 0 0 0 0 0 0].map isUnicast)
    [true, false, false, false, true, false, false]
  checkEq "prefix lengths"
    ([(here, 32), (here, 33), (ll1, 128), (ll1, 129)].map fun (a, n) => (Cidr.new? a n).isSome)
    [true, false, true, false]
  let ll64 : Cidr := { address := ll1, prefixLen := 64 }
  let ll10 : Cidr := { address := v6 0xfe80 0 0 0 0 0 0 0, prefixLen := 10 }
  let all6 : Cidr := { address := v6 0 0 0 0 0 0 0 0, prefixLen := 0 }
  let net24 : Cidr := { address := here, prefixLen := 24 }
  checkEq "subnets"
    [ll64.containsAddr ll2, ll64.containsAddr (v6 0xfe80 0 0 1 0 0 0 2),
      ll10.containsAddr (v6 0xfebf 0 0 0 0 0 0 1), ll10.containsAddr (v6 0xfec0 0 0 0 0 0 0 1),
      all6.containsAddr (v6 0x2001 0xdb8 0 0 0 0 0 1), ll64.containsAddr here,
      net24.containsAddr peer, net24.containsAddr ll1]
    [true, false, true, false, true, false, true, false]
  -- smoltcp's `get_source_address`: for IPv4, the first IPv4 address on the
  -- subnet or else the first IPv4 address; for IPv6, by RFC 6724's rules
  -- (`sourceAddresses` below).
  let cx : Context := { now := ⟨0⟩, addresses := [ll64, net24], isn := ⟨0⟩ }
  checkEq "source address" ([peer, v4 10 0 0 1, ll2].map cx.sourceAddress)
    [some here, some here, some ll1]
  checkEq "IPv6 scopes"
    ([ll1, v6 0xfe80 0 0 1 0 0 0 1, v6 0xfd00 0 0 0 0 0 0 1, v6 0x2001 0xdb8 0 0 0 0 0 1,
      v6 0 0 0 0 0 0 0 1, v6 0xff02 0 0 0 0 0 0 1, v6 0xff05 0 0 0 0 0 0 1,
      v6 0xff03 0 0 0 0 0 0 1].map fun a => match a with
        | .v6 a => scope a
        | .v4 _ => 0)
    -- RFC 6724's scopes: `fe80:0:0:1::1` is in `fe80::/10`, so link-local,
    -- as `::1` is (§3.4), and a multicast scope is its field, 3 included.
    -- smoltcp gives all three an unknown scope, 255, above global (#72).
    [0x2, 0x2, 0xe, 0xe, 0x2, 0x2, 0x5, 0x3]

/-! ## IPv6 source addresses

smoltcp 0.14.0's `get_source_address`, `get_source_address_only_link_local`
and `get_source_address_empty_interface` tests
(`src/iface/interface/tests/ipv6.rs`), each a list of destinations and the
source address chosen for each. -/

def cidr6 (a : IPAddr) (n : Nat) : Cidr := (Cidr.new? a n).getD default

def sourceAddresses : TestM Unit := do
  let ownLinkLocal := v6 0xfe80 0 0 0 0 0 0 1
  let ownUniqueLocal1 := v6 0xfd00 0 0 201 1 1 1 2
  let ownUniqueLocal2 := v6 0xfd01 0 0 201 1 1 1 2
  let ownGlobal := v6 0x2001 0x0db8 0x0003 0 0 0 0 1
  let loopback := v6 0 0 0 0 0 0 0 1
  -- ::1, fe80::42, fd00::201:1:1:1:1, fd01::201:1:1:1:1, fd02::201:1:1:1:1,
  -- fd01::201:1:1:1:3, ff02::1, 2001:db8:3::2, 2001:db9:3::2
  let dsts := [loopback, v6 0xfe80 0 0 0 0 0 0 42, v6 0xfd00 0 0 201 1 1 1 1,
    v6 0xfd01 0 0 201 1 1 1 1, v6 0xfd02 0 0 201 1 1 1 1, v6 0xfd01 0 0 201 1 1 1 3,
    v6 0xff02 0 0 0 0 0 0 1, v6 0x2001 0x0db8 0x0003 0 0 0 0 2,
    v6 0x2001 0x0db9 0x0003 0 0 0 0 2]
  let chosen (addresses : List Cidr) : List (Option IPAddr) :=
    let cx : Context := { now := ⟨0⟩, addresses, isn := ⟨0⟩ }
    dsts.map cx.sourceAddress
  -- smoltcp's tests, but for ::1: none of these interfaces holds it, so it
  -- has no source (RFC 6724 §4), where smoltcp answers ::1 whatever the
  -- interface holds (#72).
  checkEq "source address: get_source_address"
    (chosen [cidr6 ownLinkLocal 64, cidr6 ownUniqueLocal1 64, cidr6 ownUniqueLocal2 64,
      cidr6 ownGlobal 64])
    (none :: [ownLinkLocal, ownUniqueLocal1, ownUniqueLocal2, ownUniqueLocal1, ownUniqueLocal2,
      ownLinkLocal, ownGlobal, ownGlobal].map some)
  checkEq "source address: get_source_address_only_link_local"
    (chosen [cidr6 ownLinkLocal 64])
    (none :: (List.replicate 8 ownLinkLocal |>.map some))
  -- With no address, no source at all: smoltcp answers ::1 for every
  -- destination, so a connection to another host went from ::1 (#72).
  checkEq "source address: get_source_address_empty_interface"
    (chosen []) (List.replicate 9 none)
  -- An interface with IPv4 addresses only has no IPv6 address, so no IPv6
  -- source (smoltcp answers ::1), and one with IPv6 addresses only has no
  -- IPv4 source. The unspecified destination, where smoltcp asserts, has
  -- none.
  let only (c : Cidr) : Context := { now := ⟨0⟩, addresses := [c], isn := ⟨0⟩ }
  checkEq "source address: across families"
    ((only (cidr6 here 24)).sourceAddress ll2, (only (cidr6 ll1 64)).sourceAddress peer,
     (only (cidr6 ll1 64)).sourceAddress (v6 0 0 0 0 0 0 0 0))
    (none, none, none)
  -- RFC 6724, where smoltcp departs from it (#72). ::1 is never the source
  -- for another host, wherever it comes in the interface's addresses:
  -- smoltcp gave it an unknown scope, above global, so rule 2 kept it when
  -- it came first, and rule 8 took it when it came later, sharing two bits
  -- with 2001:db8::1 where fdbe::1 shares none.
  let fdbe1 := v6 0xfdbe 0 0 0 0 0 0 1
  let lo := cidr6 loopback 128
  let fdbe := cidr6 fdbe1 64
  let ex := v6 0x2001 0x0db8 0 0 0 0 0 1
  let src (addresses : List Cidr) (dst : IPAddr) : Option IPAddr :=
    ({ now := ⟨0⟩, addresses, isn := ⟨0⟩ } : Context).sourceAddress dst
  checkEq "source address: ::1 first" (src [lo, fdbe] ex) (some fdbe1)
  checkEq "source address: ::1 last" (src [fdbe, lo] ex) (some fdbe1)
  checkEq "source address: ::1 last, unique local" (src [fdbe, lo] (v6 0xfdbe 0 0 0 0 0 0 2)) (some fdbe1)
  checkEq "source address: ::1 last, link-local" (src [fdbe, lo] ll2) (some fdbe1)
  -- An interface holding ::1 alone has a source for ::1 alone.
  checkEq "source address: ::1 alone"
    ([loopback, v6 0xfdbe 0 0 0 0 0 0 2, ex, ll2, v6 0xff02 0 0 0 0 0 0 1].map (src [lo] ·))
    [some loopback, none, none, none, none]
  -- Rule 2's scopes, then rule 8: for a link-local destination a source of
  -- wider scope is a candidate (RFC 6724 §4 asks only that it be on the
  -- same link), and of two, the one with the longer common prefix wins.
  -- smoltcp took only a link-local source, so with none it kept the first
  -- address, 2001:db8::1.
  checkEq "source address: link-local destination, no link-local source"
    (src [cidr6 ex 64, fdbe] ll2) (some fdbe1)
  checkEq "source address: link-local destination" (src [fdbe, cidr6 ll1 64] ll2) (some ll1)
  -- A multicast or unspecified address is never a candidate (§4).
  checkEq "source address: no multicast source"
    (src [cidr6 (v6 0xff02 0 0 0 0 0 0 1) 128, cidr6 (v6 0 0 0 0 0 0 0 0) 128] ex) none

/-! ## The checksum's pseudo-header -/

/-- An ACK|PSH with three bytes, odd so the last word is padded. -/
def segment : TcpRepr :=
  { srcPort := 49500, dstPort := 80, control := .psh, seqNumber := ⟨1000⟩,
    ackNumber := some ⟨500⟩, windowLen := 1024, windowScale := none, maxSegSize := none,
    sackPermitted := false, sackRanges := [], timestamp := none, payload := ⟨#[1, 2, 3]⟩ }

def isParsed (r : Except ParseError TcpRepr) : Bool :=
  match r with
  | .ok r => decide (r = segment)
  | .error _ => false

def checksums : TestM Unit := do
  -- Worked out with RFC 8200 §8.1's layout: a 32-bit length, then three
  -- zero bytes and the next header.
  checkEq "IPv6 checksum" (segment.checksum ll2 ll1) 0xe33a
  -- What smollet computed before the core took `IPAddr`, and RFC 9293's
  -- pseudo-header gives.
  checkEq "IPv4 checksum" (segment.checksum peer here) 0x5ceb
  check "IPv6 round trip" (isParsed (TcpRepr.parse ll2 ll1 (segment.emit ll2 ll1)))
  check "IPv6 checksum checks the addresses"
    (!isParsed (TcpRepr.parse ll2 (v6 0xfe80 0 0 0 0 0 0 3) (segment.emit ll2 ll1)))

/-! ## The MSS -/

/-- The MSS our SYN announces, connecting from `localAddr` to `remote` at the
default MTU of 1500. -/
def synMss (localAddr remote : IPAddr) : Option (Option UInt16) :=
  let cx : Context := { now := ⟨0⟩, addresses := [{ address := localAddr, prefixLen := 0 }],
                        isn := ⟨10000⟩ }
  match (Socket.new 1024 1024).connect cx { addr := remote, port := 80 }
      { addr := some localAddr, port := 49500 } with
  | .ok s => (s.prepare cx).2.map (·.packet.segment.maxSegSize)
  | .error _ => none

def mss : TestM Unit := do
  -- smoltcp's base MSS in its TCP tests: 1460 over IPv4, 1440 over IPv6.
  checkEq "SYN's MSS: IPv4" (synMss here peer) (some (some 1460))
  checkEq "SYN's MSS: IPv6" (synMss ll1 ll2) (some (some 1440))
  let cx : Context := { now := ⟨0⟩, addresses := [], isn := ⟨0⟩ }
  let s := { Socket.new 64 64 with remoteMss := 65535 }
  checkEq "effective MSS" (s.effectiveMss cx here 12, s.effectiveMss cx ll1 12) (1448, 1428)

/-! ## Initial sequence numbers -/

def isn : TestM Unit := do
  let k : IsnSecret := { k0 := 0x0706050403020100, k1 := 0x0f0e0d0c0b0a0908 }
  -- What smollet gave before the core took `IPAddr`.
  checkEq "IPv4 ISNs"
    ((isnFor k ⟨0⟩ { addr := here, port := 80 } { addr := peer, port := 4000 }).val,
     (isnFor k ⟨400⟩ { addr := peer, port := 4000 } { addr := here, port := 80 }).val)
    (1269423179, 2933320359)
  -- The four-tuple in network order: 36 bytes.
  let msg := ByteArray.mk #[0xfe, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 80,
    0xfe, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0x0f, 0xa0]
  checkEq "IPv6 ISN"
    (isnFor k ⟨400⟩ { addr := ll1, port := 80 } { addr := ll2, port := 4000 })
    ⟨100 + (sipHash24 k.k0 k.k1 msg).toUInt32⟩

/-! ## Mixed families -/

def syn : TcpRepr :=
  { srcPort := 49500, dstPort := 80, control := .syn, seqNumber := ⟨1000⟩, ackNumber := none,
    windowLen := 1024, windowScale := none, maxSegSize := none, sackPermitted := false,
    sackRanges := [], timestamp := none, payload := .empty }

def mixed : TestM Unit := do
  let .ok l := (Socket.new 64 64).listen { port := 80 } | check "listen" false
  checkEq "a listener takes a SYN between addresses of one family"
    ([(peer, here), (ll2, ll1), (peer, ll1), (ll2, here)].map fun (src, dst) => l.accepts src dst syn)
    [true, true, false, false]
  let cx : Context :=
    { now := ⟨0⟩, addresses := [{ address := here, prefixLen := 24 }, { address := ll1, prefixLen := 64 }],
      isn := ⟨10000⟩ }
  checkEq "connect across families"
    ([(ll2, here), (peer, ll1)].map fun (remote, localAddr) =>
      match (Socket.new 64 64).connect cx { addr := remote, port := 80 } { addr := some localAddr, port := 49500 } with
      | .error e => some e
      | .ok _ => none)
    [some .unaddressable, some .unaddressable]
  -- The interface sends a segment in a packet of its addresses' family, and
  -- drops one between two families, which smoltcp's `IpRepr::new` panics on.
  let packet (src dst : IPAddr) : TCP.Packet := { src, dst, hopLimit := 64, segment := syn }
  checkEq "interface sends either family, not both"
    ([(here, peer), (ll1, ll2), (here, ll2), (ll1, peer)].map fun (s, d) =>
      match IpPacket.ofTcp (packet s d) with
      | some (.ipv4 _ _) => "ipv4"
      | some (.ipv6 _ _) => "ipv6"
      | none => "none")
    ["ipv4", "ipv6", "none", "none"]

/-! ## Addresses as smoltcp prints them -/

/-- The vectors' reader against Rust's `Display` for `core::net::Ipv6Addr`,
which smoltcp 0.14.0's `Ipv6Address` is. The expected text is what Rust
1.94 prints. -/
def vectorText : TestM Unit := do
  let cases : List (IPAddr × String) := [
    (v6 0 0 0 0 0 0 0 0, "::"), (v6 0 0 0 0 0 0 0 1, "::1"), (v6 0 0 0 0 0 0 0 2, "::2"),
    (ll1, "fe80::1"), (v6 0xfdbe 0 0 0 0 0 0 1, "fdbe::1"),
    -- IPv4-mapped, dotted.
    (v6 0 0 0 0 0 0xffff 0xc000 0x0280, "::ffff:192.0.2.128"),
    -- IPv4-compatible, not dotted: Lean's `toString` prints `::1.2.3.4`.
    (v6 0 0 0 0 0 0 0x0102 0x0304, "::102:304"),
    -- The first of two equal runs is compressed, the longer of two unequal.
    (v6 1 0 0 4 5 0 0 8, "1::4:5:0:0:8"), (v6 1 0 0 4 0 0 0 8, "1:0:0:4::8"),
    -- A single zero is not.
    (v6 1 0 2 3 4 5 6 7, "1:0:2:3:4:5:6:7"),
    (v6 0x2001 0xdb8 0 0 0 0 0 0, "2001:db8::"), (v6 0x2001 0xdb8 0 0 1 0 0 1, "2001:db8::1:0:0:1"),
    (v6 0xabcd 0xef01 0x2345 0x6789 0xabcd 0xef01 0x2345 0x6789,
      "abcd:ef01:2345:6789:abcd:ef01:2345:6789"),
    (here, "192.168.1.1"), (v4 0 0 0 0, "0.0.0.0")]
  for (a, text) in cases do
    checkEq s!"prints {text} as smoltcp does" (Vectors.renderAddr a) text
    checkEq s!"reads {text}" (Vectors.parseAddr text).toOption (some a)
  -- Text smoltcp would print differently is refused, as is a zone.
  checkEq "refuses addresses not as smoltcp prints them"
    (["FE80::1", "fe80:0::1", "fe80::0001", "::0.0.0.2", "fe80::1%eth0", "[fe80::1]", "1.2.3",
      "192.168.1.256"].map fun t => (Vectors.parseAddr t).isOk)
    [false, false, false, false, false, false, false, false]
  -- An endpoint splits at its last colon: smoltcp puts no brackets around
  -- an IPv6 address.
  checkEq "reads endpoints"
    (["fe80::2:49500", ":::0", "192.168.1.2:49500"].map fun t => (Vectors.splitEndpoint t).toOption)
    [some (ll2, 49500), some (v6 0 0 0 0 0 0 0 0, 0), some (peer, 49500)]
  checkEq "refuses malformed endpoints"
    (["fe80::2", "192.168.1.2", "fe80::2:65536", "[fe80::2]:80"].map fun t =>
      (Vectors.splitEndpoint t).isOk)
    [false, false, false, false]

def suite : TestM Unit := do
  helpers
  sourceAddresses
  vectorText
  checksums
  mss
  isn
  mixed

end Smollet.Tests.Addr
