import Std.Net.Addr

/-!
# IP addresses

What the engine and the interface ask of an address, over `Std.Net`'s
`IPAddr`, `IPv4Addr` and `IPv6Addr`.

The TCP core takes `IPAddr`, as smoltcp's takes `IpAddress`, and looks at
the family only where smoltcp does (ADR 0012): the IP header's length in
the MSS (`ipHeaderLen`), the address bytes in the four-tuple `isnFor`
hashes (`ipBytes`), and the checksum's pseudo-header, which sums the
addresses from their fields (`Wire.addrSum`, equal to the sum of their
`ipBytes` by `Wire.addrSum_eq`).

The address classes serve `connect` and the interface. On an IPv4 address
each computes exactly what smollet computed before it took `IPAddr`; the
IPv6 cases are smoltcp's, and serve the interface's IPv6 layer too. The
IPv6 scopes serve `sourceAddressIPv6`, smoltcp's choice of a source address
for an IPv6 destination, which `Context.sourceAddress` makes for `connect`
and the interface for an ICMPv6 reply.
-/

namespace Smollet

open Std.Net

/-! ## Bytes -/

/-- The IPv4 address as a 32-bit number, first octet most significant. -/
def addrBits (a : IPv4Addr) : UInt32 :=
  a.octets.foldl (fun acc o => (acc <<< 8) ||| o.toUInt32) 0

/-- The IPv4 address with the given bits, first octet most significant. -/
def addrOfBits (u : UInt32) : IPv4Addr :=
  ⟨#v[(u >>> 24).toUInt8, (u >>> 16).toUInt8, (u >>> 8).toUInt8, u.toUInt8]⟩

/-- The IPv6 address's 16 bytes in network order, each 16-bit segment high
byte first. Written out byte by byte: the checksum's pseudo-header and the
IPv6 header take it for every segment, and folding a list over the
segments cost IPv6 several per cent of its throughput (#52). -/
def ipv6Bytes (a : IPv6Addr) : List UInt8 :=
  let s := a.segments
  [(s[0] >>> 8).toUInt8, s[0].toUInt8, (s[1] >>> 8).toUInt8, s[1].toUInt8,
    (s[2] >>> 8).toUInt8, s[2].toUInt8, (s[3] >>> 8).toUInt8, s[3].toUInt8,
    (s[4] >>> 8).toUInt8, s[4].toUInt8, (s[5] >>> 8).toUInt8, s[5].toUInt8,
    (s[6] >>> 8).toUInt8, s[6].toUInt8, (s[7] >>> 8).toUInt8, s[7].toUInt8]

/-- The address's bytes in network order, as smoltcp's `as_bytes`: 4 for
IPv4, 16 for IPv6. -/
def ipBytes : IPAddr → List UInt8
  | .v4 a => a.octets.toList
  | .v6 a => ipv6Bytes a

/-! ## Equality

`Std.Net` derives `DecidableEq` for its addresses, which compiles to a
comparison of the address vectors through `Array.isEqv` with boxed
closures. The engine compares addresses for every socket a segment might
belong to (`Socket.accepts`) and every socket egress asks for a segment
(`Context.hasIpAddr`), so these compare the fields directly (#63). The
`@[csimp]` lemmas below have the compiler use them wherever `Std.Net`'s
instances appear in smollet's code, `==` and the instances derived from
them (`Endpoint`, `Tuple`) included. Proofs still see `Std.Net`'s
instances: two `Decidable` instances of one proposition are equal. -/

/-- Whether two IPv4 addresses are equal, octet by octet. -/
def ipv4Eq (a b : IPv4Addr) : Bool :=
  a.octets[0] == b.octets[0] && a.octets[1] == b.octets[1] &&
    a.octets[2] == b.octets[2] && a.octets[3] == b.octets[3]

theorem ipv4Eq_iff {a b : IPv4Addr} : ipv4Eq a b = true ↔ a = b := by
  constructor
  · intro h
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    simp only [ipv4Eq, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
    congr 1
    ext i hi
    match i, hi with
    | 0, _ => exact h0
    | 1, _ => exact h1
    | 2, _ => exact h2
    | 3, _ => exact h3
  · rintro rfl; simp [ipv4Eq]

/-- Whether two IPv6 addresses are equal, segment by segment. -/
def ipv6Eq (a b : IPv6Addr) : Bool :=
  let s := a.segments
  let t := b.segments
  s[0] == t[0] && s[1] == t[1] && s[2] == t[2] && s[3] == t[3] &&
    s[4] == t[4] && s[5] == t[5] && s[6] == t[6] && s[7] == t[7]

theorem ipv6Eq_iff {a b : IPv6Addr} : ipv6Eq a b = true ↔ a = b := by
  constructor
  · intro h
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    simp only [ipv6Eq, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
    congr 1
    ext i hi
    match i, hi with
    | 0, _ => exact h0
    | 1, _ => exact h1
    | 2, _ => exact h2
    | 3, _ => exact h3
    | 4, _ => exact h4
    | 5, _ => exact h5
    | 6, _ => exact h6
    | 7, _ => exact h7
  · rintro rfl; simp [ipv6Eq]

/-- Whether two addresses are equal: of one family, with equal fields. -/
def ipEq : IPAddr → IPAddr → Bool
  | .v4 a, .v4 b => ipv4Eq a b
  | .v6 a, .v6 b => ipv6Eq a b
  | _, _ => false

theorem ipEq_iff {a b : IPAddr} : ipEq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [ipEq, ipv4Eq_iff, ipv6Eq_iff]

/-- `DecidableEq IPv4Addr` by `ipv4Eq`. -/
def decEqIPv4 (a b : IPv4Addr) : Decidable (a = b) := decidable_of_iff _ ipv4Eq_iff

/-- `DecidableEq IPv6Addr` by `ipv6Eq`. -/
def decEqIPv6 (a b : IPv6Addr) : Decidable (a = b) := decidable_of_iff _ ipv6Eq_iff

/-- `DecidableEq IPAddr` by `ipEq`. -/
def decEqIP (a b : IPAddr) : Decidable (a = b) := decidable_of_iff _ ipEq_iff

@[csimp] theorem instDecidableEqIPv4Addr_eq : @instDecidableEqIPv4Addr = @decEqIPv4 := by
  funext a b; exact Subsingleton.elim _ _

@[csimp] theorem instDecidableEqIPv6Addr_eq : @instDecidableEqIPv6Addr = @decEqIPv6 := by
  funext a b; exact Subsingleton.elim _ _

@[csimp] theorem instDecidableEqIPAddr_eq : @instDecidableEqIPAddr = @decEqIP := by
  funext a b; exact Subsingleton.elim _ _

/-! ## Hashing

`Std.Net` gives its addresses no `Hashable`. The interface keys its
connections by their four-tuples (#64), so these hash the fields, as
`ipEq` compares them. -/

instance : Hashable IPv4Addr where
  hash a := hash (addrBits a)

instance : Hashable IPv6Addr where
  hash a :=
    let s := a.segments
    mixHash (mixHash (mixHash (hash s[0]) (hash s[1])) (mixHash (hash s[2]) (hash s[3])))
      (mixHash (mixHash (hash s[4]) (hash s[5])) (mixHash (hash s[6]) (hash s[7])))

instance : Hashable IPAddr where
  hash
    | .v4 a => mixHash 4 (hash a)
    | .v6 a => mixHash 6 (hash a)

/-! ## Lengths -/

/-- The IP header's length without options: smoltcp's `IPV4_HEADER_LEN`
or `IPV6_HEADER_LEN`. -/
def ipHeaderLen : IPAddr → Nat
  | .v4 _ => 20
  | .v6 _ => 40

/-- The longest prefix an address of this family has. -/
def maxPrefixLen : IPAddr → Nat
  | .v4 _ => 32
  | .v6 _ => 128

/-- Whether `a` and `b` agree in their first `n` bits, the first byte's
high bit first: smoltcp's comparison of two `Ipv6Address::mask`s. -/
def prefixMatches (a b : List UInt8) (n : Nat) : Bool :=
  let k := n / 8
  let r := n % 8
  a.take k == b.take k && (r == 0 || ((a.getD k 0 ^^^ b.getD k 0) >>> (8 - r).toUInt8) == 0)

/-! ## Address classes -/

/-- `0.0.0.0` or `::`: smoltcp's `is_unspecified`. -/
def isUnspecified : IPAddr → Bool
  | .v4 a => addrBits a == 0
  | .v6 a => a.segments.all (· == 0)

/-- `255.255.255.255`, IPv4's limited broadcast address. IPv6 has no
broadcast. -/
def isBroadcast (a : IPv4Addr) : Bool := addrBits a == 0xFFFFFFFF

/-- `224.0.0.0/4` or `ff00::/8`: smoltcp's `is_multicast`. -/
def isMulticast : IPAddr → Bool
  | .v4 a => addrBits a >>> 28 == 0xE
  | .v6 a => a.segments[0] >>> 8 == 0xFF

/-- smoltcp's `x_is_unicast`: neither multicast nor unspecified, and for
IPv4 not the limited broadcast address either. -/
def isUnicast (a : IPAddr) : Bool :=
  match a with
  | .v4 v => !(isBroadcast v || isMulticast a || isUnspecified a)
  | .v6 _ => !(isMulticast a || isUnspecified a)

/-! ## IPv4-mapped addresses

`::ffff:a.b.c.d` names IPv4's `a.b.c.d` to an IPv6 socket (RFC 4291
§2.5.5.2). Only the socket API uses them (ADR 0012): the engine and the
wire carry the IPv4 address. -/

/-- `::ffff:a.b.c.d`, the IPv4-mapped form of `a.b.c.d`. -/
def ipv4Mapped (a : IPv4Addr) : IPv6Addr :=
  let o := a.octets
  IPv6Addr.ofParts 0 0 0 0 0 0xffff
    (o[0].toUInt16 <<< 8 ||| o[1].toUInt16) (o[2].toUInt16 <<< 8 ||| o[3].toUInt16)

/-- The IPv4 address `a` maps, if it is IPv4-mapped. -/
def unmapIpv4 (a : IPv6Addr) : Option IPv4Addr :=
  let s := a.segments
  if s.toList.take 6 == [0, 0, 0, 0, 0, 0xffff] then
    some ⟨#v[(s[6] >>> 8).toUInt8, s[6].toUInt8, (s[7] >>> 8).toUInt8, s[7].toUInt8]⟩
  else none

/-! ## Solicited-node groups -/

/-- smoltcp's `solicited_node`: the solicited-node group of `a`, its
low-order 24 bits appended to `ff02::1:ff00:0/104` (RFC 4291 §2.7.1).
smoltcp asserts that `a` is unicast; this is total, and gives the same
group for any address. -/
def solicitedNode (a : IPv6Addr) : IPv6Addr :=
  IPv6Addr.ofParts 0xff02 0 0 0 0 1 ((0xff00 : UInt16) ||| (a.segments[6] &&& 0xff)) a.segments[7]

/-! ## IPv6 scopes

What smoltcp's `get_source_address_ipv6` and its IPv6 layer ask of an
IPv6 address. -/

/-- `::1`, IPv6's loopback address. -/
def ipv6Loopback : IPv6Addr := IPv6Addr.ofParts 0 0 0 0 0 0 0 1

/-- `::1` alone: Rust's `Ipv6Addr::is_loopback`, which smoltcp uses. -/
def isLoopback (a : IPv6Addr) : Bool := a == ipv6Loopback

/-- smoltcp's `is_link_local`: the first 64 bits are `fe80::`. RFC 4291
reserves all of `fe80::/10` for link-local addresses, but smoltcp takes
only `fe80::/64`, and this keeps its test. -/
def isLinkLocal (a : IPv6Addr) : Bool :=
  a.segments.toList.take 4 == [0xfe80, 0, 0, 0]

/-- `fc00::/7`, a unique local address: Rust's `Ipv6Addr::is_unique_local`. -/
def isUniqueLocal (a : IPv6Addr) : Bool := a.segments[0] &&& 0xfe00 == 0xfc00

/-- `2000::/3`: smoltcp's `is_global_unicast`. -/
def isGlobalUnicast (a : IPv6Addr) : Bool := a.segments[0] >>> 13 == 1

/-- smoltcp's `x_multicast_scope`, as the number its `MulticastScope` has:
1 interface-local, 2 link-local, 4 admin-local, 5 site-local,
8 organization-local, 14 global, 255 unknown. A multicast address has the
scope its scope field gives, or unknown for a value smoltcp does not name.
A unicast address is link-local, global if unique local (RFC 6724 §3.1) or
global unicast, and unknown otherwise, `::1` included. -/
def multicastScope (a : IPv6Addr) : UInt8 :=
  if isMulticast (.v6 a) then
    match (a.segments[0] &&& 0xf).toUInt8 with
    | 0x1 => 0x1
    | 0x2 => 0x2
    | 0x4 => 0x4
    | 0x5 => 0x5
    | 0x8 => 0x8
    | 0xe => 0xe
    | _ => 0xff
  else if isLinkLocal a then 0x2
  else if isUniqueLocal a || isGlobalUnicast a then 0xe
  else 0xff

/-- The number of leading bits `a` and `b` share, at most `limit`: RFC 6724
§2.2's common prefix length, as smoltcp's `common_prefix_length` counts it
against a CIDR's prefix. -/
def commonPrefixLen (a b : IPv6Addr) (limit : Nat) : Nat :=
  let rec go : List UInt8 → List UInt8 → Nat
    | x :: xs, y :: ys =>
      if x == y then 8 + go xs ys
      else (List.range 8).find? (fun i => ((x ^^^ y) >>> (7 - i).toUInt8) &&& 1 == 1) |>.getD 8
    | _, _ => 0
  min (go (ipv6Bytes a) (ipv6Bytes b)) limit

/-! ## Source addresses -/

/-- smoltcp's `get_source_address_ipv6`, for a specified destination: RFC
6724's source address selection, as far as smoltcp takes it. `cands` are
the interface's IPv6 addresses with their prefixes, in order, and the
first of them starts as the choice, even if it could not be a source.

Each address that could be a source replaces the choice by rule 1 (it is
the destination), rule 2 (its scope suits the destination's better) and
rule 8 (it shares a longer prefix with the destination), tested in turn
against the choice as each earlier rule left it, as smoltcp does. An
address cannot be a source if it is unspecified or multicast, or if the
destination is link-local and it is not. Rules 3 to 7 are not
implemented, as in smoltcp.

smoltcp's `is_candidate_source_address` says a link-local multicast
destination may take a link-local multicast source, but its code refuses
every multicast source, so no destination takes one. Its test of a
link-local multicast destination against a multicast source of wider scope
refuses nothing the multicast test does not, and is left out here. -/
def sourceAddressIPv6 (cands : List (IPv6Addr × Nat)) (dst : IPv6Addr) : IPv6Addr :=
  match cands with
  | [] => ipv6Loopback
  | first :: _ =>
    let possible (src : IPv6Addr) : Bool :=
      !(isLinkLocal dst && !isLinkLocal src) && !(isUnspecified (.v6 src) || isMulticast (.v6 src))
    let scope := multicastScope
    let cpl (c : IPv6Addr × Nat) : Nat := commonPrefixLen c.1 dst c.2
    let choose (cand addr : IPv6Addr × Nat) : IPv6Addr × Nat := Id.run do
      if !possible addr.1 then return cand
      let mut cand := cand
      if cand.1 != dst && addr.1 == dst then cand := addr
      if scope cand.1 < scope addr.1 then
        if scope cand.1 < scope dst then cand := addr
      else if scope addr.1 > scope dst then cand := addr
      if cpl cand < cpl addr then cand := addr
      return cand
    (cands.foldl choose first).1

end Smollet
