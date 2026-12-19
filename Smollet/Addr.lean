import Std.Net.Addr

/-!
# IP addresses

What the engine and the interface ask of an address, over `Std.Net`'s
`IPAddr`, `IPv4Addr` and `IPv6Addr`.

The TCP core takes `IPAddr`, as smoltcp's takes `IpAddress`, and looks at
the family only where smoltcp does (ADR 0012): the IP header's length in
the MSS (`ipHeaderLen`), and the address bytes in the checksum's
pseudo-header and in the four-tuple `isnFor` hashes (`ipBytes`).

The address classes serve `connect` and the interface. On an IPv4 address
each computes exactly what smollet computed before it took `IPAddr`; the
IPv6 cases are smoltcp's, for the IPv6 layer to come (#42).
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
byte first. -/
def ipv6Bytes (a : IPv6Addr) : List UInt8 :=
  a.segments.toList.flatMap fun (s : UInt16) => [(s >>> 8).toUInt8, s.toUInt8]

/-- The address's bytes in network order, as smoltcp's `as_bytes`: 4 for
IPv4, 16 for IPv6. -/
def ipBytes : IPAddr → List UInt8
  | .v4 a => a.octets.toList
  | .v6 a => ipv6Bytes a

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

end Smollet
