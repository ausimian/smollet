import Smollet.Wire.IPv4

/-!
# IPv6 extension headers

Mirrors smoltcp 0.14.0's `wire::ipv6ext_header`: the two bytes every
extension header starts with, its next header and its length, and the data
after them. The interface reads the hop-by-hop header with it.

The length field counts 8-byte units after the first 8 bytes, so the header
is `8 * (length + 1)` bytes, and its data the bytes after the first two.
Parsing, as `Header::check_len` and `Repr::parse` do, needs at least 8 bytes
and then the whole header; bytes past it are not the header's.

`emit` writes the two bytes alone, as smoltcp's does: the data is the
caller's to write after them.
-/

namespace Smollet.Wire

/-- An extension header's first two fields and its data. Mirrors smoltcp's
`Ipv6ExtHeaderRepr`. -/
structure Ipv6ExtHeaderRepr where
  nextHeader : IpProtocol
  /-- The length field: 8-byte units after the first 8 bytes. -/
  length : UInt8
  data : ByteArray
  deriving Inhabited

namespace Ipv6ExtHeaderRepr

/-- `ByteArray` has no `DecidableEq`; compare the bytes. -/
instance : BEq Ipv6ExtHeaderRepr where
  beq a b := a.nextHeader == b.nextHeader && a.length == b.length && a.data.data == b.data.data

/-- The bytes `emit` writes, smoltcp's `header_len`: the next header and the
length. -/
def headerLen : Nat := 2

/-- The header's whole length, as its length field gives it. -/
def totalLen (length : UInt8) : Nat := 8 * (length.toNat + 1)

/-- Parse an extension header at the start of `b`. -/
def parse (b : ByteArray) : Except ParseError Ipv6ExtHeaderRepr := do
  if b.size < 8 then throw .truncated
  let length := rd8 b 1
  if b.size < totalLen length then throw .truncated
  return { nextHeader := ⟨rd8 b 0⟩, length, data := b.extract headerLen (totalLen length) }

/-- The two bytes smoltcp's `emit` writes. -/
def emit (r : Ipv6ExtHeaderRepr) : List UInt8 := [r.nextHeader.val, r.length]

end Ipv6ExtHeaderRepr

end Smollet.Wire
