import Smollet.Wire.IPv4

/-!
# IPv6 extension header options

Mirrors smoltcp 0.14.0's `wire::ipv6option`: the options a hop-by-hop
header carries (RFC 8200 §4.2), and what to do with one whose type is not
known.

An option is its type, then, except for Pad1, its data length and data.
Parsing one, as `Ipv6Option::check_len` and `Repr::parse` do:

- Pad1 (type 0) is the type byte alone.
- Any other type needs its length byte and that many bytes of data.
- PadN (type 1) keeps only its length: its data is not checked to be zero.
- A router alert (type 5) must have two bytes of data, or the option fails
  to parse.
- Every other type is unknown, and keeps its data. smoltcp's RPL option
  (type `0x63`) is unknown too, as it is without `proto-rpl`.

The options are read from a list of bytes, the form the hop-by-hop header's
proofs work over; the interface reads them once a packet carries them.

`emit` writes zeros as PadN's data, as smoltcp does. An unknown option
writes its first `length` bytes of data; smoltcp panics when it has fewer,
and here the rest is zeros.
-/

namespace Smollet.Wire

-- Values of a router alert: smoltcp's `RouterAlert`, kept as the number on
-- the wire.
namespace RouterAlert
def multicastListenerDiscovery : UInt16 := 0
def rsvp : UInt16 := 1
def activeNetworks : UInt16 := 2
end RouterAlert

/-- An option. Mirrors smoltcp's `Ipv6OptionRepr`, without RPL. -/
inductive Ipv6OptionRepr where
  | pad1
  /-- PadN, with its data length. -/
  | padN (length : UInt8)
  | routerAlert (value : UInt16)
  | unknown (type : UInt8) (length : UInt8) (data : ByteArray)
  deriving Inhabited

namespace Ipv6OptionRepr

/-- `ByteArray` has no `DecidableEq`; compare the bytes. -/
instance : BEq Ipv6OptionRepr where
  beq
    | .pad1, .pad1 => true
    | .padN a, .padN b => a == b
    | .routerAlert a, .routerAlert b => a == b
    | .unknown t l d, .unknown t' l' d' => t == t' && l == l' && d.data == d'.data
    | _, _ => false

/-- The option's type byte. -/
def type : Ipv6OptionRepr → UInt8
  | .pad1 => 0
  | .padN _ => 1
  | .routerAlert _ => 5
  | .unknown t _ _ => t

/-- Parse the option at the start of `b`, returning it and the bytes after
it. -/
def parse : List UInt8 → Except ParseError (Ipv6OptionRepr × List UInt8)
  | [] => throw .truncated
  | t :: rest =>
    if t == 0 then pure (.pad1, rest)
    else match rest with
      | [] => throw .truncated
      | len :: rest =>
        if rest.length < len.toNat then throw .truncated
        else
          let data := rest.take len.toNat
          let after := rest.drop len.toNat
          if t == 1 then pure (.padN len, after)
          else if t == 5 then
            match data with
            | [hi, lo] => pure (.routerAlert (be16 hi lo), after)
            | _ => throw .malformed
          else pure (.unknown t len (ofBytes data), after)

/-- The option's length on the wire, smoltcp's `buffer_len`. -/
def bufferLen : Ipv6OptionRepr → Nat
  | .pad1 => 1
  | .padN length => 2 + length.toNat
  | .routerAlert _ => 4
  | .unknown _ length _ => 2 + length.toNat

/-- The option's bytes. -/
def emit : Ipv6OptionRepr → List UInt8
  | .pad1 => [0]
  | .padN length => [1, length] ++ List.replicate length.toNat 0
  | .routerAlert value => [5, 2] ++ u16Bytes value
  | .unknown t length data =>
    [t, length] ++ data.bytes.take length.toNat ++
      List.replicate (length.toNat - data.size) 0

theorem length_emit (o : Ipv6OptionRepr) : o.emit.length = o.bufferLen := by
  cases o <;> simp [emit, bufferLen, u16Bytes] <;> omega

/-- An option that parses back as itself: an unknown option's type is not
one smoltcp knows, and its data is as long as its length says. -/
def WellFormed : Ipv6OptionRepr → Prop
  | .pad1 | .padN _ | .routerAlert _ => True
  | .unknown t length data => t ≠ 0 ∧ t ≠ 1 ∧ t ≠ 5 ∧ data.size = length.toNat

theorem parse_emit (o : Ipv6OptionRepr) (hwf : o.WellFormed) (rest : List UInt8) :
    parse (o.emit ++ rest) = .ok (o, rest) := by
  cases o with
  | pad1 => rfl
  | padN length =>
    simp only [emit, parse, List.cons_append, List.nil_append, List.length_append,
      List.length_replicate]
    simp (config := { decide := true }) only [↓reduceIte, Nat.not_lt.mpr (Nat.le_add_right _ _),
      List.drop_left' (List.length_replicate ..)]
    rfl
  | routerAlert value =>
    have h2 : (2 : UInt8).toNat = 2 := rfl
    simp only [emit, parse, u16Bytes, List.cons_append, List.nil_append, List.length_cons, h2]
    simp (config := { decide := true }) only [↓reduceIte, show ¬ (rest.length + 1 + 1 < 2) by omega,
      List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, be16_hi8_lo8]
    rfl
  | unknown t length data =>
    obtain ⟨h0, h1, h5, hlen⟩ := hwf
    have hb : data.bytes.length = length.toNat := by simp [hlen]
    have he : (unknown t length data).emit = [t, length] ++ data.bytes := by
      simp [emit, List.take_of_length_le (Nat.le_of_eq hb), hlen]
    rw [he]
    have : ofBytes data.bytes = data := ByteArray.eq_of_bytes (by simp)
    simp only [parse, List.cons_append, List.nil_append, beq_iff_eq, h0, h1, h5,
      ↓reduceIte, List.length_append, hb, List.take_left' hb, List.drop_left' hb, this,
      show ¬ (length.toNat + rest.length < length.toNat) by omega]
    rfl

end Ipv6OptionRepr

/-- What to do with an option of a type that is not known, from its type's
two high bits (RFC 8200 §4.2). Mirrors smoltcp's `Ipv6OptionFailureType`. -/
inductive Ipv6OptionFailureType where
  /-- Skip the option and go on. -/
  | skip
  /-- Drop the packet. -/
  | discard
  /-- Drop the packet and send a parameter problem. -/
  | discardSendAll
  /-- Drop the packet, and send a parameter problem unless the packet's
  destination is multicast. -/
  | discardSendUnicast
  deriving DecidableEq, Repr, Inhabited

/-- smoltcp's `From<u8> for FailureType`: the type's two high bits. -/
def Ipv6OptionFailureType.ofType (t : UInt8) : Ipv6OptionFailureType :=
  match t.toNat / 64 with
  | 0 => .skip
  | 1 => .discard
  | 2 => .discardSendAll
  | _ => .discardSendUnicast

end Smollet.Wire
