import Smollet.Wire.IPv6Option

/-!
# The IPv6 hop-by-hop header

Mirrors smoltcp 0.14.0's `wire::ipv6hbh`: the options of a hop-by-hop
header, which is the data of an extension header
(`Smollet.Wire.Ipv6ExtHeaderRepr`). Parsing, as `Header::check_len` and
`Repr::parse` do:

- needs at least one byte;
- reads options in turn, failing if one fails to parse;
- keeps at most `maxOptions` options, smoltcp's `IPV6_HBH_MAX_OPTIONS`,
  which is 4 unless a feature raises it, and smolnet raises none. The
  option after the fourth is still parsed, so the header fails if it is
  malformed; then parsing stops, as smoltcp's loop breaks when its vector
  is full. That option and any after it are not kept, so the interface
  never acts on them.

`parse_emit` proves that parsing emitted options recovers them: at least
one and at most `maxOptions`, each parsing back as itself.
-/

namespace Smollet.Wire

/-- The most options kept: smoltcp's `IPV6_HBH_MAX_OPTIONS`. -/
def Ipv6HopByHopRepr.maxOptions : Nat := 4

/-- A hop-by-hop header's options. Mirrors smoltcp's `Ipv6HopByHopRepr`,
with a list where smoltcp has a vector of at most `maxOptions`. -/
structure Ipv6HopByHopRepr where
  options : List Ipv6OptionRepr
  deriving Inhabited

namespace Ipv6HopByHopRepr

instance : BEq Ipv6HopByHopRepr where
  beq a b := a.options == b.options

/-- Read options until the bytes run out, keeping at most `n` more. Once
`n` are kept, one more is parsed, and then parsing stops. -/
def parseOptions : Nat → List UInt8 → Except ParseError (List Ipv6OptionRepr)
  | _, [] => pure []
  | n, b@(_ :: _) => do
    let (o, rest) ← Ipv6OptionRepr.parse b
    match n with
    | 0 => pure []
    | n + 1 => return o :: (← parseOptions n rest)

/-- Parse a hop-by-hop header's options from its bytes. -/
def parse (b : List UInt8) : Except ParseError Ipv6HopByHopRepr := do
  if b.isEmpty then throw .truncated
  return { options := ← parseOptions maxOptions b }

/-- The options' length on the wire, smoltcp's `buffer_len`. -/
def bufferLen (r : Ipv6HopByHopRepr) : Nat := (r.options.map Ipv6OptionRepr.bufferLen).sum

/-- The options' bytes. -/
def emit (r : Ipv6HopByHopRepr) : List UInt8 := r.options.flatMap Ipv6OptionRepr.emit

/-! ## Round trip -/

/-- Options that parse back as themselves: at least one, so that there is
a byte to parse, at most `maxOptions`, and each well formed. -/
def WellFormed (r : Ipv6HopByHopRepr) : Prop :=
  r.options ≠ [] ∧ r.options.length ≤ maxOptions ∧ ∀ o ∈ r.options, o.WellFormed

theorem length_emit (r : Ipv6HopByHopRepr) : r.emit.length = r.bufferLen := by
  rcases r with ⟨os⟩
  induction os with
  | nil => rfl
  | cons o os ih =>
    simp only [emit, bufferLen, List.flatMap_cons, List.length_append, List.map_cons,
      List.sum_cons, Ipv6OptionRepr.length_emit] at ih ⊢
    rw [ih]

theorem parseOptions_emit (os : List Ipv6OptionRepr) (n : Nat) (hn : os.length ≤ n)
    (hwf : ∀ o ∈ os, o.WellFormed) :
    parseOptions n (os.flatMap Ipv6OptionRepr.emit) = .ok os := by
  induction os generalizing n with
  | nil => cases n <;> rfl
  | cons o os ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    have hne : o.emit ≠ [] := by cases o <;> simp [Ipv6OptionRepr.emit]
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
    have hp := Ipv6OptionRepr.parse_emit o (hwf o (by simp)) (os.flatMap Ipv6OptionRepr.emit)
    rw [List.flatMap_cons, hx, List.cons_append, parseOptions]
    rw [hx, List.cons_append] at hp
    have ih' := ih n (by simp at hn; omega) (fun o h => hwf o (by simp [h]))
    simp only [hp, bind, Except.bind, ih', pure, Except.pure]

theorem parse_emit (r : Ipv6HopByHopRepr) (hwf : r.WellFormed) : parse r.emit = .ok r := by
  obtain ⟨hne, hlen, hos⟩ := hwf
  rcases r with ⟨os⟩
  obtain ⟨o, os', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hne' : o.emit ≠ [] := by cases o <;> simp [Ipv6OptionRepr.emit]
  have hempty : (List.flatMap Ipv6OptionRepr.emit (o :: os')).isEmpty = false := by
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne'
    simp [hx]
  simp only [parse, emit, hempty, Bool.false_eq_true, ↓reduceIte,
    parseOptions_emit (o :: os') maxOptions hlen hos]
  rfl

end Ipv6HopByHopRepr

end Smollet.Wire
