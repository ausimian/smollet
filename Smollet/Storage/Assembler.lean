/-!
# Assembler

smoltcp 0.14.0's `storage::Assembler`: which byte ranges past a point have
arrived out of order, in at most `capacity` contiguous runs.

smoltcp keeps an array of `ASSEMBLER_MAX_SEGMENT_COUNT` contigs, each a hole
followed by data, with empty contigs at the end. This keeps a list of the
non-empty ones instead, and the capacity alongside: the same contigs, so
every operation, including when `add` refuses with too many holes, behaves
as smoltcp's does. smoltcp's `add` is a loop over array indices; here it is
structural recursion over the list.
-/

namespace Smollet.Storage

/-- A run of absent bytes followed by a run of present ones. -/
structure Contig where
  hole : Nat
  data : Nat
  deriving DecidableEq, Repr, Inhabited

def Contig.total (c : Contig) : Nat := c.hole + c.data

/-- The out-of-order data held, as contigs whose `data` is never zero. -/
structure Assembler where
  /-- The most contigs held. smoltcp's default build has 4. -/
  capacity : Nat
  contigs : List Contig
  deriving DecidableEq, Repr, Inhabited

/-- smoltcp's `TooManyHolesError`. -/
structure TooManyHoles where
  deriving DecidableEq, Repr

namespace Assembler

def new (capacity : Nat) : Assembler := { capacity, contigs := [] }

def clear (a : Assembler) : Assembler := { a with contigs := [] }

/-- Whether no data is held. -/
def isEmpty (a : Assembler) : Bool := a.contigs.isEmpty

/-- How many bytes are present from offset 0 on. smoltcp's `peek_front`. -/
def peekFront (a : Assembler) : Nat :=
  match a.contigs with
  | c :: _ => if c.hole = 0 then c.data else 0
  | [] => 0

/-- Fold into `c` every following contig that `[offset, offset + size)`
reaches, as the second loop of smoltcp's `add` does. -/
def absorb (offset size : Nat) (c : Contig) : List Contig → Contig × List Contig
  | d :: rest =>
    if offset + size ≥ c.total + d.hole then
      absorb offset size { c with data := c.data + d.total } rest
    else (c, d :: rest)
  | [] => (c, [])

/-- Grow `c` to cover `[offset, offset + size)`, taking the extra bytes out of
the next contig's hole. -/
def extend (offset size : Nat) : Contig × List Contig → List Contig
  | (c, rest) =>
    if offset + size > c.total then
      let left := offset + size - c.total
      let c := { c with data := c.data + left }
      match rest with
      | d :: rest => c :: { d with hole := d.hole - left } :: rest
      | [] => [c]
    else c :: rest

/-- Add `[offset, offset + size)` (`size > 0`) to `contigs`, the contigs
after the first `seen` of a full list of `capacity`. -/
def addTo (capacity offset size seen : Nat) :
    List Contig → Except TooManyHoles (List Contig)
  | [] => if seen ≥ capacity then throw {} else pure [⟨offset, size⟩]
  | c :: rest =>
    if offset ≤ c.total then
      if offset < c.hole then
        if offset + size < c.hole then
          -- A new contig before `c`, if there is room for one.
          if seen + 1 + rest.length ≥ capacity then throw {}
          else pure (⟨offset, size⟩ :: { c with hole := c.hole - (offset + size) } :: rest)
        else pure (extend offset size (absorb offset size ⟨offset, c.total - offset⟩ rest))
      else pure (extend offset size (absorb offset size c rest))
    else (c :: ·) <$> addTo capacity (offset - c.total) size (seen + 1) rest

/-- Record that `[offset, offset + size)` has arrived. Fails, changing
nothing, if that needs more than `capacity` contigs. smoltcp's `add`. -/
def add (a : Assembler) (offset size : Nat) : Except TooManyHoles Assembler :=
  if size = 0 then pure a
  else (fun contigs => { a with contigs }) <$> addTo a.capacity offset size 0 a.contigs

/-- Remove the data present from offset 0 on, returning how much there was.
smoltcp's `remove_front`. -/
def removeFront (a : Assembler) : Assembler × Nat :=
  match a.contigs with
  | c :: rest => if c.hole = 0 then ({ a with contigs := rest }, c.data) else (a, 0)
  | [] => (a, 0)

/-- `add`, then `removeFront`, except that adding at offset 0 within the first
hole never fails: TCP must never drop the next expected segment.
smoltcp's `add_then_remove_front`. -/
def addThenRemoveFront (a : Assembler) (offset size : Nat) :
    Except TooManyHoles (Assembler × Nat) :=
  match a.contigs with
  | c :: rest =>
    if offset = 0 ∧ size < c.hole then
      pure ({ a with contigs := { c with hole := c.hole - size } :: rest }, size)
    else removeFront <$> a.add offset size
  | [] => removeFront <$> a.add offset size

/-- The data ranges held, as `[start, end)` offsets. smoltcp's `iter_data`. -/
def ranges (a : Assembler) : List (Nat × Nat) :=
  let rec go (pos : Nat) : List Contig → List (Nat × Nat)
    | [] => []
    | c :: rest => (pos + c.hole, pos + c.total) :: go (pos + c.total) rest
  go 0 a.contigs

/-- The assembler holding `ranges`, given as `iter_data` lists them:
increasing, disjoint and non-adjacent. The inverse of `ranges`. -/
def ofRanges (capacity : Nat) (ranges : List (Nat × Nat)) : Assembler :=
  let rec go (pos : Nat) : List (Nat × Nat) → List Contig
    | [] => []
    | (s, e) :: rest => ⟨s - pos, e - s⟩ :: go e rest
  { capacity, contigs := go 0 ranges }

/-- The contigs are as `addThenRemoveFront` leaves them: no more than the
capacity, none empty, and each after a hole, the first included, since data
at the front is removed at once. `add` alone may leave data at the front.
`clear` and `addThenRemoveFront` keep it
(`Smollet.Storage.Assembler.wellFormed_addThenRemoveFront`). -/
def wellFormed (a : Assembler) : Bool :=
  a.contigs.length ≤ a.capacity && a.contigs.all fun c => c.data > 0 && c.hole > 0

end Assembler

end Smollet.Storage
