# ADR 0003: what is proved, and proof hygiene

## Status

Accepted. ADR 0013 amends the refinement: its relaxations are the
departures from RFC 9293 that smollet keeps, not all of smoltcp's.
ADR 0017 (proposed) designs it, and proves the list of relaxations
sufficient and tests it for necessity.

## Context

The proofs are smollet's reason to exist alongside smoltcp. They need a scope
that grows with the implementation and a trust base that is easy to state.

## Decision

**What is proved**, from cheapest to most expensive:

1. *Wire format*, with each wire feature: parsing an emitted packet recovers
   it, under an explicit well-formedness hypothesis
   (`parse (emit r) = ok r`). The converse is false (padding, unknown
   options, reserved bits) and is not attempted. The Internet checksum is
   proved correct: filling a zeroed checksum field makes verification pass.
2. *Step invariants*: properties every engine step preserves. Examples are
   `SND.UNA ≤ SND.NXT ≤ SND.UNA + SND.WND` in wrapping sequence space, buffer
   occupancy within capacity, the assembler neither overlapping nor losing
   bytes, and no segment emitted outside the peer's advertised window.
   These are first written as executable predicates and checked after every
   replayed test-vector step (milestone 1), then proved (milestone 3).
3. *Refinement* (the showcase, milestone 4): the engine refines an abstract
   RFC 9293 state machine. smoltcp's deviations (for example `CLOSE_DELAY` of
   10 s instead of 2MSL) are encoded as named, documented relaxations, so the
   deviation list is machine-checked to be complete.
4. *End-to-end stream safety* (the stretch goal, milestone 5): two engines
   over a channel that loses, duplicates and reorders segments deliver
   exactly the bytes sent, in order. Safety only; liveness is out of scope.

**Dependencies.** Lean core and Std only; no Mathlib.

**Axioms.** `main` contains no `sorry`. Every declaration in the `Smollet`
library may depend only on `propext`, `Quot.sound` and `Classical.choice`.
The `Checks` library enforces this on every build: it collects the axioms of
every declaration from a `Smollet.*` module and fails on anything else. This
excludes `sorry`, `native_decide`, `bv_decide` (whose proofs add an axiom
trusting the compiled certificate checker) and `implemented_by` in proofs.
Bit-level lemmas are proved through `toNat` with `omega`, `simp` and
`decide`. CI also replays the library through `leanchecker`.

Unfinished proofs live on branches; the axioms check makes `main` reject any
`sorry`, with no exceptions. `PROOF_DEBT.md` lists what is claimed but not
yet proved: properties checked only at runtime (such as the step invariants
before milestone 3) and proofs in progress on branches, each with its issue.

**Placement.** Proofs live in the `Smollet` library beside the code. They can
move to a separate library later if proof-checking time burdens dependents.

**Sequence numbers.** `SeqNum` has no `LT`, `LE` or `Ord` instance: smoltcp's
comparison (the sign of a wrapping difference) is not transitive, and two
numbers exactly 2³¹ apart are each less than the other. Comparisons are the
named functions `slt`/`sle`, characterised through the forward distance
`dist`, and transitivity lemmas carry an explicit "within 2³¹" hypothesis.

## Consequences

- "Proved" means checked by Lean's kernel, and re-checkable by independent
  checkers, with only the three standard axioms assumed.
- Some bit-level lemmas take more steps than `bv_decide` would.
