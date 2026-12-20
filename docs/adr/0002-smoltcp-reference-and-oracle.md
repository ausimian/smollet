# ADR 0002: smoltcp as behavioural reference and test oracle

## Status

Accepted. ADR 0006 supersedes the **Test vectors** decision and corrects
the test count: pristine smoltcp 0.14.0 has 195 socket tests, not 238.
ADR 0013 puts the RFCs before smoltcp: it supersedes the behavioural
reference where an RFC speaks, and the consequence that fidelity to
smoltcp is a goal in its own right. The oracle, the staged baseline and
pristine sources stand.

## Context

smoltcp's `socket/tcp.rs` is about 3,750 lines of implementation and 238 unit
tests, each feeding segments in and checking segments out. smolnet's copy
carries about 4,200 lines of patches on top of 0.14.0: RFC 6582 partial ACKs,
SACK and D-SACK recovery, RACK-TLP, CUBIC with a 10-segment initial window,
Minshall's Nagle, path MTU discovery, user timeout and Linux-style
keep-alive. smolnet's pure-Elixir rewrite (its ADRs 0016 and 0017) showed that
exporting the 238 tests as replayable vectors makes a strong conformance
suite: that engine matched the NIF byte for byte on 230 of them.

## Decision

- smoltcp is the **behavioural reference**: smollet keeps its states, timers,
  options and the RFC corners it cuts, so smoltcp can serve as an oracle. The
  Lean code is designed idiomatically, not translated line by line, so that it
  can be reasoned about.
- **Staged baseline.** Milestone 1 ports upstream smoltcp 0.14.0 with Reno.
  smolnet's patches follow one milestone at a time, in the order smolnet
  applied them, and the oracle moves to the patched build as each lands.
- **Pristine sources.** Ports are taken from the unmodified crate (smolnet
  commit `db218b3`), not from smolnet's patched working tree.
- **Test vectors.** An `oracle/` Rust crate in this repository depends on
  smoltcp 0.14.0 from crates.io and holds a copy of the `tcp.rs` test module
  whose `send!`/`recv!` macros also record each step. It writes one JSON file
  per test: the socket configuration, then steps (segment in, user call or
  time advance), each with the segments expected out and the resulting state.
  The vectors are committed; a Lean runner replays them, so CI and
  contributors never need Cargo. Rust is needed only to regenerate them.
- Live differential fuzzing against smoltcp comes after milestone 1.
- Where the Lean representation differs from smoltcp's but describes the
  same wire bytes, the difference is documented at the definition. The first
  such case is `TcpRepr.sackRanges`, a list of at most three blocks where
  smoltcp uses `[Option<(u32, u32)>; 3]`.

## Consequences

- Wire-format code is checked against smoltcp's own wire fixtures from M0.
- Fidelity to smoltcp, including its deviations from RFC 9293, is a goal in
  its own right. The refinement proof (ADR 0003) records each deviation.
