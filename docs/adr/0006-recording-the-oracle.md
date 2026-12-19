# ADR 0006: recording the oracle inside smoltcp

## Status

Accepted. Supersedes the **Test vectors** decision of ADR 0002, and corrects
its test count.

## Context

ADR 0002 planned an `oracle/` Rust crate that depends on smoltcp 0.14.0 from
crates.io and holds a copy of the `tcp.rs` test module. That cannot compile.
The test module lives inside smoltcp and relies on it:

- it builds sockets through the crate-private `crate::tests::setup`;
- it calls the crate-private `Socket::process`, `dispatch`, `accepts` and
  `poll_at`;
- its fixtures write the socket's private fields directly
  (`s.state = State::SynReceived`).

ADR 0002 also gave the number of tests as 238. That is the count in SmolNet's
patched copy. Pristine smoltcp 0.14.0 has 195 `#[test]` functions in
`src/socket/tcp.rs`.

## Decision

- **The recorder runs inside the crates.io crate.** `oracle/generate.py`
  downloads smoltcp 0.14.0 from crates.io and checks it against a pinned
  SHA-256. It unpacks the crate, overlays the recorder and runs the crate's
  own socket tests. The recorder is a module (`oracle/recorder/vectors.rs`)
  and a patch (`oracle/recorder/smoltcp.patch`) that touches only
  `#[cfg(test)]` code. No smoltcp source file is committed (the patch
  carries only its hunks' context), so the tests recorded are verifiably
  upstream's.
- **Feature set.** `std`, `medium-ip`, `proto-ipv4`, `socket-tcp` and
  `socket-tcp-reno`. With Reno enabled and CUBIC not, every socket starts
  with Reno, the baseline ADR 0002 sets. 193 of the 195 tests compile. Two
  need features outside smollet's scope (`socket-tcp-pause-synack` and
  `segmentation-offload`).
- **Format.** SmolNet's vector format, trimmed to pristine smoltcp's fields,
  with three changes. Times are microseconds, matching smoltcp's `Instant`
  and ADR 0001's clock. Ring buffers record their read position, because
  smoltcp sends contiguous slices of its rings, so where a ring wraps decides
  segment sizes. And steps cannot record a refused segment, which no
  upstream test needs. `oracle/README.md` documents the format.
- **Index.** `Tests/vectors/tcp/index.json` lists all 195 tests, says which
  have vectors (191), and explains each exception.
- The vectors are committed, as ADR 0002 decided. `lake test` replays them;
  CI does not run Rust.

## Consequences

- Regenerating needs Python, Cargo and network access to crates.io, on a
  maintainer's machine only.
- The recorder depends on smoltcp's private test scaffolding, so each later
  milestone that moves the oracle to a patched build must port the patch.
- Milestone 1 is measured against 191 vectors, not 238.
