# ADR 0005: milestones, toolchain, versioning and workflow

## Status

Accepted. ADR 0012 moves IPv6 from "Later" to a milestone between M3 and
M4. "Later" is smolnet's patches in order.

## Decision

**Milestones.**

| Milestone | Contents |
|---|---|
| M0 | Skeleton, CI, ADRs, sequence numbers, IPv4 and TCP wire format, round-trip and checksum proofs |
| M1 | Pure engine passing the upstream test vectors, step invariants checked on every replayed step |
| M2 | Shell, socket API, links and benchmark: the v0.1.0 release |
| M3 | Step invariants proved |
| IPv6 | TCP over IPv6: a family-neutral core, the IPv6 wire format and its proofs, the IPv6 oracle, the interface and the socket API |
| M4 | Refinement against RFC 9293 |
| M5 | End-to-end stream safety |
| Later | smolnet's patches in order |

**Performance.** Correctness and proofs come first, but a throughput
benchmark over the in-memory link pair runs in CI from M2 onwards, reporting
without failing the build. Designs that would rule out hundreds of Mb/s on
loopback are rejected.

**Toolchain.** Pinned to Lean v4.37.1 in `lean-toolchain`. Each upgrade is its
own change and is checked against `Std/Async/TCP.lean` for API drift.

**Versioning.** Semantic versioning, declared in `lakefile.toml`, with
`v`-prefixed git tags (`v0.1.0`) as is usual for Lean packages. Theorem names
are not part of the public API. The package is listed on Reservoir once v0.1
ships.

**Workflow.** GitHub, MIT licence. `main` is protected; changes arrive on
feature branches through pull requests. CI (GitHub Actions with
`leanprover/lean-action`) builds with warnings as errors, runs the tests and
the axioms check, and replays the library through `leanchecker`.
`RELEASE.md` collects notes for the next release; `CHANGELOG.md` holds
released ones.
