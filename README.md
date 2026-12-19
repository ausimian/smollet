# smollet

A user-mode TCP/IP stack for Lean 4, with machine-checked proofs about its
TCP implementation.

smollet ports the TCP state machine of [smoltcp](https://github.com/smoltcp-rs/smoltcp)
0.14.0, as vendored in [smolnet](https://github.com/ausimian/smolnet), to
Lean. Its socket API mirrors Lean's own `Std.Async.TCP`, so code written
for OS sockets can run over a smollet stack. The application supplies the
link, which carries raw IP packets: a TUN device, a tunnel, or an in-memory
pair for tests and simulations.

**Status: early (milestone M2).** The IPv4 and TCP wire formats, the Internet
checksum and TCP sequence-number arithmetic are implemented and proved. The
pure TCP engine, ported from smoltcp 0.14.0, replays the 191 of smoltcp's
195 socket tests that are recorded as vectors, and its step invariants are
checked around every replayed step (proofs are milestone 3). Milestone M2
is under way: the interface, the stack, the socket API and the throughput
benchmark are written.

## What is proved so far

| Theorem | Statement |
|---|---|
| `Smollet.Wire.TcpRepr.parse_emit` | Parsing an emitted TCP segment (checksum verified) recovers it, for any well-formed segment |
| `Smollet.Wire.Ipv4Repr.parse_emit` | Parsing an emitted IPv4 packet recovers its header and payload |
| `Smollet.Wire.Icmpv4Repr.parse_emit` | Parsing an emitted ICMPv4 message recovers it: any echo, and any error message quoting a complete packet |
| `Smollet.Checksum.verify_fill`, `verify_fill_pseudo` | Filling a zeroed checksum field makes verification pass, with or without a pseudo-header |
| `Smollet.Checksum.sumFrom_eq` | The executable checksum loop computes the specified sum |
| `Smollet.SeqNum.slt_iff_dist`, `slt_trans`, `sle_trans` | Wrapping sequence-number comparison, characterised by forward distance, and transitivity within 2³¹ |

Every declaration depends only on Lean's standard axioms (`propext`,
`Quot.sound`, `Classical.choice`): no `sorry`, `native_decide` or
`bv_decide`. The `Checks` library enforces this on every build.

## Building

```sh
lake build            # the library
lake test             # smoltcp's wire fixtures and unit tests, and its TCP tests replayed against the engine
lake build Checks     # the axioms check
lake exe bench        # the throughput benchmark
```

The benchmark moves 16 MB over the in-memory link pair at an MTU of 1500,
through the socket API, with buffers from 64 KiB to 4 MiB; CI reports its
table in the job summary without failing the build. Throughput should not
fall as the buffers grow: if it does, a step is copying them (ADR 0008).
`lake exe bench --bytes N --runs N` sets the transfer size and the number
of transfers per buffer size.

The toolchain is pinned in `lean-toolchain` (Lean v4.37.1).

## Design

The design decisions are recorded in [`docs/adr`](docs/adr):

1. [Scope and architecture](docs/adr/0001-scope-and-architecture.md)
2. [smoltcp as behavioural reference and test oracle](docs/adr/0002-smoltcp-reference-and-oracle.md)
3. [What is proved, and proof hygiene](docs/adr/0003-proofs.md)
4. [Socket API compatible with Std.Async.TCP](docs/adr/0004-socket-api.md)
5. [Milestones, toolchain, versioning and workflow](docs/adr/0005-project-conventions.md)
6. [Recording the oracle inside smoltcp](docs/adr/0006-recording-the-oracle.md)
7. [The IO.Error each socket failure raises](docs/adr/0007-socket-errors.md)
8. [The shell is a task that owns the interface](docs/adr/0008-the-shell.md)
9. [What the socket API does where ADR 0004 and ADR 0007 are silent](docs/adr/0009-socket-api-details.md)

## Licence

MIT; see [LICENSE](LICENSE). smollet is derived from smoltcp, which is
licensed under 0BSD, and from smolnet's patches to it, which are MIT.
