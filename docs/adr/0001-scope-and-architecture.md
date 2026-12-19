# ADR 0001: scope and architecture

## Status

Accepted. ADR 0008 supersedes the paragraph on the shell: a task owns
the stack's state, where this ADR put it behind a mutex. ADR 0012
supersedes the line on IPv6: it comes before M4, after a change that
makes the TCP core independent of the address family, which it is not
yet.

## Context

smollet is a user-mode TCP/IP stack in Lean 4, ported from the smoltcp 0.14.0
copy vendored in [smolnet](https://github.com/ausimian/smolnet), with
machine-checked proofs about its TCP behaviour. A complete smoltcp equivalent
(Ethernet, ARP, IPv6/NDP, UDP, DHCP) would bury the proof work under plumbing,
and smolnet itself only uses smoltcp's IP medium: the application supplies a
link that carries raw IP packets.

## Decision

**Scope of v0.1:** TCP over IPv4, with the minimum IP layer around it.

- The stack has one or more local IPv4 addresses and no routing table: the
  link is point to point.
- Inbound fragments are dropped and outbound packets set Don't Fragment,
  matching smolnet's smoltcp feature set (no `proto-ipv4-fragmentation`).
- ICMP: echo requests are answered. Other inbound ICMP is ignored until the
  path-MTU milestone, as upstream smoltcp does. A segment for a closed port
  gets a TCP RST, not an ICMP port-unreachable.
- Checksums are always verified on ingress and generated on egress.
- IPv6 is the milestone after the patch series. The TCP core is kept
  independent of the address family so adding it is additive.

**Pure core, effectful shell.** The TCP engine is a pure function from a state
and one input (an arriving segment, a user call, or a time advance) to a new
state plus outputs (segments to send, events to report). Everything
nondeterministic is an input: the current time (`UInt64` microseconds, as
smoltcp's `Instant`), initial sequence numbers (an RFC 6528 generator with a
random secret by default, seeded in tests), ephemeral ports and timestamp
values. The engine is therefore deterministic and replays are exact.

**Shell.** A `Stack` holds its state behind a `Std.Mutex`. User calls and
inbound packets take the lock, run the pure step and send the resulting
packets. Blocked calls wait on `IO.Promise`s resolved by the step's events.
One background task sleeps until the next timer deadline. An actor with a
mailbox was rejected: it adds a hop to every call for no benefit in Lean.

**Link.** The application supplies the link: `Stack.ingress` takes inbound
packets, and the stack is created with a link value carrying `send` and
`mtu`. The library ships a loopback link and an in-memory link pair with
configurable loss, reordering and duplication. The pair is also the
executable form of the channel model used by the end-to-end proof.

**Data.** Stream buffers and the out-of-order assembler are backed by
`ByteArray`. Specifications are stated over an abstract view (`List UInt8`
for the byte stream, a set of intervals for out-of-order data), connected to
the concrete structures by proven abstraction functions. The implementation
never builds per-byte lists for stream data.

**Real kernels.** An `examples/` program will drive smollet over a macOS utun
or Linux TUN device through a small C shim, so smollet can be tested against
a real kernel TCP. It lives outside the library, which stays free of FFI.

## Consequences

- The engine can be tested by replaying recorded inputs and comparing
  outputs exactly (ADR 0002) and reasoned about without modelling I/O
  (ADR 0003).
- The shell's concurrency, the link implementations and the C shim are
  trusted, not proven.
