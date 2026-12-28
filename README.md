# smollet

A user-mode TCP/IP stack for Lean 4, with machine-checked proofs about its
TCP implementation.

smollet ports the TCP state machine of [smoltcp](https://github.com/smoltcp-rs/smoltcp)
0.14.0, as vendored in [smolnet](https://github.com/ausimian/smolnet), to
Lean. Its socket API mirrors Lean's own `Std.Async.TCP`, so code written
for OS sockets can run over a smollet stack. The application supplies the
link, which carries raw IP packets: a TUN device, a tunnel, or an in-memory
pair for tests and simulations.

**Status: early (milestone M3 and IPv6 merged).** The IPv4, IPv6 and TCP wire
formats, the Internet checksum and TCP sequence-number arithmetic are
implemented and proved. The pure TCP engine, ported from smoltcp 0.14.0,
replays the 191 of smoltcp's 195 socket tests that are recorded as vectors,
over IPv4 and again over IPv6, and its step invariants are checked around
every replayed step. The interface, the stack, the socket API and the
throughput benchmark are written (milestone M2). Every step invariant is
proved for every engine step (milestone M3). TCP runs over IPv6 as well as
IPv4 (ADR 0012): the TCP core takes addresses of either family and matches
smoltcp over IPv6, the interface carries IPv6 with ICMPv6 and hop-by-hop
headers, and the stack and the socket API take both families, dual-stack
as Lean's own sockets are. Where smoltcp departs from the RFCs, smollet
now follows the RFCs (ADR 0013). Refinement against RFC 9293 (milestone
M4, ADR 0017) is proved: RFC 9293's event processing is written as an
executable relation (`Smollet.Spec`), with each departure smollet keeps a
named relaxation, and every engine step refines it. The vector steps are
checked against it too, but for those from sockets a test wrote to break an
invariant.

## What is proved so far

| Theorem | Statement |
|---|---|
| `Smollet.Wire.TcpRepr.parse_emit` | Parsing an emitted TCP segment (checksum verified) recovers it, for any well-formed segment between IPv4 or IPv6 addresses |
| `Smollet.Wire.Ipv4Repr.parse_emit` | Parsing an emitted IPv4 packet recovers its header and payload |
| `Smollet.Wire.Ipv6Repr.parse_emit` | Parsing an emitted IPv6 packet recovers its header and payload |
| `Smollet.Wire.Icmpv4Repr.parse_emit` | Parsing an emitted ICMPv4 message recovers it: any echo, and any error message quoting a complete packet |
| `Smollet.Wire.Icmpv6Repr.parse_emit` | Parsing an emitted ICMPv6 message (checksum verified) recovers it: any echo, and any error message whose quote fits IPv6's minimum MTU |
| `Smollet.Wire.Ipv6HopByHopRepr.parse_emit` | Parsing an emitted hop-by-hop header's options recovers them, for one to four options of which none is an unknown option with a known type |
| `Smollet.Checksum.verify_fill`, `verify_fill_pseudo` | Filling a zeroed checksum field makes verification pass, with or without a pseudo-header |
| `Smollet.Checksum.sumFrom_eq` | The executable checksum loop computes the specified sum |
| `Smollet.SeqNum.slt_iff_dist`, `slt_trans`, `sle_trans` | Wrapping sequence-number comparison, characterised by forward distance, and transitivity within 2³¹ |
| `Smollet.TCP.Socket.Step.buffersWellFormed` | Every engine step keeps both ring buffers well formed: what is queued fits the storage, and the read position is in it |
| `Smollet.TCP.Socket.Step.assemblerWellFormed` | Every engine step keeps the out-of-order assembler within its capacity, with no empty run of data and a hole before each |
| `Smollet.TCP.Socket.Step.rxBuffer_capacity`, `txBuffer_capacity` | No engine step changes either buffer's capacity |
| `Smollet.TCP.Socket.Step.windowScalesInRange` | Every engine step keeps both window scales within RFC 7323's 14 |
| `Smollet.TCP.Socket.Step.remoteMssInRange` | Every engine step keeps the peer's MSS at least 48 |
| `Smollet.TCP.Socket.Step.tupleMatchesState` | Every engine step keeps a listening socket with an endpoint and no peer, and a connection with a peer |
| `Smollet.TCP.Socket.Step.finMatchesState` | Every engine step keeps the peer's FIN received in exactly the states after it, CLOSED aside |
| `Smollet.TCP.Socket.Step.receiveSequence` | Every engine step keeps RCV.NXT between the last ACK sent and the furthest right edge of the window advertised, but for the peer's FIN, while the window scales are within 14 and the peer's FIN matches the state |
| `Smollet.TCP.Socket.Step.sendSequence` | Every engine step keeps SND.NXT at or after SND.UNA, with no more in flight than the queued data and the SYN and FIN the state allows, for a transmit buffer of at most 2³⁰ bytes while both buffers are well formed |
| `Smollet.TCP.Socket.Step.advertisedFitsBuffer` | Every engine step keeps the window advertised, up to its furthest edge, and in SYN-SENT the window our SYN carried, within the receive buffer's free space, while the window scales are within 14, the peer's FIN matches the state, and RCV.NXT lies between the last ACK sent and the edge |
| `Smollet.TCP.Socket.Step.assemblerFitsWindow` | Every engine step keeps the out-of-order data the assembler holds within the receive buffer's free space, under the same conditions and while the window advertised fits it too |
| `Smollet.TCP.Socket.Step.sentFitsQueue`, `Step.queuesMatchState` | Every engine step keeps everything sent within the queued data and the SYN and FIN the state allows, nothing queued to send in the states that can have no data, and nothing held out of order before ESTABLISHED, for a transmit buffer of at most 2³⁰ bytes while both buffers are well formed and SND.NXT is as `sendSequence` says |
| `Smollet.TCP.Socket.Step.maxSndWndInRange` | Every engine step keeps the largest window taken from the peer to one a segment can carry, while the window scales are within 14 |
| `Smollet.TCP.Socket.Step.windowFitsScale`, `Step.heldBeforeEdge` | Every engine step keeps what is left of the window advertised within what one ACK can offer, and the data held out of order before the window's right edge until the peer's FIN, while the receive side's other invariants hold |
| `Smollet.TCP.Socket.Step.passiveOpenAcked` | Every engine step keeps a passive open from sending an ACK before its SYN, and owing one after it, until the SYN is acknowledged, while what was sent fits the queue |
| `Smollet.TCP.Socket.Step.closeTimerMatchesState`, `Step.probeTimerMatchesWindow` | Every engine step runs the close timer only in TIME-WAIT and CLOSED, and the zero-window probe timer only while the peer's window is zero |
| `Smollet.TCP.Socket.Step.assembler_capacity` | No engine step changes how many ranges of out-of-order data the assembler can hold |
| `Smollet.TCP.Socket.refines` | Every engine step refines RFC 9293's event processing (§3.10) with the departures smollet keeps: from a socket related to a TCB, the spec allows what the step shows, and reaches a TCB related to the next socket. For a transmit buffer of at most 2³⁰ bytes and an assembler with room for a range |
| `Smollet.TCP.Socket.refines_new` | A new socket is related to the spec's initial TCB |
| `Smollet.TCP.Socket.prepare_sendsQueuedData` | Every data segment `prepare` builds is the queued bytes at its sequence number, inside the peer's window but for a zero-window probe and what a fast retransmission sends again, for a transmit buffer of at most 2³⁰ bytes while both buffers are well formed |
| `Smollet.TCP.Socket.prepare_idle` | A socket `prepare` builds no segment from builds none when asked again at the same instant, and is left as it was |
| `Smollet.TCP.Socket.prepare_before_pollAt` | Before the instant `pollAt` gives, `prepare` builds no segment and leaves the socket as it was, while its local address is still the interface's |
| `Smollet.Interface.prepare_of_wake_after` | Before the wake the interface records for a slot, its socket's `prepare` builds no segment and changes nothing, so egress asks only the slots that are due |
| `Smollet.Wire.Ipv4Repr.parse_payload_size` | The payload of every IPv4 packet `parse` returns is at most 65,535 bytes |
| `Smollet.Wire.Ipv6Repr.parse_payload_size` | The payload of every IPv6 packet `parse` returns is at most 65,535 bytes |
| `Smollet.Wire.TcpRepr.received_of_parse` | Every segment `parse` returns from an IPv4 or IPv6 packet has a window scale within 14 and at most 65,535 bytes of payload |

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
through the socket API, with buffers from 64 KiB to 4 MiB, over IPv4 and
over IPv6; CI reports its tables in the job summary without failing the
build. Throughput should not
fall as the buffers grow: if it does, a step is copying them (ADR 0008).
`lake exe bench --bytes N --runs N` sets the transfer size and the number
of transfers per buffer size.

[`examples/tun`](examples/tun) runs a stack on a macOS utun or Linux TUN
device, so it talks TCP with the kernel's own stack, over IPv4 and IPv6.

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
10. [The receive window's right edge is recorded, not worked out](docs/adr/0010-the-receive-window-edge.md)
11. [Text after the peer's FIN is ignored](docs/adr/0011-text-after-the-peers-fin.md)
12. [TCP over IPv6, before refinement](docs/adr/0012-tcp-over-ipv6.md)
13. [The RFCs before smoltcp](docs/adr/0013-the-rfcs-before-smoltcp.md)
14. [A close in SYN-RECEIVED waits for our SYN's ACK](docs/adr/0014-close-in-syn-received.md)
15. [The interface knows its link is a loopback link](docs/adr/0015-the-loopback-link.md)
16. [A client bound to `[::1]` reaches only its own stack](docs/adr/0016-a-client-bound-to-loopback.md)
17. [Refinement against RFC 9293's event processing](docs/adr/0017-refinement-against-rfc-9293.md)
18. [Urgent data is delivered in line, without the signal](docs/adr/0018-no-urgent-data.md)
19. [SYN-RECEIVED checks the ACK before the sequence number](docs/adr/0019-syn-received-checks-the-ack-first.md)
20. [Text on a SYN,ACK is dropped](docs/adr/0020-text-on-a-syn-ack-is-dropped.md)
21. [The peer's MSS has a floor](docs/adr/0021-the-peers-mss-has-a-floor.md)
22. [Unread octets outlast the connection](docs/adr/0022-unread-octets-outlast-the-connection.md)
23. [Abandoning a connection sends an RST](docs/adr/0023-abandoning-a-connection-sends-an-rst.md)
24. [An active OPEN in LISTEN is refused](docs/adr/0024-an-active-open-in-listen-is-refused.md)
25. [SEND and RECEIVE are refused before ESTABLISHED](docs/adr/0025-send-and-receive-refused-before-established.md)

## Licence

MIT; see [LICENSE](LICENSE). smollet is derived from smoltcp, which is
licensed under 0BSD, and from smolnet's patches to it, which are MIT.
