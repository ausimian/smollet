# Proof debt

Properties smollet claims but has not yet proved. `main` never contains a
`sorry` (the `Checks` library rejects one, see ADR 0003), so everything here is
either checked only at runtime or being proved on a branch. Each entry links
its issue.

## Step invariants (milestone 3)

`Smollet.TCP.Socket.invariants` (`Smollet/TCP/Invariants.lean`) lists
properties every engine step should preserve. `lake test` checks them around
every engine step of every replayed test vector (`Tests/Invariants.lean`):
997 steps, and every one of the 268 segments sent against `sendsQueuedData`.
851 steps start from a state satisfying all of them, and must end in one.
The other 146 start from a state a test wrote directly that breaks one (a
peer MSS below 48, CLOSE-WAIT without the peer's FIN), and must keep the
rest. Each invariant also flags a socket built to break it.

Three are proved, for every step `Smollet.TCP.Socket.Step` lists, and are no
longer debt: `buffersWellFormed` (`Step.buffersWellFormed`, closing #7),
`windowScalesInRange` (`Step.windowScalesInRange`, #12, for a receive buffer
under 2³⁰ bytes: see below) and `remoteMssInRange`
(`Step.remoteMssInRange`, #13). The rest are not proved yet.

| Invariant | What it rules out | Issue |
|---|---|---|
| `assemblerWellFormed` | More contigs than the assembler holds, empty ones, or ones not after a hole | [#8](https://github.com/ausimian/smollet/issues/8) |
| `assemblerFitsWindow` | Out-of-order data beyond the receive buffer's free space (smoltcp asserts `len_written == payload_len`). **smoltcp breaks it**: see below | [#9](https://github.com/ausimian/smollet/issues/9) |
| `sendSequence` | With a peer, SND.NXT behind SND.UNA, or more in flight than queued data, SYN and FIN (`flight_size` subtracts unguarded) | [#10](https://github.com/ausimian/smollet/issues/10) |
| `receiveSequence` | An ACK beyond RCV.NXT, or RCV.NXT past the advertised edge but for the peer's FIN (`last_scaled_window` subtracts unguarded) | [#11](https://github.com/ausimian/smollet/issues/11) |
| `tupleMatchesState` | A listening socket with a peer, or a connection without one | [#14](https://github.com/ausimian/smollet/issues/14) |
| `finMatchesState` | A state after the peer's FIN without it, or one before with it | [#15](https://github.com/ausimian/smollet/issues/15) |
| `sendsQueuedData` | A data segment that is not the queued bytes at its sequence number, or that is outside the peer's window (but for zero-window probes and fast retransmissions) | [#16](https://github.com/ausimian/smollet/issues/16) |

**smoltcp's SYN window overreach.** `advertisedFitsBuffer` (the window last
advertised fits the receive buffer's free space) is what keeps
`assemblerFitsWindow`, and smoltcp 0.14.0 breaks it. A SYN's window goes
unscaled, but smoltcp scales the value it recorded to find the receive
window's edge, so until its next ACK a socket with window scale `n` accepts
data up to `2ⁿ` times past its free space. A peer that sends there makes
smoltcp panic or deliver bytes it never received. In-order data past the
free space fails `len_written == payload_len` in debug builds and
`enqueue_unallocated`'s `assert!` in release builds. Out-of-order data past
it fails the first in debug builds; in release builds the assembler records
it unwritten, and once the gap fills it is delivered with whatever the
buffer held. smollet clamps where smoltcp asserts, so it never panics, but
delivers the stale bytes too. This is reported upstream as
[smoltcp-rs/smoltcp#1227](https://github.com/smoltcp-rs/smoltcp/issues/1227), still open on
`main` as of 2026-12-19. The vectors never send that far, so
`assemblerFitsWindow` holds on them, but neither invariant can be proved of
the engine while it keeps smoltcp's behaviour. `advertisedFitsBuffer` is
therefore not in `invariants`, and `Tests/Invariants.lean` pins the case.
Fixing it means departing from smoltcp, which needs an ADR: [#6](https://github.com/ausimian/smollet/issues/6).

**smoltcp's window scale of 15.** Our window scale is the one the receive
buffer's capacity needs, and smoltcp's `Socket::new` panics only above 2³⁰
bytes. A buffer of exactly 2³⁰ bytes gets scale 15, past RFC 7323's 14, and
smoltcp sends it in its SYN; `Smollet.Stack` accepts that capacity too.
`Step.windowScalesInRange` therefore assumes a buffer under 2³⁰ bytes, and
`Tests/Invariants.lean` pins the case. No step changes the capacity
(`Step.rxBuffer_capacity`), so the assumption is about how the socket was
made. Not reported upstream; still on smoltcp's `main` as of 2026-12-19:
[#27](https://github.com/ausimian/smollet/issues/27).

**Left out on purpose.** ADR 0003's example `SND.NXT ≤ SND.UNA + SND.WND` is
not an invariant of smoltcp: the peer may shrink its window below what has
been sent. `sendsQueuedData` states the part that holds, that new data is
sent inside the window.

**What the invariants do not cover.** They are about the engine's arithmetic
and bookkeeping, not a functional specification. Rewinding SND.NXT on a fast
retransmission, or queuing a byte that never arrived, breaks none of them;
the replays against smoltcp catch both. That the bytes delivered are the
bytes sent is milestone 5's end-to-end property.
