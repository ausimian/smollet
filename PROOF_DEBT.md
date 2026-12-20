# Proof debt

Properties smollet claims but has not yet proved. `main` never contains a
`sorry` (the `Checks` library rejects one, see ADR 0003), so everything here is
either checked only at runtime or being proved on a branch. Each entry links
its issue.

## Step invariants (milestone 3)

`Smollet.TCP.Socket.invariants` (`Smollet/TCP/Invariants.lean`) lists
properties every engine step should preserve. `lake test` checks them around
every engine step of every replayed test vector (`Tests/Invariants.lean`),
over IPv4 and over IPv6. Each set has 997 steps, and every one of its 268
segments sent is checked against `sendsQueuedData`. In each set 835 steps
start from a state satisfying all of them, and must end in one. The other
162 start from a state a test wrote directly that breaks one, and must keep
the rest: 102 a peer MSS below 48, 43 CLOSE-WAIT without the peer's FIN, 16
a 6-byte receive buffer under a 64-byte window, and one endpoints at odds
with the state. Each invariant also flags a socket built to break it.

All ten are proved, for every step `Smollet.TCP.Socket.Step` lists, and are
no longer debt: `buffersWellFormed` (`Step.buffersWellFormed`, closing #7),
`assemblerWellFormed` (`Step.assemblerWellFormed`, #8),
`windowScalesInRange` (`Step.windowScalesInRange`, #12), `remoteMssInRange`
(`Step.remoteMssInRange`, #13), `tupleMatchesState`
(`Step.tupleMatchesState`, #14), `finMatchesState` (`Step.finMatchesState`,
#15), `receiveSequence`
(`Step.receiveSequence`, #11), `sendSequence` (`Step.sendSequence`, #10,
for a transmit buffer of at most 2³⁰ bytes: see below), and
`advertisedFitsBuffer` and `assemblerFitsWindow`
(`Step.advertisedFitsBuffer` and `Step.assemblerFitsWindow`, #9). The
last two hold while the window scales are within 14, the peer's FIN
matches the state and RCV.NXT lies between the last ACK and the edge, and
the assembler fits while the window does.
So is `sendsQueuedData`, a property of each segment `prepare` builds rather
than of a step (`prepare_sendsQueuedData`, #16), for a transmit buffer of
at most 2³⁰ bytes while both buffers are well formed.

What is left is what the proofs assume of how a socket was made and what it
is fed, below.

**smoltcp's SYN window overreach, fixed.** smoltcp 0.14.0 works the receive
window's right edge out from the last ACK and window sent, scaling the
window even when it went unscaled in a SYN. Until its next ACK a socket with
window scale `n` accepts data up to `2ⁿ` times past its buffer's free space,
and then panics or delivers bytes it never received
([smoltcp-rs/smoltcp#1227](https://github.com/smoltcp-rs/smoltcp/issues/1227),
[#6](https://github.com/ausimian/smollet/issues/6)). After a SYN|ACK in
SYN-SENT the same formula leaves RCV.NXT past the edge when our SYN's window
was zero ([#34](https://github.com/ausimian/smollet/issues/34)), which made
`receiveSequence` false of the engine. ADR 0010 departs from smoltcp and
records the edge instead (`Socket.advertisedEdge`), so `advertisedFitsBuffer`
and `receiveSequence` hold, and `Tests/Invariants.lean` pins both cases.
`Step.advertisedFitsBuffer` and `Step.receiveSequence` prove them. In
SYN-SENT the window our SYN carried becomes the edge when the peer's SYN|ACK
arrives, so `advertisedFitsBuffer` asks that it fit the buffer too.

**smoltcp's text after the peer's FIN, fixed.** smoltcp 0.14.0 queues text
that arrives after the peer's FIN, giving the reader bytes from past the end
of the peer's stream. After a FIN at the window's right edge RCV.NXT is one
past the edge, and smoltcp's acceptability test then takes a segment about
2³¹ further on, whose bytes the assembler records beyond the buffer's free
space: `assemblerFitsWindow` was false of the engine. ADR 0011 departs from
smoltcp and ignores the text, as RFC 9293 asks, and `Tests/Invariants.lean`
pins the case.

**smoltcp's window scale of 15, fixed.** smoltcp 0.14.0 takes our window
scale from the receive buffer's capacity without a limit, and its
`Socket::new` panics only above 2³⁰ bytes, so a buffer of exactly 2³⁰ bytes
gets scale 15, past RFC 7323's 14, and smoltcp sends it in its SYN. Not
reported upstream; still on smoltcp's `main` as of 2026-12-19
([#27](https://github.com/ausimian/smollet/issues/27)). smollet clamps the
scale to 14 (`Socket.winShiftFor`), so `Step.windowScalesInRange` assumes
nothing of the buffer, and `Tests/Invariants.lean` pins the clamp.

**Transmit buffers of at most 2³⁰ bytes.** `sendSequence` compares SND.NXT
with SND.UNA by wrapping comparison, which says which comes first only
within 2³¹ of each other. What is in flight is at most the queued data and
a SYN and FIN, so a transmit buffer of at most 2³⁰ bytes keeps it in
range. `Step.sendSequence` assumes such a buffer, and well-formed buffers
(`Step.buffersWellFormed`), which keep what is queued within the capacity.
smoltcp sets no limit; `Smollet.Stack` refuses a buffer over 1 GiB, as it
does a receive buffer. No step changes the capacity
(`Step.txBuffer_capacity`), so the assumption is about how the socket was
made.

**Segments as an IP packet carries them.** A `process` step takes a
segment that is `received`: its window scale at most 14 and its payload at
most 65,535 bytes. Both hold of every segment parsed from an IPv4 or an
IPv6 packet's payload (`Ipv4Repr.parse_payload_size`,
`Ipv6Repr.parse_payload_size`, `TcpRepr.received_of_parse`), so the
assumption is discharged for both families. Jumbograms, the only IPv6
packets with a longer payload, are left out (ADR 0012). The interface hands
a socket segments parsed from either: from an IPv6 packet, the payload
after any hop-by-hop header, which is shorter still. The payload bound keeps a
segment's end within 2³¹ of its start, as smoltcp needs too: its
`SeqNumber + usize` panics past 2³¹ − 1. `Step.receiveSequence` relies on
it, and so the step invariants say nothing of a socket fed a longer
segment directly.

**Left out on purpose.** ADR 0003's example `SND.NXT ≤ SND.UNA + SND.WND` is
not an invariant of smoltcp: the peer may shrink its window below what has
been sent. `sendsQueuedData` states the part that holds, that new data is
sent inside the window.

**What the invariants do not cover.** They are about the engine's arithmetic
and bookkeeping, not a functional specification. Rewinding SND.NXT on a fast
retransmission, or queuing a byte that never arrived, breaks none of them;
the replays against smoltcp catch both. That the bytes delivered are the
bytes sent is milestone 5's end-to-end property.

## The interface's shortcuts

Where the interface skips work smoltcp does, because it can show that the
result is the same, `lake test` checks it against smoltcp's way. Each entry
says how much of the argument is proved.

**Egress revisits only the sockets that sent
([#62](https://github.com/ausimian/smollet/issues/62)).** After its first
pass over the socket set, `Interface.egress` visits only the slots whose
sockets sent a segment in the pass before, where smoltcp's `poll` passes
over every socket until a pass sends nothing. `Socket.prepare_idle` proves
the step the shortcut rests on: a socket `prepare` sends nothing from sends
nothing when asked again at the same instant, and is left as it was. That
the loop over the slots then sends the same packets in the same order as
smoltcp's passes is argued at `Interface.egress`, not proved.
`Tests/Interface.lean` runs the same connections with both, with and without
a budget, and asks for the same packets every round, and for nothing left
for a full pass after each egress.

**The socket for a segment is found by its tuple
([#64](https://github.com/ausimian/smollet/issues/64)).** smoltcp's
`process_tcp` gives an arriving segment to the first socket of the set that
`accepts` it. `Interface.connectionFor` asks only the slots indexed under
the segment's four-tuple (`Interface.connections`) and the open slots
without one (`Interface.untupled`), and takes the first of them that
accepts it. No other slot can: a socket with a tuple accepts only segments
for that tuple, and a closed one accepts none. So it finds the slot the walk
finds (`Interface.connectionScan`) while the index agrees with the socket
set (`Interface.indexWellFormed`), which every write to the socket set keeps
by `Interface.reindex`. Neither is proved. `Tests/Interface.lean` checks the
index after every step of its exchanges between interfaces, and every
arriving segment's slot against the walk; and a connection's tuple taken
again by a listener while the aborted connection still holds it, and
sockets listening in the socket set.
