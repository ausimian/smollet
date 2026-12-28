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

All of them are proved, for every step `Smollet.TCP.Socket.Step` lists, and are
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

Eight more were added for the refinement (milestone 4), and are proved too. The
refinement proof needs them, and the ten above allow sockets that break them,
though no trace from `Socket.new` reaches one.

- `sentFitsQueue` (`Step.sentFitsQueue`): what was sent lies within what is
  queued and our SYN or FIN.
- `queuesMatchState` (`Step.queuesMatchState`): nothing is queued to send
  before ESTABLISHED, or in FIN-WAIT-2 and TIME-WAIT, and nothing is held out
  of order before ESTABLISHED. This and the last are proved together, for a
  transmit buffer of at most 2³⁰ bytes.
- `maxSndWndInRange` (`Step.maxSndWndInRange`): the largest window taken from
  the peer is one a segment can carry.
- `windowFitsScale` (`Step.windowFitsScale`): what is left of the window
  advertised is no more than an ACK can offer.
- `heldBeforeEdge` (`Step.heldBeforeEdge`): the data held out of order lies
  before the window's right edge, until the peer's FIN. This and the last are
  proved together, while the other invariants of the receive side hold.
- `passiveOpenAcked` (`Step.passiveOpenAcked`): after a passive open, no ACK
  goes before our SYN, and none is owed after it until our SYN is
  acknowledged.
- `closeTimerMatchesState` (`Step.closeTimerMatchesState`): the close timer
  runs only in TIME-WAIT, or in CLOSED once a TIME-WAIT is aborted or times out.
- `probeTimerMatchesWindow` (`Step.probeTimerMatchesWindow`): the zero-window
  probe timer runs only while the peer's window is zero. This and the last are
  proved together.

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
sent inside the window, but for a zero-window probe's byte. It holds a fast
retransmission to that too: past the window, one sends only what was sent
before (#140).

**The receive window's edge moves right only, proved of every ACK the engine
sends.** RFC 7323 §2.4 asks that data an earlier ACK allowed
still be taken (#100). `Socket.edgeAfter_rcvNxt` proves that an ACK of RCV.NXT
leaves the furthest edge advertised, from a socket that keeps the invariants. When
data fills a hole, `receive` answers with an ACK in the middle of the step, and
there it also needs the data held to lie before the edge, which `heldBeforeEdge`
says. `Socket.refines_process` covers that ACK as the spec states it: the window it
offers moves the edge back by less than a unit of the window field, and the
socket's RCV.NXT and window are the spec's afterwards. `Socket.refines_dispatch`
does the same for the ACKs that `dispatch` sends.

**What the invariants do not cover.** They are about the engine's arithmetic
and bookkeeping, not a functional specification. Rewinding SND.NXT on a fast
retransmission, or queuing a byte that never arrived, breaks none of them;
the replays against smoltcp catch both. That the bytes delivered are the
bytes sent is milestone 5's end-to-end property.

## Refinement against RFC 9293 (milestone 4)

ADR 0017 states that the engine refines RFC 9293's event processing
(`Smollet.Spec.Rfc9293`) with the relaxations `Spec.kept`
([#94](https://github.com/ausimian/smollet/issues/94)).

**Proved: the user calls.** `Smollet.TCP.Refinement.Calls` has a theorem
for each constructor of `Socket.LStep` that is a user call, a refusal, a
setter, `bind` or `reset`: from a socket that refines a TCB, the spec
follows the step's labels to a TCB the next socket refines. They assume a
transmit buffer of at most 2³⁰ bytes, as `Step.sendSequence` does (above).
`refines_status` says that a socket's state is what STATUS answers.

**Proved: SEGMENT ARRIVES in LISTEN and SYN-SENT** (§3.10.7.2, §3.10.7.3).
`Smollet.TCP.Refinement.ArriveOpen` has `refines_process_listen` and
`refines_process_synSent`: from a socket in that state that refines a TCB,
the spec follows an accepted segment's arrival, and the reply if there is
one, to a TCB the next socket refines. They assume the same bound on the
transmit buffer, and what `LStep.process` asks of a segment: that the socket
`accepts` it, and that its window scale and size are ones an IP packet
carries (`TcpRepr.received`). As the spec is about safety alone, they do not
say that a segment owed is sent. One was not, the reset an unacceptable ACK
with PSH or FIN draws in SYN-SENT (#123), and only reading the proof showed
it.

**Proved: the text of a segment** (§3.10.7.4, seventh step).
`Smollet.TCP.Refinement.Text` has `receive_mem_processText`: the spec's
`processText` allows what `Socket.receive` does with the text that `trimToWindow`
keeps. The theorems below use it.

**Proved: SEGMENT ARRIVES in every state** (§3.10.7).
`Smollet.TCP.Refinement.ArriveConnected` has `refines_process_synReceived`, for
SYN-RECEIVED and the synchronized states (§3.10.7.4), and `refines_process`, which
puts it together with the two above. In CLOSED `accepts` takes no segment. They
assume what the two above do, and one thing more: that the assembler has room for
at least one range (`0 < assembler.capacity`). With room for none, the assembler
refuses even the text at RCV.NXT, which the spec does not allow. No invariant says
so, as `Assembler.wellFormed` allows a capacity of 0 with nothing held.

**What `Socket.refines` assumes.** Two hypotheses are about how the socket
was made, and no step changes either:

- The transmit buffer holds at most 2³⁰ bytes. `Stack.new` enforces it, and
  `Step.txBuffer_capacity` says that no step changes it.
- The assembler has room for a range. `Socket.new` gives it room for 4
  (`assemblerContigs`), and `Step.assembler_capacity` says that no step changes
  that.

**Not proved: that a reply owed is sent.** The spec is about safety alone. A
segment that the engine drops, where the RFC asks for an ACK, refines the spec all
the same. Neither the proof nor the check can see such a drop, as with #123, #147,
#167, #169 and #171. Only reading the code against the RFC finds one. Reading it
for slice 5 left none open. One is kept: a segment outside the window with no ACK
field draws no ACK (#170, ADR 0019).

**Proved: the timers.** `Smollet.TCP.Refinement.Timers` has `refines_prepare`. It
covers the user timeout, the end of TIME-WAIT, a connection whose address has gone,
and a retransmission set up, of which the spec sees nothing. It says nothing of the
segment `prepare` builds.

**Proved: sending.** `Smollet.TCP.Refinement.Dispatch` has `refines_dispatch`: the
spec follows the timers, and the segment that `dispatch` sends if there is one, to a
TCB the next socket refines. `emit_connected` is its largest part. Every keep-alive,
plain ACK, piece of text and FIN sent once connected is one the spec allows.

**Proved: every step.** `Smollet.TCP.Refinement.Simulation` has `Socket.refines`,
which puts all of these together for any `Socket.LStep`, and `Socket.refines_new`,
which relates a new socket to the initial TCB. So every socket that a run of steps
reaches from `Socket.new` refines a TCB that the spec reaches by the labels of the
run. That is by induction on the run, which is not stated as a theorem.

`lake test` checks the refinement over both vector sets
(`Tests/Refinement.lean`). Every engine
step, labelled as `Socket.LStep` labels it, is followed in the spec from a
TCB related to the socket before it (`Socket.Refines`, `Spec.seed`) to one
related to the socket after it. In each set 835 steps start from a socket
that keeps the invariants, and all of them are followed. The other 162
start from a socket a test broke, which `Refines`, as it includes the
invariants, relates to no TCB; they are skipped, as the invariant check
counts them. Engine traces from `Socket.new` witness the
departures no vector shows. Nine are kept as relaxations (ADR 0019 to
ADR 0027), and twenty-three are fixed (#98, #99, #100, #102, #103, #105,
#106, #107, #112, #113, #115, #116, #119, #120, #128, #129, #130, #134,
#140, #148, #151, #152, #153).

The check is weaker than the proof, which it came before. It still tests what the
proof does not: that each relaxation is needed. Of the steps followed, 242
in each set show no label, and most runs between seeds are a step or
none. `Tests/Refinement.lean` labels the vector steps by hand, as
`Socket.LStep` labels them, which nothing but inspection ties together.

`Tests/Random.lean` follows made-up traces as well, 9600 of them and the
same on every run, from `Socket.new` through segments near the edges of the
sequence space, `prepare` with and without its segment going, and user calls.
A step the spec rejects passes only if repairing departures the test lists
makes the spec follow it, and each must still be found. It lists none, so the spec
follows every step of these traces. They carry no timestamps or SACK, use IPv4
alone and leave congestion control off.

The proof will inherit `Step.lean`'s claim, made by inspection, that its
steps are the only ways the interface and the socket API change a socket.

## The interface's shortcuts

Where the interface skips work smoltcp does, because it can show that the
result is the same, `lake test` checks it against smoltcp's way. Each entry
says how much of the argument is proved.

**Egress visits only the sockets that are due
([#62](https://github.com/ausimian/smollet/issues/62)).** smoltcp's `poll`
passes over every socket until a pass sends nothing, and its `poll_at`
walks every socket. `Interface.egress` first visits only the slots due at
the instant (`Interface.dueSlots`), then only the slots whose sockets sent
a segment in the pass before; `Interface.pollAt` gives the earliest wake.
Each slot's wake is its socket's `pollAt`, recorded when the slot is
written (`Interface.wake`, `wakes`, `dueNow`, `timers`).

The steps the shortcut rests on are proved. Before its wake, a socket's
`prepare` sends nothing and changes nothing
(`Socket.prepare_before_pollAt`, and `Interface.prepare_of_wake_after` for
the recorded wake), and the wake does not depend on the time
(`Socket.pollAt_of_ipMtu`). A socket `prepare` sends nothing from sends
nothing when asked again at the same instant, and is left as it was
(`Socket.prepare_idle`).

Three things are not proved. First, that the ready set agrees with the
socket set (`Interface.indexWellFormed`), which every write to the socket
set keeps by `Interface.noteSlot`, and which needs the addresses and the
MTU fixed once sockets exist. Second, that no slot egress skips is one a
full pass would drop: a pass prunes each slot it visits, and a closed
socket without a tuple is never due, so every write that can make a slot
prunable prunes it (`Interface.prunable`). Third, that the loop over the
slots then sends the same packets in the same order as smoltcp's passes,
which is argued at `Interface.egress`. `Tests/Interface.lean` checks the
ready set, and that no slot is left prunable, after every step of its
exchanges, and checks `pollAt` against a walk (`Interface.pollAtScan`). It runs the same connections with both kinds of
egress, with and without a budget, and through retransmissions, user
timeouts, keep-alives, delayed ACKs and TIME-WAIT with nothing arriving. It
asks for the same packets every time, and for nothing left for a full pass
after each egress.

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
by `Interface.noteSlot`. Neither is proved. `Tests/Interface.lean` checks the
index after every step of its exchanges between interfaces, and every
arriving segment's slot against the walk; and a connection's tuple taken
again by a listener while the aborted connection still holds it, and
sockets listening in the socket set.
