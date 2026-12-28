# AGENTS.md

smollet is a user-mode TCP/IP stack in Lean 4, ported from smoltcp 0.14.0,
with kernel-checked proofs about its TCP implementation.

## Status

M0 is merged: IPv4 and TCP wire formats, the Internet checksum and sequence
numbers, with round-trip and checksum proofs. M1 is merged: `oracle/`
records smoltcp 0.14.0's 195 `tcp.rs` socket tests as JSON vectors (191 of
them; see `oracle/README.md`), and `lake test` replays them against the pure
engine (`Smollet.Storage`, `Smollet.Time`, and `Smollet.TCP`'s `Socket`,
`Process` and `Dispatch` with their building blocks), which reproduces all
242 recorded sockets exactly, but for the steps `Tests/Departures.lean`
lists since ADR 0013. The step invariants
(`Smollet.TCP.Invariants`) are checked around every replayed step and listed
in `PROOF_DEBT.md`.

M2 (the shell, socket API, links and benchmark) has merged, in four
slices, each its own PR. The v0.1.0 release it was to bring is on hold:
do not tag or release it until the maintainer asks.

1. Merged: the pure interface. `Smollet.Wire.ICMPv4` with its round-trip
   proof, and `Smollet.Interface`, smoltcp's interface for `medium-ip`,
   `proto-ipv4`, `socket-tcp` and `auto-icmp-echo-reply`, with ADR 0004's
   listeners and backlog, RFC 6528 initial sequence numbers
   (`Smollet.TCP.Isn`) and ephemeral ports.
2. Merged: links (`Smollet.Link`: loopback and a lossy in-memory
   pair) and the shell (`Smollet.Stack`: a task that owns the interface,
   ADR 0008), with the interface recording which sockets and listeners
   each step changes.
3. Merged: the socket API (`Smollet.Async.TCP`: `Smollet.TCP.Socket.Server`
   and `Client`, mirroring `Std.Async.TCP.Socket`) on the stack, raising
   the errors of ADR 0007 and ADR 0009 (`Smollet.Errno`). The interface
   records why each connection closed (`Slot.closedBy`) and gives slots
   and listeners ids that are never reused.
4. Merged: the throughput benchmark (`Bench.lean`, `lake exe bench`),
   run in CI and reporting in the job summary without failing the build.
   It sweeps buffer capacity, since a copy of the interface's buffers
   shows only as throughput falling as they grow (ADR 0008).

M3 (the step invariants proved) has merged, in five slices, each its own
PR: its ten invariants are proved for every step, and so are the eight M4
added. `Smollet.TCP.Socket.Step` lists what a step is; each invariant's
proof is in `Smollet/TCP/Invariants/`, and `PROOF_DEBT.md` lists what the
proofs assume.

1. Merged: `buffersWellFormed`, `windowScalesInRange` (then for receive
   buffers under 2³⁰ bytes, until #27) and `remoteMssInRange`, with
   `Socket.Step`, the per-phase field lemmas (`Smollet.TCP.Frame`) and the
   ring buffer's lemmas (`Smollet.Storage.RingBufferWellFormed`).
2. Merged: `tupleMatchesState` and `finMatchesState` (#14, #15), from
   `vcgen` specs for `transition` and a frame lemma for `prepare`
   (`Smollet.TCP.Invariants.State`).
3. Merged: `assemblerWellFormed` (#8), from the assembler's lemmas
   (`Smollet.Storage.AssemblerWellFormed`): `addThenRemoveFront` keeps it,
   though `add` alone may leave data at the front
   (`Smollet.TCP.Invariants.Assembler`).
4. Merged: the sequence-number invariants, `receiveSequence` (#11) and
   `sendSequence` (#10) (`Smollet.TCP.Invariants.ReceiveSequence` and
   `SendSequence`). ADR 0010 first fixed the receive window's edge (#6,
   #34), without which `receiveSequence` was false of the engine.
   `sendSequence` assumes a transmit buffer of at most 2³⁰ bytes, which
   `Stack.new` enforces.
5. Merged: `sendsQueuedData` (#16), of every segment `prepare` builds
   (`Smollet.TCP.Invariants.QueuedData`), and `advertisedFitsBuffer` and
   `assemblerFitsWindow` (#9) (`Smollet.TCP.Invariants.ReceiveWindow`).
   ADR 0011 first stopped the engine queuing text after the peer's FIN,
   without which `assemblerFitsWindow` was false of it, and
   `advertisedFitsBuffer` now also asks that our SYN's window fit the
   buffer in SYN-SENT.

TCP over IPv6 (ADR 0012, #42) has merged, in six slices, each its own
PR.

1. Merged: ADR 0012.
2. Merged: a family-neutral core, with no change in behaviour. The core
   takes `Std.Net.IPAddr` where it took `IPv4Addr`: `Endpoint`,
   `ListenEndpoint`, `Cidr` (whose prefix fits its family), `Context`,
   `Packet`, every phase of `process`, `Dispatch` and `Wire.TCP`. The
   address helpers are in `Smollet.Addr`. The engine looks at the family
   only for the IP header's length in the MSS, the checksum's
   pseudo-header (both families) and the bytes `isnFor` hashes. `accepts`
   and `connect` refuse a pair of addresses of two families. The interface
   still carries IPv4 only: `Stack.new` refuses an IPv6 address, and
   `IpPacket.ofTcp` drops a segment between IPv6 addresses.
3. Merged: the IPv6 wire format (`Smollet.Wire.IPv6`), smoltcp's
   `wire::ipv6` packet and `Repr`, with `Ipv6Repr.parse_emit` and
   `Ipv6Repr.parse_payload_size`. With the second, `received_of_parse`
   covers segments carried by either family, which discharges
   PROOF_DEBT's "Segments as an IP packet carries them" for IPv6 too.
   `IpProtocol` names smoltcp's next headers, hop-by-hop and ICMPv6
   among them, and carries any other number. The interface still parses
   IPv4 packets only.
4. Merged: the IPv6 vectors. `oracle/generate.py` records smoltcp's
   socket tests a second time, with `proto-ipv6` in place of
   `proto-ipv4`, into `Tests/vectors/tcp-ipv6`, and every suite that
   reads vectors replays both sets: all 191 IPv6 vectors replay exactly,
   and keep the invariants. The reader prints and parses addresses as
   smoltcp's `Display` does (RFC 5952; endpoints without brackets). The
   vectors needed one change to the engine, brought forward from the
   interface's IPv6 layer where ADR 0012 placed it: `Context.sourceAddress`
   chooses IPv6 source addresses as smoltcp's `get_source_address_ipv6`
   does.
5. Merged: the interface's IPv6 layer, smoltcp's for `medium-ip` with
   `proto-ipv4` and `proto-ipv6`. The wire formats `Smollet.Wire.ICMPv6`
   (with `Icmpv6Repr.parse_emit`), `IPv6ExtHeader`, `IPv6Option` and
   `IPv6HopByHop` (with `Ipv6HopByHopRepr.parse_emit`), with smoltcp's
   tests. `Interface.processIpv6` and the functions it calls port
   `process_ipv6`, `process_hopbyhop`, `process_nxt_hdr`,
   `process_icmpv6` and `icmpv6_reply`, quirks included (#48 and #50,
   since fixed: `has_solicited_node` compared the last 16 bits alone, and
   the ICMPv6 errors departed from RFC 4443 and RFC 8200).
   `IpPacket` has a constructor per family, and `ofTcp` sends segments
   between IPv6 addresses. `Tests/InterfaceIPv6.lean` ports smoltcp's
   IPv6 interface tests for an IP medium, and the interface tests run on
   smoltcp's five-address `setup`. The engine did not change. `Stack.new` still
   refused an IPv6 address.
6. Merged: the stack and the socket API over IPv6. `Stack.new` takes
   IPv6 addresses, and `Smollet.Async.TCP` takes and gives IPv6 socket
   addresses, dual-stack as Lean's own sockets are, row by row as ADR
   0012's table gives it: a server on `[::]` takes both families and one
   on `0.0.0.0` IPv4 alone, port conflicts follow Linux and the errno
   macOS. IPv4-mapped addresses exist only in the socket API: the
   interface records each socket's family for it (`SocketFamily`,
   `Slot.family`, `Listener.family`), offers a listener the families it
   takes, and checks port conflicts by the addresses each takes. ADR 0012
   records a second probe of Lean's sockets and the cases it settles. The
   benchmark and `examples/tun` run over both families, and CI tests the
   example against Linux's IPv6 stack. The engine did not change.

The smoltcp bugs ADR 0013 lets smollet fix, each its own PR:

1. Merged: #35 (ADR 0014). `close` in SYN-RECEIVED queues the close
   until our SYN is acknowledged (`Socket.closeQueued`), then moves to
   FIN-WAIT-1 or LAST-ACK, rather than moving to FIN-WAIT-1 at once and
   never sending the FIN. `Tests/Departures.lean` lists the vector step
   this changes.
2. Merged: #27. `winShiftFor` clamps our window scale to RFC 7323's 14,
   where smoltcp gives a 2³⁰-byte receive buffer scale 15, so
   `Step.windowScalesInRange` assumes nothing of the buffer. No vector
   step changes.
3. Merged: #48. `Interface.hasSolicitedNode` compares the whole
   solicited-node group, RFC 4291's (`Smollet.solicitedNode`), where
   smoltcp compares the last 16 bits alone and so takes foreign unicast
   destinations for its own. The interface alone changes; no vector step
   does.
4. Merged: #50. The interface's ICMPv6 errors follow RFC 4443 and RFC
   8200: a parameter problem points at the octet in error
   (`optionFailureAt`, and `processNextHeader`'s `nextHeaderAt`) and
   quotes the packet from its start; an unrecognised next header sent to
   a multicast group draws none; and `icmpv6Reply` answers from the
   destination only if it is the interface's own. The interface alone
   changes; no vector step does.
5. Merged: #59 and #60. `Interface.loopbackAllowed` takes a packet to
   `::1` only if the interface holds `::1` and the packet comes from one
   of its own addresses, and `icmpv6Reply` answers nothing from `::1` to
   an address the interface does not hold (RFC 4291 §2.5.3). Holding `::1`
   was what made an interface a loopback one, until item 6. The interface
   alone changes; no vector step does.
6. Merged: #71 and #73 (ADR 0015). The link says whether it is a
   loopback link (`Link.isLoopback`, set by `Link.loopback`), and
   `Stack.new` copies it into `Interface.loopbackLink`. On any other link
   `loopbackAllowed` drops a packet from or to `::1`, `Interface.sendable`
   sends none, and `Stack.new` refuses the address `::1`; on a loopback
   link `::1` is taken as in item 5. IPv4's 127/8 is left for #78. No
   vector step changes.
7. Merged: #72. IPv6 source addresses follow RFC 6724: `prefersSource`
   applies rules 1, 2 and 8 in order, each only on a tie, with RFC
   6724's scopes (`Smollet.scope`: `::1` and `fe80::/10` link-local,
   other unicast global, multicast by its field), and
   `sourceAddress` takes `::1` for `::1` alone, and only if the
   interface holds it, and gives none when there is no candidate, which `connect` and the socket API refuse
   (`ENETUNREACH`). smoltcp's `x_multicast_scope` is gone. No vector
   step changes.
8. Merged: #80 (ADR 0016). `Interface.connectSocket` checks a given IPv6
   local address against the destination, as RFC 6724 §4 asks: `::1`
   only for an interface that holds it (`unaddressable`), and from `::1`
   only to `::1` or the interface's own addresses (`hostUnreachable`,
   raised as `EHOSTUNREACH`, a new errno, as Lean's sockets on macOS
   do). No vector step changes.
9. Merged: #78. IPv4's 127/8 follows `::1` (item 6): on a link that is
   not a loopback link, `processIpv4` drops a packet from or to 127/8
   first (`Smollet.isLoopbackV4`), `Interface.sendable` sends none, and
   `Stack.new` refuses an address in 127/8. The ported tests that use
   127/8 run on a loopback link. A connection bound to 127/8, or to
   127/8 it does not hold, is left for #83. No vector step changes.
10. Merged: #89. TIME-WAIT lasts 2×MSL, 240 s, as RFC 9293 requires
    (MUST-13), rather than smoltcp's `CLOSE_DELAY` of 10 s
    (`Smollet.TCP.msl`, `closeDelay`). `Tests/Departures.lean` lists
    the 17 vector steps in each set that record the close timer or a
    `poll_at` waiting for it. Departures now merge their state object by
    object, so an entry can give one field of `observed`.
11. Merged: #85. `checkAck` refuses an ACK beyond the highest sequence
    number sent (`Socket.sndMax`, set in `afterSend` and never rewound by
    a retransmission timeout), answering it with a challenge ACK, where
    smoltcp takes an ACK for anything queued and drops unsent data as
    delivered. A state decoded from a vector takes everything queued as
    sent, but where item 32 can tell and for a passive open's SYN,ACK that
    is still to go, so the vectors keep smoltcp's bound. No vector step changes.
12. Merged: #86. `takeAck` takes the peer's window only from a segment
    `windowFresh` allows: a SYN, or one no older than the segment it was
    last taken from, by RFC 9293's SND.WL1 and SND.WL2 test (`sndWl1`,
    `sndWl2`), where smoltcp takes every acceptable segment's window. A
    state decoded from a vector takes its window from an older segment,
    so the next segment's window is taken. Item 35 takes the window of the
    segment that completes SYN-RECEIVED always. No vector step changes.
13. Merged: #102. `Socket.closeErrorCheck` gives the error RFC 9293
    §3.10.4 answers a CLOSE that changes nothing: `invalidState` in
    CLOSED, `closing` in CLOSING, LAST-ACK and TIME-WAIT, where smoltcp's
    `close` answers nothing. `close` itself is unchanged, so `Step` and
    the proofs are. `Tests/Departures.lean` lists the five vector steps
    in each set that close in those states.
14. Merged: #103. `Socket.listen` refuses a socket already in LISTEN
    (`invalidState`), as it refuses every open state, where smoltcp
    succeeds again on the same endpoint. RFC 9293 §3.10.1 gives a
    passive OPEN in LISTEN no answer; M4's spec reads it as "connection
    already exists", like the other states. `Interface.startListening`
    never calls it on a listening template. `Tests/Departures.lean`
    lists `test_listen_twice` step 1 in each set.
15. Merged: #105. `Socket.abortErrorCheck` gives the error RFC 9293
    §3.10.5 answers an ABORT in CLOSED, `invalidState`, where smoltcp's
    `abort` answers nothing, as #102 did for CLOSE. `abort` itself is
    unchanged. No vector step changes.
16. Merged: #106. `Socket.listen` and `Socket.connect` refuse a socket
    in TIME-WAIT (`invalidState`), as they refuse every state but CLOSED:
    RFC 9293 §3.10.1 answers "connection already exists" there, where
    smoltcp starts afresh. No vector step changes.
17. Merged: #107. The RST of an abandoned connection goes at SND.NXT
    (`sndMax`, which a CLOSED socket keeps), as RFC 9293 §3.10.5 gives
    it, where smoltcp sends it at `remote_last_seq`, which a
    retransmission timeout rewinds. ACKs after a timeout are left to #98.
    No vector step changes.
18. Merged: #99. `checkAck` lets through a segment whose ACK is below
    SND.UNA, by no more than the largest window taken from the peer
    (`Socket.maxSndWnd`, MAX.SND.WND), and `takeAck` ignores the ACK
    (`currentAck`), so that the segment's text is taken. One further
    below is answered with a challenge ACK (RFC 5961, MAY-12). smoltcp
    drops both without an answer. `Tests/Departures.lean` lists
    `test_established_bad_ack` step 1 in each set.
19. Merged: #100. An ACK moves the receive window's right edge right only
    (`Socket.edgeAfter`), so that data an earlier ACK allowed is taken
    (RFC 7323 §2.4, a MUST), where smoltcp takes the last ACK's edge,
    which a scaled window's rounding can put a few bytes back. ADR 0010
    is amended. No vector step changes.
20. Merged: #112 and #115. The peer's FIN is taken only if it lies at
    RCV.NXT once its segment's text is queued (`Socket.finInOrder`), so not
    when that text was cut to the window, where smoltcp takes it and the
    data cut is lost. A segment whose FIN alone is new is accepted
    (`Socket.finAlone`), where smoltcp measures it by its text and drops
    it; with a zero window it is still refused, and answered with an ACK.
    A FIN just past the window's edge, with no text cut, is taken as before
    (ADR 0027). No vector step changes.
21. Merged: #119. A SYN with no MSS option, or an MSS of 0, sets the
    peer's MSS to the default (`takeMss`), as RFC 9293 §3.7.1 requires
    (MUST-15), where smoltcp keeps what the socket held: a listener that
    an RST returned to LISTEN kept the last peer's. No vector step
    changes.
22. Merged: #120. An ACK of our SYN that arrives before the SYN has gone is
    answered with an RST in SYN-SENT and SYN-RECEIVED (`Socket.acksSyn`),
    as RFC 9293 §3.5.2 asks for an ACK of "something not yet sent", where
    smoltcp takes it. SND.NXT is the ISS until our SYN goes, in the engine
    and the spec, so an abort before then sends its RST at the ISS. No
    vector step changes.
23. Merged: #123. In SYN-SENT `checkAck` answers an unacceptable ACK with
    an RST whatever else the segment carries, but for an RST, as RFC 9293
    §3.10.7.3 asks, where smoltcp drops one with PSH or FIN without an
    answer. The refinement check cannot see this: the spec is about
    safety, so an RST owed need never go. No vector step changes.
24. Merged: #128. An RST is taken or dropped by its sequence number alone
    (`Socket.rstValid`): at RCV.NXT whatever the window, or inside the
    window, as RFC 9293 §3.5.3 and MUST-66 ask, where smoltcp goes by the
    range its text covers. The spec had the same mistake at a zero window
    (`Tcb.rstValid`). No vector step changes.
25. Merged: #129. When the retransmission timer expires at a zero window
    with data queued, `runTimers` starts the zero-window probe timer
    (MUST-35), where smoltcp leaves the timer idle, and so sends nothing,
    or keep-alives with data outstanding. No vector step changes.
26. Merged: #134. An ACK that closes the peer's window starts the
    zero-window probe timer (`updateTimers`) only when it leaves nothing in
    flight. Until then the retransmission timer runs on (RFC 6298 §5),
    where smoltcp gives it up, and can leave what was lost behind the ACK
    unsent. No vector step changes.
27. Merged: #135. A fast retransmission sends our FIN again when it is
    alone in flight (`seqToTransmit`), where smoltcp sends nothing and
    leaves the timer idle. The refinement check cannot see this: the spec
    is about safety, so a FIN owed need never go. No vector step changes.
28. Merged: #130. Our FIN goes for the first time only inside the peer's
    window (`Socket.finMayGo`), or alone as the zero-window probe, where
    smoltcp ignores the window. At a zero window `close` and
    `updateTimers` start the probe timer for a FIN as for data. A probe's
    byte carries no FIN. The spec counts the FIN in `emitAck`'s window
    test. One vector step in each set changes: step 9 of
    `test_fin_wait_1_retransmit_reset_after_ack`.
29. Merged: #140. A fast retransmission sends again what was sent before
    (`Socket.sentLen`), whatever the peer's window, and new data only inside the
    window (`prepare`), where smoltcp sends up to an MSS of what is queued.
    `sendsQueuedData` holds fast retransmissions to this, where it
    exempted them. No vector step changes.
30. Merged: #113. In LAST-ACK an ACK of nothing new is taken as in the
    other states: its window, and its count as a duplicate. smoltcp only
    answers it with a challenge ACK, a reply kept here, after the ACK is
    taken (`challengedInLastAck`), though RFC 9293 does not ask for it.
    One field changes at step 3 of `test_last_ack_ack_not_of_fin` and of
    `test_last_ack_duplicate_ack_challenge_ack` in each set.
31. Merged: #116. The ACK and window a zero-window probe or a keep-alive
    carries are recorded like any other's (`afterSend`), so the window
    offered is honoured, where smoltcp forgets it. The peer may drop
    either segment unread, so one that is due waits while an ACK or a
    window update is owed (`owesAck`), and a plain ACK goes first
    (ADR 0010). No vector step changes.
32. Merged: #98. An ACK with nothing else in it goes at SND.NXT (`Socket.ackSeq`),
    as RFC 9293 §3.10.7.4 gives it, where smoltcp sends it where sending
    resumes, which a retransmission timeout rewinds. `afterSend` moves
    `remoteLastSeq` only for a segment that takes sequence space, so that
    such an ACK does not cancel a retransmission. After a zero-window probe
    it still goes before the probe's octet (ADR 0026). A state decoded from
    a vector takes `sndMax` from the RTT estimator where it can. No vector
    step changes.
33. Merged: #147. In the synchronized states `checkAck` answers any SYN with
    a challenge ACK, as RFC 9293 §3.10.7.4 asks (a MUST), where smoltcp
    answers only a SYN,ACK, if it is outside the window or acknowledges
    something not sent. A SYN no longer restarts TIME-WAIT. SYN-RECEIVED is
    item 34's. The refinement check cannot see this: the spec is about
    safety, so an ACK owed need never go. No vector step changes.
34. Merged: #152. In SYN-RECEIVED `checkAck` returns a passive open to LISTEN
    on a SYN in the window (`Socket.leaveSynReceived`, CLOSED if a close is
    queued), as an RST does and RFC 9293 §3.10.7.4 asks, where smoltcp drops
    it. Any other SYN there draws a challenge ACK, but for one with no ACK
    while our SYN,ACK is still to go, which answers it (`ackToTransmit`):
    after an active open wherever it lies, and otherwise outside the window,
    as the peer's own SYN is when it comes again. A bad ACK is still reset
    first (ADR 0019). The spec returned to LISTEN for the peer's own SYN with
    text that reaches into the window, and no longer does (`checkSyn`). No
    vector step changes.
35. Merged: #148. The segment that completes SYN-RECEIVED gives its window
    wherever it starts, as RFC 9293 §3.10.7.4 asks: `transition` sets
    SND.WL1 and SND.WL2 there so that `windowFresh` allows it. Since item 12
    one that started before the peer's SYN did not. smoltcp takes every
    acceptable segment's window. No vector step changes.
36. Merged: #139. The peer's FIN is no duplicate ACK (`takeAck`), as RFC 5681
    §2 (c) asks, and leaves their count alone (§3.2). smoltcp counts one with
    no text. The refinement check cannot see this: a retransmission is always
    allowed, and congestion control is outside the spec. No vector step
    changes.
37. Merged: #161. Only an ACK that moves SND.UNA starts the count of duplicate
    ACKs again (`takeAck`), as RFC 5681 §3.2 asks, where smoltcp starts it
    again on text and on a window update too, on purpose. The refinement
    check cannot see this either. `Tests/Departures.lean` lists the steps of
    three fast retransmission tests in each set.
38. Merged: #151. Once the peer's FIN is received another is ignored
    (`finInOrder`), and the ACK and window of its segment taken, where
    smoltcp drops the segment, or refuses it if it starts before RCV.NXT.
    It counts in the segment's length for the window test (`laterFinLen`).
    The spec took the second FIN, putting RCV.NXT past the end of the peer's
    stream, and now ignores it too (`processFin`). It also lets TIME-WAIT's
    timer restart or not on the peer's FIN sent again; TIME-WAIT is unchanged
    in the engine. No vector step changes.
39. Merged: #153. After a FIN just past the receive window, RCV.NXT is one
    past the edge until the next ACK goes, and the window is empty
    (`receiveWindow`). smoltcp takes it for one with room, so it drops the
    peer's next segment and accepts one about 2³¹ further on. No vector step
    changes.
40. Merged: #167. Out-of-order text the assembler has no room for (it holds
    four ranges) is dropped and answered with a duplicate ACK (`receive`), as
    RFC 5681 §4.2 asks, where smoltcp sends nothing. The refinement check
    cannot see this: the spec is about safety, so an ACK owed need never go.
    No vector step changes.
41. Merged: #169. A FIN with no text, ignored because text before it is
    missing, is answered at once with a duplicate ACK (`finAfterGap`), as RFC
    5681 §3.2 asks, where smoltcp sends nothing. A FIN after the peer's own is
    not answered this way (#151), and one with text is answered by `receive`.
    The refinement check cannot see this either. No vector step changes.
42. Merged: #171. A FIN outside the window is answered with an ACK every time,
    with text or without (`trimToWindow`), as RFC 9293 §3.10.7.4 asks. smoltcp
    limits one with no text to one ACK a second, with its challenge ACKs. A
    keep-alive and any other empty segment stay limited, so that two peers out
    of step do not answer each other for ever. The refinement check cannot see
    this either. One vector step in each set changes: step 3 of
    `test_time_wait_retransmit`, which sends the same ACK but leaves the limit's
    timer alone.
43. Merged: #177. A fast retransmission that `prepare` builds and that is not
    sent, as when `Interface.egress` runs out of budget, stays to go
    (`pendingFastRetransmit`) until `afterSend` records it as sent, or
    `takeAck` finds everything sent acknowledged. smoltcp forgets it in
    `prepare`, with the retransmission timer idle, so the data never goes
    again. A keep-alive goes only with nothing outstanding, as RFC 9293 §3.8.4
    asks (MUST-26), where smoltcp sends one after such a loss. No vector step
    changes.

M4 (refinement against RFC 9293, ADR 0017, #94) was built in six slices,
each its own PR or PRs into `main`. Fixes M4 finds in the engine have an
issue and a PR of their own (ADR 0013). The first four slices were built
on an `m4` branch, merged in #126 and since deleted.

1. Merged: the spec, `Smollet.Spec.Rfc9293`: RFC 9293 §3.10 as an
   executable relation, `Spec.next rs t l` listing every TCB reachable
   on a label with the relaxations `rs`, and `Spec.Step` membership in
   it. It imports `Smollet.Seq` and `Smollet.Time` alone;
   `Smollet.Spec.OfRepr` maps a `TcpRepr` onto its `Seg`. `Spec.kept`
   held one relaxation, ADR 0014's (`closeAfterSynAcked`): urgent
   data is left out of the spec, so it is not one (ADR 0017 and ADR 0018
   amended). The module's documentation lists its readings of the RFC.
   `Tests/Spec.lean` runs short traces through it, the relaxation's
   witnesses among them. No proofs.

2. Merged: labelled steps and the refinement checked over both
   vector sets. `Socket.LStep s ls s'` (`Smollet.TCP.LStep`) is
   `Socket.Step` with the `Spec.Label`s the step shows, a list: none for a
   setter, a segment's arrival and the reply `process` sends, a timeout
   and the segment `dispatch` sends after it. A refused call is an
   `LStep` that leaves the socket as it was. `LStep.toStep` and
   `Step.toLStep` keep the two lists of steps in step. `Socket.Refines`
   (`Smollet.TCP.Refinement`) relates a socket to a TCB as ADR 0017 maps
   them, the invariants included, and `Spec.seed` gives a related TCB.
   `Spec.follow` and `Spec.followAll` choose the successor to follow,
   proved to choose only what the spec reaches. `Tests/Refinement.lean`
   follows every vector step through the spec: in each set, 822 of the
   835 steps from sockets that keep the invariants are followed and 162
   from sockets a test broke are skipped. The test lists every departure
   it finds, with engine traces from `Socket.new` for those the vectors
   do not reach, and checks each part of the relation against a TCB that
   breaks it. The check found two choices the spec had narrowed and the
   engine does not make, now allowed: RFC 793's RST check, and TIME-WAIT
   restarting on the retransmitted FIN. Three departures are kept as
   relaxations, with engine traces as their necessity witnesses (ADR
   0019, ADR 0020, ADR 0021), three engine bugs were filed (#98, and
   #99 and #100, since fixed), and two are fixed (#102, #103:
   CLOSE and `listen` answer RFC 9293's errors; `LStep.closeError`).
   `bind` is a step only in CLOSED. No simulation proofs yet.

3. Merged: the user calls. The departures they meet were
   settled first: four relaxations (ADR 0022 to ADR 0025), two readings
   (after an RST the unread octets may be kept, and an abandoned
   connection's RST may carry an ACK and a window), and three fixes in
   the engine (#105, #106, #107; `LStep.abortError`). A deleted
   TCB may keep its unread octets, so `Socket.Refines` relates them in
   CLOSED, and it asks two things more: nothing is received before
   ESTABLISHED, and a close is queued only in SYN-RECEIVED. In each set
   833 of the 835 steps are now followed. `Smollet.TCP.Refinement.Calls`
   has a theorem `refines_<call>` for each constructor of `LStep` but
   `process`, `prepare` and `dispatch`, each concluding
   `Socket.Simulates`, and `refines_status` for STATUS, which has no
   labelled step. They rest on `Smollet.Spec.Calls` (the successor of
   each call), `Smollet.TCP.Refinement.Parts` (`refines_iff`, the
   relation's parts as propositions, and `LStep.invariants`) and
   `Smollet.Storage.RingBufferContents` (the queued bytes as a list).

4. Merged: SEGMENT ARRIVES in LISTEN and SYN-SENT. Three
   fixes came first (#119, #120, #123), the second of which made SND.NXT the
   ISS until our SYN goes, in the spec too. `Smollet.TCP.Refinement.ArriveOpen` has
   `refines_process_listen` and `refines_process_synSent`, each concluding
   `Socket.Simulates` for `LStep.process`, on the successors
   `Smollet.Spec.Arrive` computes. `Socket.Refines` asks three things more:
   the origin of an active open in SYN-SENT, RCV.WND of 0 in LISTEN, and
   the window scales offered before the connection is synchronized, which
   slice 5 needs to leave SYN-RECEIVED. Slice 6 has to re-establish the
   last when our SYN goes, which `emitSyn` and `emitSynAck` allow.

5. Merged: SEGMENT ARRIVES in the other states, in two
   PRs. The first is the lemmas for a segment's text, with no change to the engine or the
   spec. `Smollet.Storage.AssemblerCovers` says which offsets the assembler holds
   (`Covers`) and what `addThenRemoveFront` does to them.
   `Smollet.Storage.RingBufferContents` now covers the free space too: what
   `writeUnallocated` puts there, and what `enqueueUnallocated` queues from it.
   `Smollet.TCP.Refinement.Text` puts them together in
   `receive_mem_processText`: the spec's `processText` allows what `receive`
   does. `finInOrder_eq` and `receive_rcvNxt` give RCV.NXT afterwards, for the
   FIN. The second PR is the states themselves, again with no change to the
   engine or the spec. Its first commit adds six step invariants, as the theorem
   is false of sockets that break them, though the engine reaches none:
   `sentFitsQueue`, `queuesMatchState` and `maxSndWndInRange`
   (`Smollet.TCP.Invariants.SentQueue`), and `windowFitsScale`,
   `heldBeforeEdge` and `passiveOpenAcked`
   (`Smollet.TCP.Invariants.HeldData`). `Step.assembler_capacity` says that no
   step changes the assembler's capacity. Its
   second commit has `refines_process_synReceived`, for SYN-RECEIVED and the
   synchronized states, and `refines_process`, for every state, in
   `Smollet.TCP.Refinement.ArriveConnected`. They assume
   `0 < s.assembler.capacity` besides the bound on the transmit buffer. The
   modules under it, in order: `Reply` (the ACKs `process` sends, and `RoomOk`,
   what the window an ACK offers rests on), `Window` (`trimToWindow` against the
   spec's first step), `Ack` (`takeAck` against the fifth), `Taken` (the socket a
   segment leaves, `tcbFrom`, and the text and FIN) and `Dropped` (what
   `checkAck` refuses). `Socket.Linked` is the relation without the invariants,
   which hold between steps but not between a step's phases.

6. Merged: sending and the timers, in two PRs. The first adds two step
   invariants, `closeTimerMatchesState` and `probeTimerMatchesWindow`
   (`Smollet.TCP.Invariants.Timers`), as the theorems are false of sockets that
   break them, though the engine reaches none. It has `refines_prepare`
   (`Smollet.TCP.Refinement.Timers`), for the timers. `prepare_fst_when` says
   what `prepare` does to a socket. Neither the engine nor the spec changes.
   A fix came before it (#177), as the theorem was false of the engine. The
   second PR, again with no change to either, has `refines_dispatch`
   (`Smollet.TCP.Refinement.Dispatch`), and `Socket.refines` and
   `Socket.refines_new` (`Smollet.TCP.Refinement.Simulation`), which are M4's
   headline theorems. Under it are `Smollet.TCP.Refinement.Sent`, what
   `prepare` says of the segment it builds, and `Smollet.Spec.Send`, the
   successors of the spec's `emitAck`. `Socket.refines` takes the two
   hypotheses of `refines_process`.

`Tests/Random.lean` follows made-up traces through the spec, and lists each
departure not settled yet with a repair that explains it. A fix, or a new
relaxation, removes its entry there. Run it at length before beginning a
proof: `SMOLLET_RANDOM=20 lake test`.

A change to the engine or the spec now has to keep `Socket.refines`. When a proof
under it fails, look for a socket that shows the change wrong before changing the
proof. The spec follows all 835 vector steps in each set that start from a socket
that keeps the invariants, and every step of the random traces. No departure is
left to settle: the last was #150, where the spec refused a SYN,ACK sent again
after an ACK with a scaled window.

Update this section when a slice or milestone merges.

## Design

Each decision lives in an ADR in `docs/adr/`. Read the ADR for an area before
changing it, and record a change of direction as a new ADR that supersedes
the old one.

- 0001: scope (TCP over IPv4, and IPv6 since ADR 0012), pure engine with
  an effectful shell, links
- 0002: smoltcp as behavioural reference and oracle, test-vector format
- 0003: what is proved, the axiom policy, sequence numbers
- 0004: the socket API, mirroring `Std.Async.TCP`
- 0005: milestones, toolchain, versioning, workflow
- 0006: recording the oracle inside the crates.io smoltcp crate
- 0007: the `IO.Error` each socket failure raises
- 0008: the shell, a task that owns the interface, and links without
  capacity
- 0009: the socket API's errors and behaviour where 0004 and 0007 are
  silent: errors raised once, the user timeout, `close`, selectors
- 0010: the receive window's right edge, recorded rather than worked out
  as smoltcp does: the first departure from smoltcp; amended to keep the
  furthest edge advertised (#100)
- 0011: text after the peer's FIN, ignored as RFC 9293 asks rather than
  queued as smoltcp does
- 0012 (#42): TCP over IPv6 before M4, after a change that makes
  the core neutral to the address family; ports smoltcp's IPv6 layer for
  an IP medium; a dual-stack socket API, as Lean's own sockets are
- 0013: the RFCs before smoltcp: MUSTs kept, SHOULDs kept unless a reason
  is recorded, smoltcp's choices kept where the RFCs leave them open; a
  fix needs an issue, not an ADR; the vectors list their departures
- 0014 (#35): a close in SYN-RECEIVED waits for the ACK of our SYN
  before sending its FIN, one round trip later than RFC 9293
- 0015 (#73): the link says whether it is a loopback link, and `::1`
  is taken and sent only on one
- 0016 (#80): a client bound to `[::1]` reaches only its own stack, and
  raises `EHOSTUNREACH` for another host, as on macOS
- 0017 (#94): M4's design. RFC 9293 §3.10 as an executable
  relation, the engine's steps labelled, a forward simulation through a
  relation with no ghost state, and named relaxations proved sufficient
  and tested for necessity
- 0018 (#87): no urgent data. URG and the urgent pointer are ignored and
  sent as zero, the bytes delivered in line, and the departure from
  MUST-30 kept for good, as `Std.Async.TCP` has no urgent calls; M4's
  spec leaves urgent data out, so it is no relaxation
- 0019 (#94): SYN-RECEIVED resets an unacceptable ACK before checking
  the sequence number, as §3.5.2 and Linux do; M4's relaxation
  `resetBadAckInSynReceived`; amended to keep dropping a segment outside
  the window with no ACK field unanswered (#170)
- 0020 (#94): text on a SYN,ACK is dropped, and the peer resends it; M4's
  relaxation `synAckTextDropped`
- 0021 (#94): the peer's MSS has a floor of 48, and an MSS of 0 counts as
  absent, as in smoltcp and Linux, against MUST-16; M4's relaxation
  `peerMssFloor`
- 0022 (#94): octets received and not yet read stay readable in CLOSING,
  LAST-ACK and TIME-WAIT, and in CLOSED until a `reset`; M4's relaxation
  `unreadOutlastsClose`
- 0023 (#94): an ABORT, a CLOSE in SYN-SENT and a user timeout send an RST
  where the RFC sends none; M4's relaxation `resetOnAbandon`
- 0024 (#94): `connect` refuses a listening socket, where the RFC turns
  it active; M4's relaxation `activeOpenInListenRefused`
- 0025 (#94): the engine refuses SEND and RECEIVE before ESTABLISHED,
  where the RFC queues them and the socket API waits; M4's relaxation
  `callsRefusedBeforeEstablished`
- 0026 (#98): an ACK after a zero-window probe goes before the probe's
  octet, where the RFC sends it at SND.NXT, as a peer that refused the
  octet takes no other; M4's relaxation `ackBeforeProbe`
- 0027 (#94): the peer's FIN is taken just past the receive window, where
  the RFC refuses it or trims it off, as Linux, FreeBSD and smoltcp do; M4's
  relaxation `finPastWindow`

## Porting from smoltcp

- Port from pristine smoltcp 0.14.0. On the maintainer's machine:
  `git -C ~/Code/smolnet/main show db218b3:native/vendor/smoltcp/src/<path>`;
  elsewhere, the crates.io 0.14.0 source. smolnet's working tree carries
  patches that belong to later milestones.
- Keep smoltcp's behaviour where the RFCs allow it, quirks included, and
  document each quirk at its definition. Where a Lean representation
  differs from smoltcp's but yields the same wire bytes, say so there too.
- The RFCs come before smoltcp (ADR 0013). Where smoltcp breaks a MUST,
  or a SHOULD with no recorded reason, or is plainly wrong, file an issue
  that quotes the RFC and says what smoltcp does, linking the upstream
  report if there is one. Fix it in its own PR: pin the RFC's behaviour
  with a test, list any vector step it changes in the replay's
  departures, and state the wire-visible change in RELEASE.md. It needs
  no ADR unless it keeps a departure from an RFC for good, makes a choice
  the RFCs leave open, or changes the socket API or what a proved
  invariant states, other than only to strengthen it as the issue asks.
  Don't report upstream without asking.
- Where smoltcp panics (`assert!`), the engine stays total, by clamping
  for example, and says so.
- The TCP core is neutral to the address family (ADR 0012): it takes
  `IPAddr`, and looks at the family only where smoltcp does, for the IP
  header's length, the pseudo-header and the bytes `isnFor` hashes. Keep
  family-specific code in `Smollet.Addr`, the wire formats and the
  interface.
- Map Rust's sequence-number operators one to one: `<` to `slt`, `<=` to
  `sle`, `>` to `sgt`, `>=` to `sge`. At exactly 2³¹ apart `sgt a b` and
  `slt b a` disagree, so each operator needs its own function.

## Test vectors

- `Tests/vectors/tcp` (IPv4) and `Tests/vectors/tcp-ipv6` (IPv6) are
  generated: never edit them by hand. Regenerate both with
  `python3 oracle/generate.py`, or one with `ipv4` or `ipv6`, and check with
  `--check`. Changing the recorder or the format follows `oracle/README.md`.
- A suite that reads vectors reads every set in `Vectors.featureSets`, and
  names the set in each check.
- The vectors are smoltcp's behaviour. A step that smollet does differently
  on purpose (ADR 0013) is listed in `Tests/Departures.lean`, with its
  issue, what smollet holds there instead and, if it differs, what it
  sends. The engine replay checks a listed step against its entry, and
  fails an entry whose recorded step the engine now reproduces.
- `Lean.Data.Json` is for `Tests` only. `Smollet` imports core and Std alone
  (ADR 0003).

## Proofs

- Proofs are kernel-checked, using only `propext`, `Quot.sound` and
  `Classical.choice`. `lake build Checks` enforces this for every `Smollet`
  declaration, so `sorry`, `native_decide` and `bv_decide` fail the build.
  Prove bit-level facts through `toNat` with `omega`, `simp` and `decide`.
- List each new headline theorem in `Checks/Axioms.lean` and in the
  README's table.
- Record claims that are not yet proved (runtime-checked invariants, proofs
  in progress) in `PROOF_DEBT.md`, each with its issue.
- Take apart `Id.run do` and `Except` code (`prepare`, `afterSend`,
  `takeAck`, `process`) with Std's `vcgen`
  (`set_option experimental.vcgen true`): apply `Id.of_run_eq_wp`,
  `Except.of_eq_wp` or `Socket.process_of_wp`, then `vcgen [defs]`. Close
  the goals with `simp +zetaDelta only [...]`, using the lemmas in
  `Smollet.TCP.Frame` for the phases left whole; `simp_all` times out on
  goals this large.
- Gotchas:
  - `vcgen` cannot take apart a triple from a function it does not
    unfold, whether by `let (a, b, c) := e`, `←` or `match` ("unexpected
    kernel projection"). Pairs are fine, and so are triples from functions
    passed to `vcgen`; otherwise return a structure.
  - Inside `theorem Step.foo` the `Step` namespace is open, so `reset`,
    `close` and `listen` name its constructors: write `Socket.reset`.
  - `omega` ignores let-bound variables: run `clear_value` first.
  - Unfold a well-founded definition with `rw [f.eq_def]`.
  - State parser lemmas over cons-normal lists (`a :: b :: rest`), which is
    the form `simp` leaves `[a, b] ++ rest` in.
  - `prepare` runs its timers in `runTimers`, which is irreducible so that
    `vcgen [prepare]` leaves it whole: use its frame lemmas
    (`runTimers_rxBuffer` and so on) in the `simp` that closes the goals.
  - An `exact` or `apply` that fails on a `SeqNum.dist` goal can unfold it
    to `UInt32` arithmetic and time out. Over hundreds of `vcgen` goals, try
    lemmas with `with_reducible exact`, and prefer `simp only` to
    `simp_all`, which rewrites every let-bound hypothesis.

## Performance

- Stream buffers are `ByteArray`s updated in place, which needs them to be
  uniquely referenced. Take a socket out of the interface before changing
  it (`Interface.withSlot`), never read it with `socket?` and write it back.
  A copy shows as time per byte growing with buffer capacity. Inside
  `withSlot`, nothing may read the interface the slot was taken from
  while the slot is being changed: that interface still holds the slot,
  so its buffers are shared and copied (#62 nearly did, reading it for
  the slot's wake).
- An object another thread can reach is marked multi-threaded and is never
  updated in place, whatever its reference count (ADR 0008). Keep the
  interface inside the stack's owner task: never put it in a `Std.Mutex`
  or `IO.Ref` that tasks share, and hand callers fresh values, not parts
  of it. `dbgTraceIfShared` reports a multi-threaded object as shared.
- Code that runs for every segment (checksums, IP and TCP headers) should
  not build lists through generic combinators such as `toList` and
  `flatMap`. Write a fixed-size value out field by field, or compute from
  the fields, and prove it equal to the specification (`addrSum_eq`).
  Building IPv6 addresses' bytes this way cost IPv6 9–14% of its
  throughput (#52).
- `Std.Net`'s derived `DecidableEq` compares an address's vector through
  `Array.isEqv` with boxed closures. `Smollet.Addr` swaps in field-wise
  comparisons with `@[csimp]` lemmas (#63), which hold for code compiled
  after it: a module that compares addresses must import `Smollet.Addr`,
  directly or not. Where else a derived or library instance shows up in a
  profile, prove a fast one equal to it and `@[csimp]` it rather than
  changing what the specification says.
- The interface finds an arriving segment's socket by its four-tuple
  (`Interface.connections`, #64), not by a walk of the socket set, and
  egress visits only the sockets due (`Interface.dueSlots`, #62), by the
  wake recorded for each slot (`Interface.wake`). Every write to
  `Interface.sockets` must index and schedule the slot it writes
  (`Interface.noteSlot`), as `withSlot`, `addSocket`, `prune` and
  `connectAt` do; the tests check `indexWellFormed` after each step. A
  wake depends on the addresses and the MTU, so neither may change once
  the interface holds sockets.
- The shell's `IO` code (channels, `IO.Promise`, `partial` loops) passes
  the axioms check, so it lives in `Smollet` with the engine.

## Before committing

`lake build Smollet Tests Checks bench --wfail && lake test` passes. CI
runs the same, plus `leanchecker`, then the benchmark, which reports
without failing the build. For user-visible changes, update `RELEASE.md`
using Keep a Changelog sections.

## Workflow

`main` is protected: work on a feature branch, open a PR, wait for the
`build` check to pass, and merge by rebase. Commit messages follow
Conventional Commits.
