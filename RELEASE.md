### Added

- IPv4 packet parsing and emission, mirroring smoltcp 0.14.0, with a proof
  that parsing an emitted packet recovers it.
- IPv6 packet parsing and emission (`Smollet.Wire.Ipv6Repr`), mirroring
  smoltcp 0.14.0, with proofs that parsing an emitted packet recovers it
  and that the payload a parse returns is at most 65,535 bytes. As in
  smoltcp, the traffic class and flow label are not kept and are emitted
  as 0, bytes past the payload length are ignored, and the next header is
  kept whatever its number.
- ICMPv6 message parsing and emission (echo, and the destination
  unreachable, packet too big, time exceeded and parameter problem
  errors), mirroring smoltcp 0.14.0, with a proof that parsing an emitted
  message recovers it. An error quotes at most what fits IPv6's minimum
  MTU of 1280 bytes.
- IPv6 hop-by-hop headers and their options (Pad1, PadN, router alert and
  unknown options), mirroring smoltcp 0.14.0, with a proof that parsing an
  emitted header's options recovers them. As in smoltcp, only the first
  four options are kept.
- ICMPv4 message parsing and emission (echo, destination unreachable and
  time exceeded), mirroring smoltcp 0.14.0, with a proof that parsing an
  emitted message recovers it.
- TCP segment parsing and emission, including the MSS, window scale,
  SACK-permitted, SACK and timestamp options, with a proof that parsing an
  emitted well-formed segment recovers it. The checksum's pseudo-header is
  IPv4's or IPv6's, as the addresses' family gives it.
- The Internet checksum, with proofs that the executable loop computes the
  specified sum and that a filled checksum verifies.
- TCP sequence numbers with wrapping comparison, and lemmas for reasoning
  about them within 2³¹.
- The building blocks of the TCP engine, ported from smoltcp 0.14.0 with
  its unit tests: the byte ring buffer and out-of-order assembler, the
  RFC 6298 round-trip time estimator, the socket timer, and Reno congestion
  control.
- The TCP socket state machine, ported from smoltcp 0.14.0 as a pure
  engine: connection setup and teardown, segment acceptance, retransmission,
  fast retransmit, zero-window probes, keep-alives, delayed and challenge
  ACKs, SACK, window scaling and timestamps. It matches smoltcp segment for
  segment and field for field on the 191 of smoltcp's 195 socket tests that
  are recorded as vectors, recorded once over IPv4 and once over IPv6,
  except where it departs from smoltcp to follow the RFCs (see Fixed). A
  connection with no local address chooses one as smoltcp does for IPv4,
  and for IPv6 by RFC 6724's rules 1, 2 and 8 (see Fixed); with no
  address to choose, `connect` fails.
- Step invariants for the TCP engine, as executable predicates: buffer and
  assembler bounds, the advertised window fitting the receive buffer, send
  and receive sequence numbers, window scales, the peer's MSS, and agreement between the connection state, its endpoints and
  the peer's FIN, plus that every data segment sent is queued data inside
  the peer's window. They are checked around every replayed test step.
- Proofs that all ten step invariants hold after every engine step:
  both buffers stay well formed, the out-of-order assembler stays within
  its capacity with a hole before each run of data, both window scales stay
  within RFC 7323's 14, the peer's
  MSS stays at least 48, a listening socket has an endpoint and no peer
  while a connection has a peer, the peer's FIN is received in exactly
  the states after it, and RCV.NXT stays between the last ACK sent and the
  furthest right edge of the window advertised (with window scales within 14,
  and the peer's FIN received in exactly the states after it), and SND.NXT
  stays at or after SND.UNA with no more in flight than the queued data
  and the SYN and FIN the state allows (for transmit buffers of at most
  2³⁰ bytes, while both buffers are well formed), and the window last
  advertised, and the out-of-order data held, fit the receive buffer's
  free space (with window scales within 14, the peer's FIN received in
  exactly the states after it, and RCV.NXT between the last ACK sent and
  the edge).
- RFC 9293's event processing (§3.10) as an executable relation
  (`Smollet.Spec`), the specification milestone M4's refinement is to be
  proved against: the user calls with the results the RFC gives them,
  SEGMENT ARRIVES in every state, the segments a connection may send, and
  the timeouts, with RFC 5961's challenge ACKs, RFC 7323's window scaling
  and RFC 1122's corrections. Where the RFC leaves a choice open, it
  allows every choice but a few it narrows, which its documentation
  lists. Each departure smollet keeps is a relaxation that can be
  enabled or not: a close in SYN-RECEIVED waits for the ACK of our SYN
  (ADR 0014), SYN-RECEIVED resets an unacceptable ACK before checking the
  sequence number (ADR 0019), text on a SYN,ACK is dropped (ADR 0020),
  the peer's MSS has a floor of 48 (ADR 0021), unread octets can still be
  read once both sides have closed or the connection is gone (ADR 0022),
  abandoning a connection always sends an RST (ADR 0023), an active OPEN
  in LISTEN is refused (ADR 0024), and so are SEND and RECEIVE before
  ESTABLISHED (ADR 0025). Urgent data is left out (ADR 0018).
- The engine's steps labelled with the RFC 9293 events they show
  (`Socket.LStep`), a relation between sockets and the spec's TCBs
  (`Socket.Refines`), and a check that follows every step of both vector
  sets through the spec.
- A proof that the user calls refine the spec
  (`Smollet.TCP.Refinement.Calls`): from a socket related to a TCB, what
  OPEN, SEND, RECEIVE, CLOSE, ABORT and the setters do and answer is what
  the spec, with the departures smollet keeps, allows (for transmit
  buffers of at most 2³⁰ bytes).
- A proof that what the engine does with a segment in LISTEN and SYN-SENT
  refines the spec in the same way (`Smollet.TCP.Refinement.ArriveOpen`).
- A proof that every step of the TCP engine refines RFC 9293's event
  processing, with the departures smollet keeps (`Socket.refines`): the user
  calls, a segment's arrival in every state, the timers and what is sent.
  `Socket.refines_new` says that a new socket is where the spec starts. The
  proof is for transmit buffers of at most 2³⁰ bytes, which `Stack.new`
  enforces, and says that what is sent is allowed, not that it is sent.
- A proof that every data segment the engine sends is the queued data at
  its sequence number, inside the peer's window but for zero-window probes
  and what fast retransmissions send again (for transmit buffers of at most
  2³⁰ bytes, while both buffers are well formed).
- The TCP engine takes `Std.Net.IPAddr` addresses of either family, as
  smoltcp's takes `IpAddress`: a connection's endpoints, a listener's
  endpoint, and the interface's addresses (`Cidr`, whose prefix length must
  fit its family). The MSS, the checksum and the initial sequence number
  follow the family, and a connection's two endpoints must share one.
- The interface, ported from smoltcp 0.14.0 for IPv4, IPv6 and TCP over
  an IP link: arriving packets are checked and demultiplexed to their
  connections, answered with an RST when no socket takes them, and echo
  requests are answered; sockets send through it, and it says when it
  next has work. Over IPv6 it processes a hop-by-hop header's options as
  their types say, answers a next header other than ICMPv6 and TCP with a
  parameter problem unless the packet was sent to a multicast group,
  ignores neighbour discovery and MLD, and sends
  segments with a hop limit of 64 and a flow label of 0. As in smoltcp, it
  drops IPv6 packets longer than the MTU, since it does not fragment them.
- Listeners with a backlog: each SYN a listener accepts gets a fresh
  connection, and SYNs beyond the backlog are dropped silently.
- Initial sequence numbers from RFC 6528's generator, keyed with
  SipHash-2-4, and ephemeral local ports for connections that do not
  choose one.
- Links: how a stack sends IP packets, with a loopback link and an
  in-memory link pair that can drop, duplicate and reorder packets at
  random from a seed. A link says whether it is a loopback link
  (`Link.isLoopback`): the library's loopback link is, and a link of your
  own that delivers a stack's packets back to it should say so.
- The stack: a task per stack that owns the interface, takes arriving
  packets and calls, sends through its link, runs the TCP timers, and
  holds a call that cannot finish yet until the socket or listener it
  waits on changes.
- The socket API: `Smollet.TCP.Socket.Server` and `Client`, with the
  functions and signatures of Lean's `Std.Async.TCP.Socket`, selectors
  included, and `AsyncRead` and `AsyncWrite` for clients. A socket is made
  on a stack with `mk stack`; everything else ports unchanged.
- The socket API takes IPv4 and IPv6 socket addresses and is dual-stack,
  as Lean's own sockets are. A server on `[::]` takes both families and
  names its IPv4 peers IPv4-mapped (`[::ffff:a.b.c.d]`); one on `0.0.0.0`,
  or listening unbound, takes IPv4 alone. A client connecting to
  `[::ffff:a.b.c.d]` makes an IPv4 connection. Servers whose addresses
  overlap on one port conflict, as on Linux, and a socket that connects
  across families raises `EAFNOSUPPORT`, as on macOS.
- Socket failures raise the `IO.Error` Lean's own sockets raise, with the
  host's errno in `osCode`: a reset, a refused connection, a timeout, an
  address in use, a closed socket, a host a bound address cannot reach,
  and so on.
- `Stack.Config` sets the buffer sizes of the socket API's connections, each
  at most 1 GiB, and an optional user timeout, after which a connection
  whose peer is silent fails with a timeout. Its addresses may be of
  either family; `::1` and addresses in `127.0.0.0/8` are refused unless
  the link is a loopback link.
- A throughput benchmark, `lake exe bench`, that moves data between two
  stacks over the in-memory link pair with buffers from 64 KiB to 4 MiB,
  over IPv4 and over IPv6.
- An example, `examples/tun`, that runs a stack on a macOS utun or Linux
  TUN device. It talks TCP with the kernel's own stack over IPv4 and IPv6,
  as an echo server or as a client, and is tested against Linux's stack
  over both in CI.

### Fixed

- A socket with a scaled window no longer accepts data past its receive
  buffer's free space after its SYN or SYN|ACK, which smoltcp 0.14.0 does,
  then panicking or delivering bytes it never received: a SYN's window is
  read unscaled, as the peer reads it. A listener with a buffer of about
  128 KiB or more announces its full window with one ACK once the handshake
  completes, where smoltcp leaves the peer at 65,535 bytes until it next
  ACKs.
- After a SYN|ACK in SYN-SENT, the receive window now starts after the
  peer's SYN. smoltcp 0.14.0 measures it from the SYN itself, which puts
  RCV.NXT past the window's edge when our SYN advertised a zero window or
  had not yet gone, and can then panic.
- Text that arrives after the peer's FIN is ignored, as RFC 9293 asks.
  smoltcp 0.14.0 queues it, giving the reader bytes from past the end of
  the peer's stream. After a FIN at the edge of the receive window it also
  accepts a segment about 2³¹ further on, recording bytes that were never
  written, and can then panic.
- Closing a connection in SYN-RECEIVED now sends a FIN. The socket stays in
  SYN-RECEIVED, sending and resending its SYN|ACK, until the peer
  acknowledges it, then sends its FIN after the SYN and moves to
  FIN-WAIT-1, or to LAST-ACK if the peer's FIN came first. smoltcp 0.14.0
  moves to FIN-WAIT-1 at once and loses track of the SYN: a SYN|ACK not yet
  sent, or lost, is replaced by a FIN at the initial sequence number, and
  the peer's ACK of the SYN is taken for the ACK of the FIN, so no FIN is
  ever sent. RFC 9293 sends the FIN at once; smollet sends it one round
  trip later (ADR 0014). An RST after the close closes the socket rather than
  returning it to LISTEN. Through the socket API, this is a client shut
  down during a simultaneous open: sending then fails at once, as after
  any shutdown, and an RST before the handshake completes fails it with
  ECONNREFUSED, as in any other handshake, rather than ECONNRESET.
- A socket with a receive buffer of exactly 1 GiB (2³⁰ bytes) now offers
  window scale 14 in its SYN or SYN|ACK, RFC 7323's limit, where smoltcp
  0.14.0 offers 15. Peers read 15 as 14, so they took its window for half
  what it was. It now advertises at most 16 KiB less than its buffer's
  free space. Smaller buffers are unchanged.
- An ACK for data queued but not yet sent is refused, as RFC 9293 asks:
  the socket answers with an ACK and keeps the data. smoltcp 0.14.0 takes
  an ACK for anything queued, sent or not, so such an ACK dropped the
  data from the send buffer as delivered, and it was never sent. An ACK
  for data sent before a retransmission timeout, or for a zero-window
  probe's byte, is still taken.
- The peer's window is taken only from a segment no older than the one it
  was last taken from, as RFC 9293 asks (SND.WL1 and SND.WL2). smoltcp
  0.14.0 takes it from every acceptable segment, so a segment delivered
  late could replace a newer window: a larger one sent data the peer had
  no room for, and a zero one stalled sending until a zero-window probe.
  The segment that completes the handshake in SYN-RECEIVED always gives its
  window, as RFC 9293 asks there.
- When the peer shrinks its window to zero with data in flight, and the
  retransmission timer then runs out, the window is probed, as RFC 9293
  requires (MUST-35). smoltcp 0.14.0 sends nothing more until a segment
  arrives or more data is queued, so if the peer's window update is lost
  the connection hangs. With keep-alive on it sends keep-alives with data
  outstanding, which RFC 9293 forbids (MUST-26); those no longer go here.
- When an ACK takes part of the data in flight and closes the peer's
  window, the rest is still sent again if it is lost: when the
  retransmission timer runs out, or as zero-window probes if the window is
  still closed. smoltcp 0.14.0 gives up the retransmission timer there, so
  the lost data did not go again, even once the window opened, until more
  data was sent or duplicate ACKs came. With keep-alive on, keep-alives
  went instead, with data outstanding (MUST-26).
- Our FIN is sent for the first time only inside the peer's window, or
  alone as a zero-window probe, as RFC 9293 and RFC 7323 ask. When the last
  data fills the window, the FIN waits for the peer to open it. smoltcp
  0.14.0 sends the FIN whatever the window, so a peer that keeps to its
  window drops it, and with a zero window it sends the FIN with the probe's
  byte. The last data before a FIN held back carries PSH.
- After a retransmission timeout, an ACK sent on its own goes at the next new
  sequence number, as RFC 9293 asks. smoltcp 0.14.0 sends it at the start of
  the data being sent again, so a peer that already had that data dropped the
  ACK, with the acknowledgement and window it carried. After a zero-window
  probe it still goes before the probe's byte, since a peer that refused the
  byte accepts nothing else (ADR 0026).
- A SYN that arrives on an established or closing connection is answered with
  an ACK, at most one a second, as RFC 9293 requires. A peer that restarted
  and connects again from the same port resets the old connection with its
  answer, and its next SYN can then connect. smoltcp 0.14.0 drops a SYN
  with no ACK without an answer, so the peer could not connect until the old
  connection ended.
- During the handshake of a connection opened by a listener, a new SYN from
  the peer inside the receive window ends that handshake and returns to
  LISTEN, as RFC 9293 asks, so the peer's next SYN can connect. Any other SYN
  during a handshake, such as the peer's own sent again, is answered with an
  ACK, at most one a second, unless our SYN|ACK is about to answer it.
  smoltcp 0.14.0 drops a SYN in the window, and any with no ACK, without an
  answer.
- Our FIN is sent again after three duplicate ACKs when nothing else is in
  flight, as data is. smoltcp 0.14.0 sends nothing then and turns its
  retransmission timer off, so if the FIN was lost, the socket stayed in
  FIN-WAIT-1 or CLOSING until a user timeout, if one was set.
- After the peer's FIN, a segment with another FIN has its ACK and window
  taken, as RFC 9293 asks, and the FIN ignored. smoltcp 0.14.0 drops the
  whole segment. A peer has only one FIN to send, so this matters only with
  a faulty one.
- After a FIN that arrives when the receive window is full, the peer's next
  ACK is taken, with its window. smoltcp 0.14.0 drops it and answers with an
  ACK, until it has acknowledged the FIN. It also accepts a segment with a
  sequence number about 2³¹ too high.
- A FIN from the peer is not counted as a duplicate ACK, as RFC 5681 asks.
  smoltcp 0.14.0 counts one with no data, so two duplicate ACKs and a FIN
  sent data again, and shrank the congestion window, with no sign of a loss.
- Text, a window update or a FIN between duplicate ACKs no longer puts off a
  fast retransmission: only an ACK of new data starts the count of three
  again, as RFC 5681 asks. smoltcp 0.14.0 starts it again on any segment
  that is not a duplicate, so when both ends were sending, lost data could
  wait for the retransmission timer.
- Out-of-order data that smollet has no room to track is answered at once with
  a duplicate ACK, as RFC 5681 asks. A connection tracks four separate ranges,
  and drops data that would need a fifth. smoltcp 0.14.0 drops it without an
  answer, which can slow the peer's recovery from a loss.
- A FIN with no data that arrives while data before it is missing is answered
  at once with a duplicate ACK, as RFC 5681 asks. smoltcp 0.14.0 ignores it
  without an answer, so when the end of a stream was lost, the peer could have
  one duplicate ACK too few to send it again before its retransmission timer
  ran out.
- The peer's FIN sent again is answered with an ACK every time, as RFC 9293
  asks. smoltcp 0.14.0 answers a FIN with no data at most once a second, on a
  timer it shares with other replies, so a peer whose first ACK was lost could
  have to wait for another timeout. Keep-alives and other empty segments are
  still answered at most once a second.
- A fast retransmission that is due but cannot be sent yet is sent later. This
  happens when `Interface.egress` is called with a limit on packets and reaches
  it. smoltcp 0.14.0 forgets the retransmission, so the lost data or FIN was
  never sent again. With keep-alives on, it then sent them with data
  outstanding, which RFC 9293 forbids. A `Stack` sets no such limit, so its
  connections were not affected.
- A fast retransmission sends no new data past the peer's window, as RFC
  7323 requires. smoltcp 0.14.0 sends up to an MSS of whatever is queued, so
  when less than that was in flight, three duplicate ACKs sent data the peer
  had no room for. What was sent before still goes again whatever the
  window.
- In LAST-ACK an ACK of nothing new is taken as in any other state, as RFC
  9293 asks: its window is used, and it counts as a duplicate. smoltcp
  0.14.0 only answers it, so when a peer with a full buffer opened its
  window, data still queued before our FIN waited for a zero-window probe,
  about a second; a smaller window was ignored and could be sent past; and
  data or a FIN that was lost went again only when the retransmission
  timer ran out. The ACK is still answered.
- A segment whose ACK is older than one already taken keeps its data: the
  ACK is ignored and the data received, as RFC 9293 asks. smoltcp 0.14.0
  drops the segment, so when both ends were sending and segments were
  reordered, the peer had to send the data again. An ACK older by more
  than the largest window the peer has offered is refused, and answered
  with an ACK (RFC 5961).
- The window offered by a zero-window probe or a keep-alive is honoured, as
  RFC 7323 requires. smoltcp 0.14.0 forgets it, so when the application had
  read data since the last ACK, it refuses the end of what the peer then
  sends. When an ACK or a window update is owed as either falls due, it now
  goes first, on its own: the probe follows at once, and the keep-alive
  after another interval. smoltcp sends it second.
- Data that an earlier ACK allowed is accepted, as RFC 7323 requires, when
  a later ACK's window ends a few bytes sooner. A scaled window is rounded
  down, so with a receive buffer of 64 KiB or more smoltcp 0.14.0 can
  refuse the last bytes of the window it offered.
- The peer's FIN is taken only once all the text before it is received, as
  RFC 9293 asks. When a segment's text ran past the receive window, smoltcp
  0.14.0 cut the text and still took the FIN, so the reader was given a
  short stream and then its end, with no error. The FIN now waits for the
  peer to send the rest.
- A FIN sent again with text already received is taken, as RFC 9293 asks.
  smoltcp 0.14.0 ignores it and answers with an ACK, so a peer that resent
  its last data together with its FIN had to send the FIN once more before
  the connection saw the close. With a zero receive window such a segment
  is still answered with an ACK, and the FIN is taken when it comes alone.
- An RST is taken or dropped by its sequence number alone, as RFC 9293
  asks, whatever text it carries. smoltcp 0.14.0 goes by where the text
  lies. It drops an RST with text when the receive window is zero, so the
  connection stays open, and accepts one from before the window if its text
  reaches in, so a connection could be reset by a segment that must be
  dropped. After a FIN that lies just past the window it also drops the
  RST that comes next, until it has acknowledged the FIN.
- An ACK of our SYN that arrives before the SYN has been sent is answered
  with an RST, as RFC 9293 asks. smoltcp 0.14.0 accepts it, which only a
  peer that guessed our initial sequence number could send. A connection
  being accepted then refused the peer's data, and one being opened never
  sent its SYN.
- While a connection is being opened, a segment that acknowledges something
  we have not sent is answered with an RST even if it carries PSH or FIN, as
  RFC 9293 asks, so a peer that still holds an old connection on the same
  ports learns that it is gone. smoltcp 0.14.0 drops such a segment without
  an answer.
- The TCP engine takes a peer's MSS as 536 when its SYN has no MSS option,
  as RFC 9293 requires, even on a listening socket that an RST returned to
  LISTEN. smoltcp 0.14.0 keeps the MSS of the peer that sent the RST, so
  segments to the next peer could be larger than it accepts. The stack
  drops such a socket, so only direct users of the engine saw this.
- The TCP engine answers a CLOSE that changes nothing with RFC 9293's
  error (`Socket.closeErrorCheck`): "connection does not exist" in
  CLOSED, and "connection closing" in CLOSING, LAST-ACK and TIME-WAIT.
  smoltcp 0.14.0's `close` answers nothing. The socket API is unchanged:
  its `shutdown` and `close` already answer by the connection's state.
- The TCP engine refuses to listen on a socket that is already listening
  (`invalid_state`), as it refuses any other open socket. smoltcp 0.14.0's
  `listen` succeeds again on the same endpoint. The socket API is
  unchanged: listening on a listening server still changes its backlog.
- The TCP engine answers an ABORT in CLOSED with RFC 9293's error
  (`Socket.abortErrorCheck`), "connection does not exist". smoltcp
  0.14.0's `abort` answers nothing. The socket API is unchanged.
- The TCP engine refuses to listen or connect on a socket in TIME-WAIT
  (`invalid_state`), whose connection still exists, as RFC 9293 asks.
  smoltcp 0.14.0 forgets the connection and starts afresh, which cuts
  TIME-WAIT short. The socket API is unchanged: it already refused.
- The RST that ends an aborted or timed-out connection goes at SND.NXT, as
  RFC 9293 asks, whatever has been retransmitted. smoltcp 0.14.0 sends it
  where sending would resume, which a retransmission timeout rewinds to
  the first unacknowledged byte, so a peer that had received more dropped
  the RST and kept its end of the connection open.
- A connection closed actively stays in TIME-WAIT for 2×MSL, 4 minutes, as
  RFC 9293 requires (MUST-13), rather than smoltcp 0.14.0's 10 s. A segment
  from the peer that restarts TIME-WAIT restarts the full 4 minutes. A
  socket in TIME-WAIT holds its slot and its four-tuple for that long, so a
  stack that opens many connections to one peer in a row uses up ephemeral
  ports sooner.
- The interface takes an IPv6 destination for the solicited-node group of
  one of its addresses only if it is that group, as RFC 4291 forms it from
  the address's low-order 24 bits. smoltcp 0.14.0 compares only the last
  16 bits, so it took any destination with the same last 16 bits as one of
  its addresses, unicast included, for its own: with `fe80::1`, an echo
  request to `2001:db8::1` was answered from `2001:db8::1`, a SYN to it
  drew an RST or reached a listener, and an unknown next header drew a
  parameter problem. Such packets are now dropped, as is a packet to a
  solicited-node group that matches one of its addresses in the last 16
  bits but not in the 8 before them.
- The interface's ICMPv6 errors follow RFC 4443 and RFC 8200 where
  smoltcp 0.14.0's do not:
  - A parameter problem points at the octet in error: an unrecognised
    hop-by-hop option's type, or the next header field that named an
    unrecognised next header, byte 6 of the IPv6 header or byte 40 of a
    hop-by-hop header. smoltcp pointed every one at byte 40.
  - A parameter problem for an unrecognised next header after a
    hop-by-hop header quotes the packet from its start, hop-by-hop header
    included. smoltcp quoted the IPv6 header, then what followed the
    hop-by-hop header.
  - A packet with an unrecognised next header, UDP among them, sent to a
    multicast group such as `ff02::1` is dropped without an error.
    smoltcp answered it with a parameter problem.
  - An error answering a packet for another host, which a hop-by-hop
    option can draw, comes from one of the interface's own addresses,
    chosen as for any packet to the sender. smoltcp sent it from the other
    host's address.
- `::1` stays off any link but a loopback link, as RFC 4291 asks. On any
  other link the interface drops an IPv6 packet from or to `::1`, and
  sends none. On a loopback link it takes a packet to `::1` only if it
  holds `::1` and the packet comes from one of its own addresses. smoltcp
  0.14.0 took a packet to `::1` from anywhere, so a packet from the link to
  `::1` was answered from `::1` (an echo reply, or a parameter problem for
  an unknown next header), and a SYN to it drew an RST or reached a
  listener on any address. It also answered a packet from `::1`, to `::1`:
  an echo request drew a reply, and a SYN an RST or a connection, whose
  segments went onto the link. Those packets are now dropped. A stack whose
  IPv6 traffic loops back to itself over `::1` must be on a loopback link
  and hold `::1`, as one over `127.0.0.1` holds `127.0.0.1`.
- `127.0.0.0/8` stays off any link but a loopback link, as RFC 1122 asks
  ("MUST NOT appear outside a host"). On any other link the interface
  drops an IPv4 packet from or to 127/8, before anything answers it, and
  sends none, and `Stack.new` refuses an address in 127/8. smoltcp 0.14.0
  took a packet to `127.0.0.1` from any host on the link, and answered one
  from `127.0.0.2` onto the link: an echo reply, a protocol unreachable,
  or a TCP segment. On a loopback link nothing changes.
- IPv6 source addresses are chosen as RFC 6724 asks, where smoltcp 0.14.0
  departs from it, and `::1` is never chosen for another host, as RFC 4291
  asks:
  - The rules are applied in order, each only between addresses the rules
    before it left tied: a longer common prefix (rule 8) no longer
    overrides a better scope (rule 2), and of two scopes the smaller is
    preferred when it is at least the destination's.
  - Scopes are RFC 6724's: `::1` and all of `fe80::/10` are link-local, a
    multicast address's scope is its scope field, and every other unicast
    address is global. smoltcp gave `::1`, scope fields it does not name
    and unusual unicast addresses an unknown scope that outranked global.
  - `::1` is a source for `::1` alone, and only for a stack that holds
    it. smoltcp chose it for `::1` whatever the stack held; for another
    host when it came first among the stack's addresses, or shared a
    longer prefix with the destination, sending from it onto the link;
    and for every destination when there was no other IPv6 address.
  - A link-local destination may take a source of wider scope when there
    is no link-local address, as RFC 6724 allows. smoltcp then kept the
    stack's first address, even one that could not be a source.
  - With no address to choose, a connection fails: `connect` on the
    interface gives `unaddressable`, and the socket API raises
    `ENETUNREACH`, as for a stack with no IPv6 address. A stack whose only
    IPv6 address is `::1` reaches `[::1]` alone, and one without `::1`
    does not reach it. smoltcp started the connection from `::1`, and it
    failed with `ENOTCONN` or the SYN never arrived.
- A connection whose IPv6 local address is given is refused at once when
  that address could not be its source, as RFC 6724 asks (ADR 0016). One
  bound to `::1` reaches only `::1` and the stack's own addresses: for
  another host the socket API raises `EHOSTUNREACH`, as Lean's own
  sockets do on macOS, and `connect` on the interface gives
  `hostUnreachable`. A connection to `::1` needs the stack to hold `::1`,
  whatever its local address, or raises `ENETUNREACH`. smoltcp 0.14.0
  started from the given address whatever the destination, so such a
  connection sent from `::1`, or to a `::1` the stack did not hold, and
  never completed.
- An interface with no IPv6 address no longer answers IPv6 packets from
  `::1`. smoltcp 0.14.0 answered an echo request to `ff02::1`, and sent a
  hop-by-hop option's parameter problem, from `::1` onto the link; these
  now draw nothing.
