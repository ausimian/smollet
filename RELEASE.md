### Added

- IPv4 packet parsing and emission, mirroring smoltcp 0.14.0, with a proof
  that parsing an emitted packet recovers it.
- ICMPv4 message parsing and emission (echo, destination unreachable and
  time exceeded), mirroring smoltcp 0.14.0, with a proof that parsing an
  emitted message recovers it.
- TCP segment parsing and emission, including the MSS, window scale,
  SACK-permitted, SACK and timestamp options, with a proof that parsing an
  emitted well-formed segment recovers it.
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
  are recorded as vectors.
- Step invariants for the TCP engine, as executable predicates: buffer and
  assembler bounds, send and receive sequence numbers, window scales, the
  peer's MSS, and agreement between the connection state, its endpoints and
  the peer's FIN, plus that every data segment sent is queued data inside
  the peer's window. They are checked around every replayed test step and
  are not yet proved.
