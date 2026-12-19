# ADR 0011: text after the peer's FIN is ignored

## Status

Accepted. Departs from smoltcp 0.14.0, which ADR 0002 makes the
behavioural reference, where its behaviour is wrong: the second such
departure, after ADR 0010. ADR 0002 stands everywhere else.

## Context

The peer's FIN ends its stream: no byte follows it. RFC 9293's seventh
step, processing the segment text, says as much for the states after the
FIN (CLOSE-WAIT, CLOSING, LAST-ACK and TIME-WAIT): "This should not occur,
since a FIN has been received from the remote side. Ignore the segment
text."

smoltcp does not. A segment in the receive window after the FIN has its
payload written to the receive buffer and queued, as if the stream went
on:

- **After a FIN inside the window**, data at the sequence number after the
  FIN is queued behind it, and the reader is given bytes from past the end
  of the peer's stream.
- **After a FIN at the window's right edge**, RCV.NXT is one past the edge:
  the FIN takes a sequence number the window did not offer. The window test
  then compares a start that is past its end, and with wrapping comparisons
  a segment about 2³¹ on passes it. Its bytes are recorded by the assembler
  at an offset of about 2³¹, where the buffer has no room for them: smoltcp
  fails `len_written == payload_len` in debug builds, and in release builds
  the assembler records bytes that were never written.

The second breaks `assemblerFitsWindow` (#9), which milestone 3 proves:
from a socket satisfying every invariant, one segment leaves the assembler
holding data past the buffer's free space.

## Decision

**Ignore the text once the peer's FIN is received.** `trimToWindow` keeps
no payload from a segment when `rxFinReceived` is set, which
`finMatchesState` makes exactly CLOSE-WAIT, CLOSING, LAST-ACK and
TIME-WAIT, and CLOSED reached from them. Everything else about the segment
is processed as before: the window test and its replies, the ACK, a FIN,
and an RST.

A segment carrying both data and the FIN keeps its data: the flag is read
before the segment's own FIN is taken.

The window test is left as smoltcp has it. After a FIN at the edge, an
empty segment at RCV.NXT is still answered with a challenge ACK until our
next ACK moves the edge. That is harmless, and changing it would make a
further departure.

## Consequences

- No byte past the end of the peer's stream is ever queued or recorded, so
  `assemblerFitsWindow` can be proved. RCV.NXT passes the edge only by the
  peer's FIN (`receiveSequence`), and no data is accepted after it.
- Data the peer sends after its FIN draws no ACK of its own, as it is
  ignored rather than received.
- **The replays are unchanged.** No vector sends data after the peer's FIN,
  so all 242 sockets still replay exactly. `Tests/Invariants.lean` pins both
  cases (`textAfterFin`).
- Whether to report the window test upstream is a separate decision.
