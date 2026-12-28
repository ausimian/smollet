# ADR 0027: a FIN just past the receive window is taken

## Status

Accepted. Keeps a departure from RFC 9293 §3.10.7.4 for good, under ADR
0013, and lists it as M4's relaxation `finPastWindow` (ADR 0017).

## Context

A FIN takes one sequence number, and RFC 9293 counts it in the segment's
length (§3.4). When the peer's data fills our receive window exactly, its FIN
lies at RCV.NXT + RCV.WND, one past the end. §3.10.7.4 does not accept it
there:

- With a zero window, Table 6 accepts no segment that has a length. The RFC
  adds that "special allowance should be made to accept valid ACKs, URGs, and
  RSTs", and does not name the FIN.
- With an open window, the FIN is trimmed off: "trimming off any portions that
  lie outside the window (including SYN and FIN)".

smoltcp 0.14.0 takes this FIN, and so does smollet. smoltcp's
`test_zero_window_fin` gives the reason: "Even though the sequence space for the
FIN itself is outside the window, it is not data, so FIN must be accepted when
window full."

The FIN reaches us in one of three segments:

| The segment | RFC 9293 | smollet |
|---|---|---|
| the FIN alone, at a zero window | refuses the FIN | takes the FIN |
| new text that fills the window, then the FIN | takes the text, trims off the FIN | takes both |
| the same, starting with text we already have | drops the whole segment | takes the new text and the FIN |

In the last row, neither end of the segment lies in the window once the FIN is
counted, so Table 6 refuses it.

Linux 6.12 and FreeBSD 14.2 take the FIN in all three. FreeBSD's
`tcp_do_segment` compares the length of the text alone with the window. Linux's
`tcp_data_queue` takes a segment whole if it reaches RCV.NXT and the window is
open. At a zero window it makes an exception for a FIN with no text: "Some
stacks are known to send bare FIN packets in a loop even if we send RWIN 0 in
our ACK."

## Decision

**Take the peer's FIN when it lies exactly at RCV.NXT + RCV.WND** and all the
text before it has been received.

- **It costs no buffer space.** The window limits what we must store, and a FIN
  is not stored.
- **It saves the peer from waiting.** If we dropped the FIN, the peer would
  have to send it again until our application had read some data and the window
  opened.

The rule goes no further:

- A FIN further past the window has lost some of its text to the trimming, so
  it is not taken (#115).
- A FIN after text we already have is refused at a zero window, as Table 6 asks
  (#112). We answer with an ACK, and the peer then has only its FIN to send.
  Linux drops this segment too.
- A second FIN is ignored wherever it lies (#151).

## Alternatives

- **Drop the FIN, as the RFC has it.** No relaxation would be needed. The peer
  would have to send the FIN again, and we would differ from Linux, FreeBSD
  and smoltcp.
- **Take it only at a zero window.** The other two segments would then behave
  differently from the first, though their FIN lies in the same place.

## Consequences

- Nothing changes on the wire: smollet already took this FIN.
- RCV.NXT is one past the furthest edge we advertised, until our next ACK goes.
  The receive window is empty until then. smoltcp misreads it as open, which is
  fixed here (#153).
- M4's spec has the relaxation `finPastWindow`, which `Spec.kept` holds. Three
  engine traces witness it, one for each segment above.
- `Socket.Refines` used to ask that RCV.NXT not be past the edge, so no TCB was
  related to the socket after such a FIN. That condition is gone, and RCV.WND
  is 0 in this case. The invariant `receiveSequence` still bounds how far
  RCV.NXT may pass the edge: by one, and only for the peer's FIN.
- In each vector set the spec now follows all 835 steps that start from a socket
  that keeps the invariants. It had rejected one, in `test_zero_window_fin`.
