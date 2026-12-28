# ADR 0010: the receive window's right edge is recorded, not worked out

## Status

Accepted. Departs from smoltcp 0.14.0, which ADR 0002 makes the
behavioural reference, where its behaviour is wrong: the first such
departure. ADR 0002 stands everywhere else.

Amended 2026-12-22 (#100): the edge recorded is the furthest advertised on
the connection, not the last ACK's. See "The furthest edge" below.

Amended 2026-12-28 (#116): the ACKs of zero-window probes and keep-alives
set the edge too, and an ACK or window update owed goes before either. See
"Probes and keep-alives" below.

## Context

The receive window runs from RCV.NXT to the right edge last advertised:
the ACK number sent plus the window, as the peer reads it. smoltcp does not
record that edge. It keeps the ACK number and the window as they went on
the wire (`remote_last_ack`, `remote_last_win`) and works the edge out
when it needs it, as `remote_last_ack + (remote_last_win <<
remote_win_shift)`. That is right for every segment but a SYN:

- **A SYN's window goes unscaled** (RFC 7323), but the formula scales it.
  Until its next ACK, a socket with window scale `n` accepts data up to
  `2ⁿ` times past its buffer's free space, and then panics or delivers
  bytes it never received (#6, smoltcp-rs/smoltcp#1227).
- **After a SYN|ACK in SYN-SENT** smoltcp records the peer's SYN as the
  last ACK sent, so that an ACK is owed, and the formula measures our SYN's
  window from there, one short of RCV.NXT. When that window is zero
  (a zero-capacity receive buffer, or a SYN|ACK that arrives before our SYN
  has gone), RCV.NXT is past the edge, and `last_scaled_window`'s
  subtraction panics if `poll_at` runs before the ACK goes (#34).

Both break step invariants that milestone 3 proves: `advertisedFitsBuffer`
and with it `assemblerFitsWindow` (#9), and `receiveSequence` (#11).
smollet clamped where smoltcp asserted, so its engine never panicked, but
it delivered the same stale bytes, and the invariants were false of it.

## Decision

**Record the edge.** The socket keeps the right edge last advertised
(`Socket.advertisedEdge`), set wherever smoltcp sets `remote_last_ack` to
an ACK sent:

- an ACK, scaled: the ACK number plus the window shifted by our scale, the
  edge smoltcp works out;
- a SYN|ACK, unscaled: the ACK number plus the window as sent;
- after a SYN|ACK in SYN-SENT: the byte after the peer's SYN plus the
  window our SYN carried, or 0 if it has not gone.

A listener that takes a SYN forgets the last ACK sent, as nothing has been
advertised to the new peer. smoltcp keeps it: an RST in SYN-RECEIVED
returns a socket to LISTEN with the ACK it sent the last peer, and the
next connection's window is measured from it. A SYN|ACK is owed then, so
smoltcp does not reach `last_scaled_window`, but a peer that guessed our
ISN would have its data checked against the old connection's window.

The receive window (`Socket.receiveWindow`) and `lastScaledWindow` measure
from it. `remote_last_ack` and `remote_last_win` keep smoltcp's values, so
when an ACK is owed and what the replays compare are unchanged.

**Announce window updates only once synchronized.** smoltcp's
`window_to_update` also asks in SYN-SENT and SYN-RECEIVED, where the only
segment to send is a SYN, whose window is unscaled and so at most 65535.
With the edge recorded, a buffer large enough to need scaling would always
have a window to announce after its SYN|ACK, and would send the SYN|ACK again
at every poll. With smoltcp's own edge the question answers false in those
states but in a simultaneous open with a receive buffer of one or two
bytes, so the change costs next to nothing.

**What changes on the wire.** Besides refusing data past the free space,
one segment: a passive open with a buffer large enough that its scaled
window is at least twice the 65,535 bytes its SYN|ACK carried (a window
scale of 2, about 128 KiB, or more) sends one window update once the
handshake completes. smoltcp, reading its SYN|ACK's window as scaled,
believes the peer already knows the larger window, and the peer stays at
65,535 bytes until smoltcp next ACKs.

**The replays are unchanged.** No vector reaches a state where the two
edges differ in what is accepted or sent, so all 242 sockets still replay
exactly. The tests that pinned smoltcp's behaviour now pin the fix, the
window update included (`Tests/Invariants.lean`).

**The furthest edge (#100).** A scaled window rounds down, so an ACK
sent after data arrives can put the edge up to `2ⁿ − 1` bytes before the
one before it. Recording the last ACK's edge, as smoltcp works it out,
refused those bytes, though an earlier ACK allowed them. RFC 7323 §2.4:
"The receiver MUST honor, as in window, any segment that would have been
in window for any <ACK> sent by the receiver." So an ACK moves the edge
right only (`Socket.edgeAfter`), within one connection. The edge is
still inside the buffer's free space, as every edge ends there or
before. The windows sent are worked out as before. What is left of the
last window can read one unit of the scale larger, so a window update,
which waits for the window to double, can go slightly later. No vector
step changes.

**Probes and keep-alives (#116).** The same sentence covers the ACKs that
zero-window probes and keep-alives carry, so they set the edge too, where
smoltcp leaves it. They set the last ACK sent with it, as `receiveSequence`
measures the edge from there.

That alone would lose an ACK or a window update that is owed when either
is due: it would count as sent, but the peer may drop the segment unread.
A keep-alive lies before the peer's window, so the peer answers it and
drops it. A probe finds the window closed, and RFC 9293 §3.10.7.4 only
says that "special allowance should be made to accept valid ACKs" there;
smollet and smoltcp make none. smoltcp sends the probe or keep-alive, then
the plain ACK. smollet sends the plain ACK first (`owesAck`), then the
probe in the same poll. The keep-alive then waits for another interval, as
it does after anything else sent. A window that has grown too little to
announce is not owed, and is recorded though the peer may not learn of it.
No vector step changes.

## Consequences

- A socket with a scaled window accepts no data past its free space, and
  never delivers bytes it did not receive. #6 is closed.
- `receiveSequence` holds as stated, with RCV.NXT past the edge only by the
  peer's FIN, and `advertisedFitsBuffer` joins the checked invariants, so
  both it and `assemblerFitsWindow` can be proved.
- The vectors' `set` steps write smoltcp's fields, not the edge. The test
  harness derives the edge from them by smoltcp's formula when a step
  sets them, and otherwise keeps the engine's.
- Whether to report #34 upstream is a separate decision; #6 already is.
