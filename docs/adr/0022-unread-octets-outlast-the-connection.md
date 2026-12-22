# ADR 0022: unread octets outlast the connection

## Status

Accepted. Keeps a departure from RFC 9293 §3.10.3 for good, under ADR
0013, and lists it as M4's relaxation `unreadOutlastsClose` (ADR 0017).

## Context

smoltcp's `recv` asks only whether octets are queued (`may_recv`), and
smollet's does too: a RECEIVE returns the octets received in order and not
yet read, whatever the state. A socket keeps them when it moves to CLOSED,
until `reset`.

RFC 9293 §3.10.3 allows that in ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2 and
CLOSE-WAIT. In CLOSE-WAIT it says:

> Since the remote side has already sent FIN, RECEIVEs must be satisfied
> by data already on hand, but not yet delivered to the user.

In CLOSING, LAST-ACK and TIME-WAIT it says only:

> Return "error: connection closing".

and in CLOSED, "error: connection does not exist". M4's refinement check
showed the difference in both vector sets and with engine traces
(`Tests/Refinement.lean`).

Taken literally, the text loses data. The three states are those in which
both sides have closed. A peer sends "abc" and its FIN, and the user calls
CLOSE before RECEIVE: the socket is in LAST-ACK, "abc" is acknowledged,
and the RFC refuses to hand it over. The peer takes the acknowledgement as
delivery. Had the user called RECEIVE first, in CLOSE-WAIT, it would have
had the octets. That looks like an oversight.

§3.6 can be read either way:

> The user who CLOSEs may continue to RECEIVE until the TCP receiver is
> told that the remote peer has CLOSED also.

> Users must keep reading connections they close for sending until the TCP
> implementation indicates there is no more data.

The first ends RECEIVE at the peer's FIN, as §3.10.3 does. The second has
the user read until the data runs out, and in CLOSING, LAST-ACK and
TIME-WAIT a refusal would tell them that it had when it had not. §3.6.1
settles which matters: a host may stop reading after CLOSE, the
"half-duplex" close (MAY-1), but if data is then pending it "SHOULD send a
RST to show that data was lost" (SHLD-3). §3.10.3 would lose data without
that sign. smollet does not implement the half-duplex close.

The same octets are still queued when a connection reaches CLOSED: by the
ACK of our FIN in LAST-ACK, by a user timeout, by an ABORT, or by the
peer's RST. For the first it is a matter of timing alone: whether the
peer's ACK arrives before the user's RECEIVE. For a user timeout §3.10.8
says "flush all queues", and for an ABORT §3.10.5 deletes the TCB.

## Decision

**Keep the unread octets.** A RECEIVE returns them, in order and at most
once, in CLOSING, LAST-ACK and TIME-WAIT, and in CLOSED after the ACK of
our FIN in LAST-ACK, after a user timeout and after an ABORT. With none
left, the RFC's error stands. `reset`, a new OPEN and the end of TIME-WAIT
drop them.

After a user timeout and an ABORT this goes against the RFC's plain text,
not an oversight in it. The octets are kept there too because they were
received in order and acknowledged before the connection ended, so
returning them is safer than dropping them unseen: a user timeout is not
the user's choice, and after an ABORT a user who has given up on the data
need not read it. The user still learns how the connection ended: the
socket API returns the octets first, then raises the timeout.

**After an RST it is a reading, not a relaxation.** §3.10.7.4 says "All
segment queues should be flushed", with a lowercase "should" and no
requirement ID, so the spec allows the octets to be flushed or kept. Its
documentation lists the reading.

## Consequences

- Nothing changes in the engine or on the wire.
- M4's spec has the relaxation `unreadOutlastsClose`, which `Spec.kept`
  holds, and a CLOSED TCB may hold unread octets. `Socket.Refines` relates
  them to the socket's in every state. Six engine traces witness the
  relaxation, one for each state and each way to CLOSED: each is followed
  with `kept` and rejected without the relaxation.
- What a user is told after the octets run out is the socket API's
  (ADR 0007, ADR 0009).
- What would reopen it: implementing the half-duplex close.
