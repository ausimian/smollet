# ADR 0014: a close in SYN-RECEIVED waits for our SYN's ACK

## Status

Accepted. Keeps a departure from RFC 9293 for good, under ADR 0013: the
FIN of a close in SYN-RECEIVED goes one round trip later than the RFC
sends it. Fixes #35, smoltcp 0.14.0's close in SYN-RECEIVED, which never
sends the FIN at all.

## Context

RFC 9293's CLOSE call (3.10.4), in SYN-RECEIVED: "If no SENDs have been
issued and there is no pending data to send, then form a FIN segment and
send it, and enter FIN-WAIT-1 state; otherwise, queue for processing
after entering ESTABLISHED state." Nothing can be sent before
ESTABLISHED, so for smollet the first branch always applies: the FIN goes
at once, at ISN + 1, while our SYN may still be unacknowledged. The RFC's
ACK processing copes, since it tracks SND.UNA across every state.

smoltcp moves to FIN-WAIT-1 at once, but its engine reads from the state
alone whether our SYN is in flight (`sentFlags`), and in FIN-WAIT-1 it
answers no. Three things go wrong, each pinned by `closeInSynReceived`
in `Tests/Invariants.lean`:

- A SYN|ACK not yet sent is never sent: `dispatch` sends a FIN at the ISN
  in its place.
- A SYN|ACK that is lost is retransmitted as a FIN at the ISN.
- The peer's ACK of our SYN is taken for the ACK of the FIN, so the socket
  moves to FIN-WAIT-2, or to TIME-WAIT after the peer's FIN, and the FIN
  is never sent.

smoltcp's `test_syn_received_close` checks only that `close` gives
FIN-WAIT-1, and no other test closes in SYN-RECEIVED.

Two fixes were weighed:

- **Follow the RFC**: FIN-WAIT-1 at once, with our SYN's acknowledgement
  kept on the socket. `dispatch` would then send a SYN|ACK in FIN-WAIT-1,
  then the FIN after it, and resend the SYN|ACK on a retransmission;
  `checkAck` and `ackedBy` would count the SYN there. A state past
  SYN-RECEIVED could hold an unacknowledged SYN, which changes what
  `sendSequence` states and touches the proofs of most invariants.
- **Queue the close** until our SYN is acknowledged, as the RFC does when
  data is pending.

## Decision

**Queue the close.** `close` in SYN-RECEIVED sets `Socket.closeQueued`
and leaves the state alone: the socket goes on sending, and resending,
its SYN|ACK. On the ACK of our SYN it moves to FIN-WAIT-1 rather than
ESTABLISHED and sends its FIN, at ISN + 1; on the peer's FIN with that
ACK it moves to LAST-ACK rather than CLOSE-WAIT. An RST takes it to
CLOSED, as one in FIN-WAIT-1 would, never back to LISTEN, since the user
has closed it. `reset`, and with it `listen` and `connect`, clears the
flag.

The peer sees a SYN|ACK and, after its ACK, a FIN: what a conformant TCP
sends when closed just after reaching ESTABLISHED. The cost is one round
trip before the FIN goes, and a FIN never sent if the handshake never
completes, where the socket times out or is reset as any SYN-RECEIVED one
is.

## Consequences

- Every state past SYN-RECEIVED is one in which our SYN is acknowledged,
  so `sentFlags`, `dispatch` and every invariant's statement are
  unchanged. The transition proofs split on the new field.
- smoltcp's `test_syn_received_close` records FIN-WAIT-1 after `close`,
  where smollet holds SYN-RECEIVED, with `may_recv` false: it is the first
  entry in `Tests/Departures.lean`.
- `closeQueued` is smollet's own field. The vectors cannot record it, so a
  vector step from SYN-RECEIVED with a close queued would be checked only
  in the whole replay.
- Through the socket API this is a client shut down during a simultaneous
  open. `send` there fails at once with EPIPE, as after any shutdown,
  rather than waiting for the handshake. An RST before the handshake
  completes raises ECONNREFUSED, as in any handshake, where smoltcp's
  FIN-WAIT-1 gave ECONNRESET.
- M4 lists this as a relaxation of RFC 9293's CLOSE call in SYN-RECEIVED
  (ADR 0003, ADR 0013). It covers two differences: the state reported
  while the close waits, and LAST-ACK rather than CLOSING when the
  peer's FIN arrives with the ACK of our SYN (ADR 0017).
- Whether to report smoltcp's behaviour upstream is a separate decision.
