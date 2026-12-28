# ADR 0019: SYN-RECEIVED checks the ACK before the sequence number

## Status

Accepted. Keeps a departure from RFC 9293 §3.10.7.4 for good, under ADR
0013, and lists it as M4's relaxation `resetBadAckInSynReceived` (ADR
0017). Answers #94's question on the order of the checks. Amended for #152:
the engine now returns to LISTEN on a SYN in the window with a good ACK or
none, so of the three cases left open below, the first is settled.

Amended 2026-12-28 (#170): the other two are settled too. A segment outside
the window with no ACK field still draws no ACK, which is kept for good. In
TIME-WAIT, the spec now allows what the engine does (#163).

## Context

`Socket.processPhases` runs `checkAck` before `trimToWindow`, as smoltcp
0.14.0 does. In SYN-RECEIVED, `checkAck` answers any ACK other than
ISS + 1 with `<SEQ=SEG.ACK><CTL=RST>` and drops the segment, whatever
its sequence number.

RFC 9293's text says two things here. §3.10.7.4 checks the sequence
number first, and answers a segment out of the window with an ACK:

> If an incoming segment is not acceptable, an acknowledgment should be
> sent in reply (unless the RST bit is set, if so drop the segment and
> return)

Only an acceptable segment reaches the fifth step, where SYN-RECEIVED
answers an unacceptable ACK with the reset. §3.5.2, "Reset Generation",
puts no window condition on the reset:

> If the connection is in any non-synchronized state (LISTEN, SYN-SENT,
> SYN-RECEIVED), and the incoming segment acknowledges something not yet
> sent (the segment carries an unacceptable ACK), or if an incoming
> segment has a security level or compartment (Appendix A.1) that does
> not exactly match the level and compartment requested for the
> connection, a reset is sent.

Neither text carries a requirement keyword. Linux follows §3.5.2:
`tcp_check_req` resets a bad ACK before it checks the window ("RFC793
page 36: ... a reset is sent", then "RFC793: first check sequence
number"). M4's refinement check showed the difference with a trace
(`Tests/Refinement.lean`): after our SYN,ACK, a segment far out of the
window with ACK 5 draws `<SEQ=5><CTL=RST>`, where §3.10.7.4 drops it with
an ACK. A SYN with a bad ACK differs too: §3.10.7.4's fourth step
returns the connection to LISTEN, and the engine resets the segment and
keeps SYN-RECEIVED.

The reset does the peer no harm. It goes at SEQ = SEG.ACK, which the
peer accepts only if SEG.ACK is the sequence number it expects next.
The one value that would reset the peer is ISS + 1, which is the
acceptable ACK and draws no reset.

## Decision

**Keep the engine's order.** In SYN-RECEIVED, a segment that is not an
RST and carries an ACK outside SND.UNA < SEG.ACK =< SND.NXT is answered
with `<SEQ=SEG.ACK><CTL=RST>` and dropped, before the sequence number is
checked. This is §3.5.2's reading of text that RFC 9293 gives two ways,
and the one Linux and smoltcp take. ADR 0013 keeps smoltcp's choice
where the RFCs leave one open; this ADR records that they do here, so M4
lists it as a relaxation rather than a bug.

This ADR keeps the order for an unacceptable ACK in SYN-RECEIVED alone.
In the synchronized states a segment out of the window with an ACK past
SND.NXT draws an ACK either way, but the order shows in three other ways.
This ADR first left all three open, and each is now settled:

- In SYN-RECEIVED, a SYN in the window with no ACK is dropped for want
  of one (`checkAck`), where the fourth step returns the connection to
  LISTEN. The same SYN with our SYN's ACK is dropped too, by
  `transition`. Fixed since (#152).
- A segment out of the window that has no ACK is dropped with no ACK,
  where the first step sends one. Kept (#170), for the reasons below. So
  was one whose ACK is below SND.UNA, until #99.
- In TIME-WAIT, the peer's FIN sent again with no ACK, with one past
  SND.NXT, or with one more than MAX.SND.WND below SND.UNA, is dropped by
  `checkAck` and does not restart the time-wait timer, where the first
  step drops it and the spec restarted the timer. Settled since (#163):
  the spec lets the timer restart or not. RFC 9293 gives "restart the 2
  MSL timeout" no requirement ID, and TIME-WAIT lasts 2×MSL (MUST-13)
  either way (ADR 0017).

`Tests/Refinement.lean` has traces of the first and the third. It cannot
show the second: the spec is about safety, so an ACK owed need never go.

### A segment outside the window with no ACK field

**Keep dropping it with no answer** (#170), in SYN-RECEIVED and in the
synchronized states. This is about a segment that is neither a SYN nor an
RST. An RST never draws an ACK for being outside the window.

- **A conforming peer does not send one.** RFC 9293 §3.1 says of the ACK
  field: "Once a connection is established, this is always sent." That
  covers the synchronized states. In SYN-RECEIVED our side is not
  established yet, so it needs its own reason. Until the peer has our SYN,
  it has only its own SYN to send without an ACK. Once it has our SYN,
  everything it sends acknowledges it.
- **The RFC does not require the answer.** The "should" in §3.10.7.4's
  first step is in lower case and has no requirement ID. Inside the window
  the same segment draws nothing by the RFC either: "if the ACK bit is
  off, drop the segment and return" (fifth step).
- **smoltcp does the same.** ADR 0013 keeps its choice where the RFCs
  leave one open.

A SYN with no ACK is not dropped this way:

- In the synchronized states it draws a challenge ACK, wherever it lies
  (#147).
- In SYN-RECEIVED, one outside the window draws a challenge ACK (#152).
  While our SYN,ACK is still to go it draws nothing, as the SYN,ACK is
  about to answer it.

## Consequences

- Nothing changes in the engine or on the wire.
- M4's spec has the relaxation `resetBadAckInSynReceived`: relaxed, in
  SYN-RECEIVED such a segment owes the reset and is dropped before the
  first step. `Spec.kept` holds it. Its witness is the trace above,
  followed with `kept` and rejected without the relaxation.
- Strictly, a SYN in the window with a bad ACK in SYN-RECEIVED returns the
  connection to LISTEN. Relaxed, it keeps SYN-RECEIVED, as the engine does.
