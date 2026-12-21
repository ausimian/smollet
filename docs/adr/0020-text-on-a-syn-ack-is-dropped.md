# ADR 0020: text on a SYN,ACK is dropped

## Status

Accepted. Keeps a departure from RFC 9293 §3.10.7.3 for good, under ADR
0013, and lists it as M4's relaxation `synAckTextDropped` (ADR 0017).

## Context

In SYN-SENT, `trimToWindow` keeps no text, as smoltcp 0.14.0's does, so
the text of a SYN,ACK is dropped. `transition` sets RCV.NXT just past the
peer's SYN, so the text is not acknowledged.

RFC 9293 §3.10.7.3, SYN-SENT, on a SYN that acknowledges ours:

> If there are other controls or text in the segment, then continue
> processing at the sixth step under Section 3.10.7.4 where the URG bit
> is checked; otherwise, return.

and:

> Note that it is legal to send and receive application data on SYN
> segments (this is the "text in the segment" mentioned above).

M4's refinement check showed the difference with a trace
(`Tests/Refinement.lean`): after `connect` and our SYN, a SYN,ACK that
carries "abc" leaves RCV.NXT just past the SYN, where the spec takes the
text.

The text breaks no requirement keyword, and nothing is lost. It is not
acknowledged, so the peer sends it again, one round trip later. Few
peers send it: TCP Fast Open (RFC 7413) puts data on a SYN,ACK only for
a client that sent a valid cookie, which smollet never does.

Taking the text would move `trimToWindow` after `transition`, where
RCV.NXT, `remoteLastAck` and the advertised edge are first set, and
reorder `processPhases` in SYN-SENT. That touches the proofs of the
invariants about the receive window for no gain on the wire.

## Decision

**Drop the text, and keep the departure.** The cost is a round trip, for
a peer that sends text on its SYN,ACK, and no data is lost.

## Consequences

- Nothing changes in the engine or on the wire.
- M4's spec has the relaxation `synAckTextDropped`: relaxed, the text of
  a SYN,ACK in SYN-SENT is dropped. `Spec.kept` holds it. Its witness is
  the trace above, followed with `kept` and rejected without the
  relaxation.
- Text on a bare SYN, in LISTEN or in SYN-SENT, is dropped as well. The
  RFC queues it for after ESTABLISHED, and M4's spec already allows it
  to be dropped, as text out of order may be (RFC 1122 §4.2.2.20), so it
  needs no relaxation.
- What would reopen it: smollet sending Fast Open cookies.
