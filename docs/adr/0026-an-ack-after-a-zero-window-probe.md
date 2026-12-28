# ADR 0026: an ACK after a zero-window probe goes before the probe's octet

## Status

Accepted. Keeps a departure from RFC 9293 §3.10.7.4 for good, under ADR
0013, and lists it as M4's relaxation `ackBeforeProbe` (ADR 0017). Settles
the part of #98 that its fix leaves.

## Context

RFC 9293 §3.10.7.4 sends an ACK at SND.NXT:

> `<SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>`

smoltcp 0.14.0 sends it where sending resumes, which a retransmission
timeout moves back to SND.UNA. #98 fixes that: an ACK with nothing else in
it now goes at SND.NXT. One case is left, the zero-window probe.

The probe sends one octet, at SND.UNA, to a peer whose window is zero.
SND.NXT is then SND.UNA + 1. What the peer expects next depends on what it
did with the octet, and we do not know that until it answers. With a zero
window it takes a segment without text only at RCV.NXT exactly (§3.10.7.4,
Table 6), so each number suits one peer:

| The peer | Its RCV.NXT | ACK at SND.UNA | ACK at SND.NXT |
|---|---|---|---|
| refused the octet | SND.UNA | taken | dropped |
| took the octet | SND.UNA + 1 | dropped | taken |

A dropped ACK loses the acknowledgement and the window it carries. The peer
answers it with an ACK of its own, and the two cases then part:

- **It took the octet.** Its answer acknowledges the octet, so SND.UNA
  catches up with SND.NXT, and our next ACK is taken.
- **It refused the octet.** Its answer tells us nothing new. If we sent ACKs
  at SND.NXT, it would drop every one for as long as its window stayed
  closed, which §3.8.6.1 lets it do indefinitely (MAY-8). Data it sent us
  meanwhile would go unacknowledged, and it would send that data again and
  again.

FreeBSD 14.2 makes the same exception. Its `tcp_output` sends an ACK at
`snd_max`, but in the persist state "snd_max might reflect one byte beyond
the right edge of the window, so use snd_nxt in that case". Linux 6.12 does
not meet the case: its probe (`tcp_xmit_probe_skb`) carries no new octet, and
goes at SND.UNA - 1.

## Decision

**While a probe is outstanding, send an ACK where sending resumes**, which
is SND.UNA after a probe's octet. Everywhere else it goes at SND.NXT.

A probe counts as outstanding (`Socket.probeOutstanding`) when the
connection is synchronized, the peer's window is zero, and exactly one
sequence number is unacknowledged.

- **Our SYN is not a probe.** A peer's SYN can offer a window of zero, and
  our SYN,ACK is then one sequence number outstanding. An ACK before it
  would go at the ISS, so SYN-RECEIVED is left out.
- **An octet sent before the window closed counts.** Neither the socket nor
  the TCB records whether an octet went as a probe. If the peer took that
  octet, its answer puts us right, as above.
- **More than one octet does not count.** They went inside a window the peer
  offered, and a peer should not take that back (SHLD-14), so it most likely
  holds them and expects SND.NXT, as the RFC has it.

## Alternatives

- **Always SND.NXT, as the RFC has it.** No relaxation would be needed, but
  a peer that refuses probes would drop our ACKs until its window opened.
- **Remember that a probe went.** The rule would be narrower, but the socket
  would need a new field, and the spec a variable RFC 9293 does not have.

## Consequences

- Nothing changes on the wire after a probe: smollet and smoltcp already
  send this ACK at SND.UNA. The rest of #98 does change it.
- M4's spec has the relaxation `ackBeforeProbe`, which `Spec.kept` holds.
  Relaxed, the ACK may go at SND.UNA or at SND.NXT. Two engine traces
  witness it: a probe, and one octet on which the window has closed.
- **Our FIN alone as the probe is not helped.** The engine counts it as sent,
  as smoltcp does, so sending resumes after it and ACKs go at SND.NXT. A
  peer that refuses the FIN drops them, as it did before #98. The RFC asks
  for that number, so it is no departure.
- What would reopen it: a peer that takes probes but does not answer the
  ACKs it drops.
