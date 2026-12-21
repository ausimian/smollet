# ADR 0025: SEND and RECEIVE are refused before ESTABLISHED

## Status

Accepted. Keeps a departure from RFC 9293 §3.10.2 and §3.10.3 for good,
under ADR 0013, and lists it as M4's relaxation
`callsRefusedBeforeEstablished` (ADR 0017).

## Context

The engine's `sendSlice` refuses data before ESTABLISHED, and `recv` and
`recvSlice` refuse with nothing received (`invalidState`), as smoltcp's do.
RFC 9293 queues both. §3.10.2, on a SEND in SYN-SENT and SYN-RECEIVED:

> Queue the data for transmission after entering ESTABLISHED state. If no
> space to queue, respond with "error: insufficient resources".

§3.10.3, on a RECEIVE in LISTEN, SYN-SENT and SYN-RECEIVED:

> Queue for processing after entering ESTABLISHED state. If there is no
> room to queue this request, respond with "error: insufficient
> resources".

The RFC's calls wait. The engine's never do: they return at once, and
whoever calls them does the waiting. A RECEIVE with nothing to return
could only be remembered, and the engine keeps no list of callers. For a
user of smollet the waiting is done by the socket API,
`Smollet.Async.TCP`, which was read for this ADR, by inspection and not by
proof:

- **SEND.** `Client.sendFrom` calls `sendSlice` only when `maySend` holds,
  that is in ESTABLISHED and CLOSE-WAIT. In SYN-SENT and SYN-RECEIVED it
  waits, so a `send` before the handshake completes is queued, in the
  caller's task, as the RFC asks.
- **RECEIVE.** `recvStep` calls `recvSlice` only when octets are queued
  (`canRecv`), without testing the state. In SYN-SENT and SYN-RECEIVED
  with nothing queued it waits. So it never calls early because nothing is
  queued before ESTABLISHED, not because it looks. That nothing is queued
  there is a part of `Socket.Refines`: the user calls are proved to keep
  it, and the replays check it for arriving segments until M4's fifth
  slice proves that too.

So the refusal is seen only by a program that drives the engine or the
interface itself.

## Decision

**Refuse both before ESTABLISHED.** The engine stays free of queued
requests, and the socket API gives its users the RFC's behaviour.

The spec's error for it is "connection illegal for this process". The RFC
gives no error for a call it queues, and "insufficient resources", which
it does give, would say that trying again later may help for want of
space. The engine's own error is `invalidState` whichever is chosen (ADR
0017).

## Consequences

- Nothing changes in the engine or on the wire.
- M4's spec has the relaxation `callsRefusedBeforeEstablished`, which
  `Spec.kept` holds. Five engine traces witness it: SEND in SYN-SENT and
  SYN-RECEIVED, and RECEIVE in LISTEN, SYN-SENT and SYN-RECEIVED.
- In SYN-RECEIVED with a close queued (ADR 0014), a SEND is refused as
  "connection closing", which is the RFC's answer after CLOSE.
- What would reopen it: sending data on a SYN (RFC 7413), which needs data
  queued before the handshake.
