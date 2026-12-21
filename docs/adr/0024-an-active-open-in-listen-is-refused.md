# ADR 0024: an active OPEN in LISTEN is refused

## Status

Accepted. Keeps a departure from RFC 9293 §3.10.1 for good, under ADR
0013, and lists it as M4's relaxation `activeOpenInListenRefused` (ADR
0017).

## Context

`Socket.connect` refuses every socket but a closed one (`invalidState`),
and smoltcp's refuses one in LISTEN too. RFC 9293 §3.10.1, LISTEN STATE:

> If the OPEN call is active and the remote socket is specified, then
> change the connection from passive to active, select an ISS. Send a SYN
> segment, set SND.UNA to ISS, SND.NXT to ISS+1. Enter SYN-SENT state.

In every later state it answers "error: connection already exists".

No user of smollet can reach the difference. The socket API mirrors
`Std.Async.TCP` (ADR 0004), where a server listens and a client connects,
and the two are different types. A listener is a template that the
interface copies for each connection (`Interface.startListening`), never a
socket a client holds. The RFC's text serves an API with one connection
name for both. Sockets refuse it as well: POSIX lists `EOPNOTSUPP` for a
`connect` on a listening socket, and macOS documents the same.

Changing over would also discard what the listener stands for. A SYN on
its way to the listening port would find no listener, with no sign to the
user but the call they made.

## Decision

**Refuse it**, as "connection already exists", which the RFC gives in
every other state with a connection. To connect from a listening socket,
close it first.

## Consequences

- Nothing changes in the engine or on the wire.
- M4's spec has the relaxation `activeOpenInListenRefused`, which
  `Spec.kept` holds. Its witness is `listen`, then `connect`.
- A passive OPEN in LISTEN, for which the RFC gives no answer, is refused
  alike (#103).
- What would reopen it: a socket API that lets one socket do both.
