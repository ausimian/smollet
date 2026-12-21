# ADR 0023: abandoning a connection sends an RST

## Status

Accepted. Keeps departures from RFC 9293 §3.10.4, §3.10.5 and §3.10.8 for
good, under ADR 0013, and lists them as M4's relaxation `resetOnAbandon`
(ADR 0017).

## Context

smollet, like smoltcp, has one way to abandon a connection: the socket
moves to CLOSED and keeps its endpoints, and the next `dispatch` sends an
RST. It does so for an ABORT in any state with a peer, for a CLOSE in
SYN-SENT, and when the user timeout expires.

RFC 9293 sends the RST in some of these cases only. §3.10.5, on an ABORT
in SYN-RECEIVED, ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2 and CLOSE-WAIT:

> Send a reset segment: `<SEQ=SND.NXT><CTL=RST>`

In SYN-SENT it says "Delete the TCB, enter CLOSED state, and return", and
in CLOSING, LAST-ACK and TIME-WAIT, "Respond with "ok" and delete the TCB,
enter CLOSED state, and return". A CLOSE in SYN-SENT also just deletes the
TCB (§3.10.4). On the user timeout (§3.10.8):

> For any state if the user timeout expires, flush all queues, signal the
> user "error: connection aborted due to user timeout" in general and for
> any outstanding calls, delete the TCB, enter the CLOSED state, and
> return.

The RFC is not of one mind. §3.9.1.6 describes ABORT without conditions:
it causes "the TCB to be removed, and a special RST message to be sent to
the remote TCP peer of the connection". And where unread data is lost by
closing, §3.6.1 asks for an RST "to show that data was lost" (SHLD-3), in
whatever state: smollet's `Client.close` aborts a connection with unread
data, as Linux does (ADR 0009), and may do so in CLOSING, LAST-ACK or
TIME-WAIT.

The RST tells the peer at once what it would otherwise learn from a later
segment. Without a TCB, §3.10.7.1 answers any segment the peer sends with
an RST. So the peer of a timed-out connection, or one in SYN-RECEIVED
whose SYN,ACK crossed the abort, is reset either way: later, and only if
it sends again. A peer that has sent everything and only waits to receive
would otherwise wait for good. In TIME-WAIT, and in LAST-ACK or CLOSING
once the peer has our FIN, the RST finds a connection that has finished or
is about to. In every case it goes at SND.NXT (#107), which a peer
accepts only for this connection.

## Decision

**Send the RST wherever a connection with a peer is abandoned**: an ABORT
in SYN-SENT, CLOSING, LAST-ACK and TIME-WAIT, a CLOSE in SYN-SENT, and a
user timeout in any state. This is one departure with one mechanism, so
it is one relaxation.

## Consequences

- Nothing changes in the engine or on the wire.
- M4's spec has the relaxation `resetOnAbandon`, which `Spec.kept` holds.
  Relaxed, an ABORT and a CLOSE in SYN-SENT owe the RST, and a user
  timeout may. As with every segment owed (ADR 0017), the spec does not
  ask that it goes. Seven engine traces witness the relaxation: an ABORT in
  each of the four states, a CLOSE in SYN-SENT, and a user timeout in
  SYN-SENT and with data in flight.
- The user timeout runs in `dispatch`, so that the engine refines its
  relaxed clause is proved in M4's sixth slice.
- `reset`, which the interface uses to forget a socket, sends nothing. The
  spec sees it as a user timeout without an RST, which the RFC allows.
- What would reopen it: a peer or middlebox harmed by the RST.
