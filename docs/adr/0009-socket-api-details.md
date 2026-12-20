# ADR 0009: what the socket API does where ADR 0004 and ADR 0007 are silent

## Status

Accepted. Extends ADR 0004 and ADR 0007; both stand. ADR 0012 limits a
refused socket's second connect to its own family: in the other it raises
`EAFNOSUPPORT`.

## Context

Writing the socket API on the stack (ADR 0008) met cases that ADR 0004's
semantics and ADR 0007's table do not cover: errors the table lacks, where
Lean's own sockets do something libuv-specific, when a connection gives up,
what `close` sends, and how a selector stops waiting. Lean's sockets were
probed on macOS with Lean v4.37.1 to see what they do.

## Decision

**Errors the table lacks.** Each raises what Lean's sockets raised:

| Failure | errno | `IO.Error` |
|---|---|---|
| Connecting a socket that is connecting or connected | `EISCONN` | `alreadyExists` |
| Binding a socket already bound, connected or listening | `EINVAL` | `invalidArgument` |
| Accepting on a server that is not listening | `EINVAL` | `invalidArgument` |
| Enabling keep-alives with a delay of 0 | `EINVAL` | `invalidArgument` |

A call still waiting when its socket is closed fails with `EBADF`, as
every later call does.

**An error is raised once.** A connection closed by an RST or by the user
timeout raises its error from the next `connect`, `send` or `recv?`. After
that it is gone: `recv?` raises `ENOTCONN` and `send` raises `EPIPE`, as
Linux does once it has reported `SO_ERROR` and as Lean's sockets did.

**POSIX, not libuv, before a connection exists.** libuv makes the
socket's descriptor only at `bind` or `connect`, so Lean's sockets raise
`EBADF` for `send` and `getPeerName` before then, and refuse a second
`connect` after a refused one with `EISCONN`. smollet follows ADR 0007's
table instead (`ENOTCONN` for a call that needs a connection),
`getSockName` gives `0.0.0.0:0` for a socket not yet bound, and a socket
whose connection was refused may connect again.

**Ephemeral ports.** A server that binds port 0, or listens unbound, gets
an ephemeral port at once, which `getSockName` reports. A client bound to
port 0 gets one when it connects.

**The user timeout** is `Stack.Config.timeout`, applied to every
connection the socket API makes: one that hears nothing from its peer for
that long while it has something to send, or while keep-alives are on, is
aborted with an RST and raises `ETIMEDOUT`. The default is none, smoltcp's
default, so by default a connection to a silent peer waits forever. Linux
gives up on a connect after about two minutes and on unacknowledged data
after about fifteen; imitating either would be a policy of our own
choosing, and the application can choose its own. `Std.Async.TCP` has no
call for it, so it is per stack, not per socket.

**Keep-alives** use smoltcp's single interval: a keep-alive after `delay`
seconds without traffic and every `delay` seconds after that. They give up
only through the user timeout.

**`close`** sends a FIN once the send buffer has drained, or an RST if
received data is unread, as Linux does. The stack keeps the connection
until it has closed, then drops it. Without a user timeout, a connection
whose peer has vanished is kept while it retransmits its FIN.

**`listen`'s backlog** is at least one: Linux admits one connection with a
backlog of 0, and a server that can never accept would be of no use.

**Selectors** wait for readiness without taking anything, and take data or
a connection only once their `Waiter.race` is won, as `Std.Async.TCP`'s
do. A selector that loses cancels its wait, so a loop selecting between a
socket and a timer does not leave waits behind. Cancelling drops every
selector's wait on that socket, as libuv's `cancelRecv` and `cancelAccept`
do.

## Consequences

- Code that ran against Lean's sockets sees the same errors except before
  a connection exists, where it sees POSIX's.
- An application that needs connections to give up sets
  `Stack.Config.timeout`.
- Two selectors on one socket at once can cancel each other's wait, as
  with Lean's sockets.
- Each toolchain upgrade (ADR 0005) checks the table above along with
  ADR 0007's.
