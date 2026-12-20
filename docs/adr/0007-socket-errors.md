# ADR 0007: the IO.Error each socket failure raises

## Status

Accepted. Corrects the error constructors that ADR 0004 names. Now that
IPv6 has landed, ADR 0012 gives `EAFNOSUPPORT` its meaning: a socket of
one family connecting to an address of the other.

## Context

ADR 0004 decided that smollet's sockets fail with the `IO.Error` that
Lean's own sockets would give, so that error handling written for
`Std.Async.TCP` works unchanged. As examples it named the constructors
`connectionReset`, `connectionRefused` and `timeExhausted`. `IO.Error` in
Lean v4.37.1 has none of them. Lean decodes a libuv error through its POSIX
errno into one of about twenty coarser constructors, which the docstrings
in `Init/System/IOError.lean` list. Observed on macOS against Lean's own
sockets, a refused connection fails with `noSuchThing` (error code 61,
"connection refused") and a reset one with `resourceVanished` (error code
54, "connection reset by peer").

## Decision

Each failure raises the constructor that Lean decodes its errno to:

| Failure | errno | `IO.Error` |
|---|---|---|
| The peer reset the connection | `ECONNRESET` | `resourceVanished` |
| Sending after the connection has closed for sending | `EPIPE` | `resourceVanished` |
| The peer refused the connection (an RST in SYN-SENT) | `ECONNREFUSED` | `noSuchThing` |
| No address of the stack can reach the peer | `ENETUNREACH` | `noSuchThing` |
| The user timeout or keep-alives gave up | `ETIMEDOUT` | `timeExpired` |
| The local endpoint or connection is already in use | `EADDRINUSE` | `resourceBusy` |
| Binding to an address the stack lacks, or no ephemeral port is free | `EADDRNOTAVAIL` | `unsupportedOperation` |
| An IPv6 address, until IPv6 lands | `EAFNOSUPPORT` | `unsupportedOperation` |
| The call needs a connection and the socket has none | `ENOTCONN` | `invalidArgument` |
| The socket has been closed | `EBADF` | `invalidArgument` |

The `osCode` field is the errno's value on the host, Linux's or macOS's,
so a handler that tests it sees what Lean's sockets would give there. Other
hosts get Linux's values. The `details` field is the host's usual message
for the errno, such as "connection reset by peer".

Argument errors that `Std.Async.TCP` checks before reaching libuv, such as
a `recv?` size of 0 or a buffer of 4 GiB or more, raise the same
`invalidArgument` with the same message.

## Consequences

- ADR 0004's examples are superseded by the table above; its decision, to
  raise what libuv would, stands.
- `resourceVanished` and `noSuchThing` each stand for several failures, as
  they do for Lean's sockets. A handler that needs to tell them apart tests
  `osCode`.
- Each toolchain upgrade (ADR 0005) checks the table against Lean's error
  decoding.
