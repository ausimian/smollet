# ADR 0004: socket API compatible with Std.Async.TCP

## Status

Accepted. ADR 0007 corrects the error constructors named below, which
`IO.Error` does not have, and lists the error for each failure. ADR 0012
replaces the last line of the semantics: IPv6 has landed, and the socket
API takes IPv6 socket addresses, dual-stack, as Lean's own sockets do.

## Context

Lean's standard library exposes TCP through `Std.Async.TCP.Socket.Server` and
`Client` (Lean v4.37.1), backed by libuv. They take no stack argument because
there is only one OS stack; smollet can host many stacks in one process.

## Decision

- `Smollet.TCP.Socket.Server` and `Client` mirror `Std.Async.TCP.Socket`:
  `bind`, `listen`, `accept`, `tryAccept`, `acceptSelector`, `connect`,
  `send`, `sendAll`, `recv?`, `recvSelector`, `shutdown`, `close`,
  `getPeerName`, `getSockName`, `noDelay` and `keepAlive` have the same
  names and signatures, using `Std.Net` address types and `Std.Async`'s
  `Async` and `Selector`. The one difference is construction:
  `mk (stack : Stack) : IO Server` instead of `mk : IO Server`. Porting code
  means changing an import and how sockets are created.
- `Client` also implements `AsyncRead` and `AsyncWrite`. A typeclass
  abstracting over both libuv and smollet sockets was rejected for now: it
  would mean wrapping Lean's own sockets.
- **Semantics behind the signatures:**
  - Errors use the `IO.Error` constructors libuv produces: a reset is
    `connectionReset`, a refused connection `connectionRefused`, a timeout
    `timeExhausted`, and so on, so error handling written for Lean's sockets
    works unchanged.
  - `send` completes once all its bytes are in the send buffer, waiting for
    space if necessary, not when they are acknowledged.
  - smoltcp has one socket per connection and no backlog. `listen` creates a
    fresh engine for each SYN and queues up to `backlog` connections that
    have reached SYN-RECEIVED or ESTABLISHED but are not yet accepted. Further
    SYNs are dropped silently, as Linux does.
  - `keepAlive` keeps Lean's signatures, including the differing minimum
    delays on `Server` (≥ 1) and `Client` (≥ 0). `noDelay` disables Nagle,
    as TCP_NODELAY does, whatever Lean's docstring says.
  - Calls with an IPv6 `SocketAddress` fail with a clear error until IPv6
    lands.

## Consequences

- Tracking Lean's API is part of each toolchain upgrade (ADR 0005).
