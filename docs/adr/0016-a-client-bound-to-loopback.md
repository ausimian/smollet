# ADR 0016: a client bound to `[::1]` reaches only its own stack

## Status

Accepted. Fixes #80. Adds a row to ADR 0007's table of errors, by ADR
0012's rule that the socket API's errno follows Lean's sockets on macOS.

## Context

A connection whose local address the caller gives started from that
address whatever the destination, as in smoltcp 0.14.0. A client bound to
`[::1]` that connected to another host sent its SYN from `::1`. On a link
that is not a loopback link `Interface.sendable` dropped it (ADR 0015); on
a loopback link it came back to the stack, which dropped it as not its own.
Either way the client waited for a SYN|ACK that never came. A client bound
to another address that connected to `[::1]` on a stack without `::1` hung
the same way.

RFC 6724 §4: when an application or upper layer gives a source address
that is not in the candidate set for the destination, "then the network
layer MUST treat this as an error". Since #72 the candidates are the
interface's own addresses, and `::1` is one for `::1` alone. RFC 4291
§2.5.3: "The loopback address must not be used as the source address in
IPv6 packets that are sent outside of a single node."

Lean v4.37.1's sockets were probed on macOS (Darwin 27). The host had an
unscoped IPv6 route to one address alone, `fd7a:115c:a1e0::53` (a VPN's
resolver, answered on the host), and an IPv4 default route:

| Client bound to | Connecting to | macOS |
|---|---|---|
| Nothing | `[fd7a:115c:a1e0::53]:53` | Connects |
| `[::1]` | `[fd7a:115c:a1e0::53]:53` | `EHOSTUNREACH` (65), `noSuchThing` |
| Nothing or `[::1]` | `[2001:db8::1]` or `[fd00::2]`, with no route | `EHOSTUNREACH` (65), `noSuchThing`, bound or not |
| `[::]` | `[2001:db8::1]`, with no route | `EHOSTUNREACH` (65), `noSuchThing` |
| `[::1]` | `[fe80::2]`, no zone | No error in 3 s: the connect waits |
| Nothing | `192.0.2.1:80` | No error in 3 s: the connect waits |
| `127.0.0.1` | `192.0.2.1:80` | `EADDRNOTAVAIL` (49), `unsupportedOperation` |

The first two rows are the control: with a route, only the bind to
`[::1]` makes the connect fail, and it fails with `EHOSTUNREACH`.

Linux was not probed.

## Decision

**`Interface.connectSocket` checks a local address that is given against
the destination, for IPv6:**

- A destination of `::1` needs the interface to hold `::1`, whatever the
  local address. Otherwise `unaddressable`, raised as `ENETUNREACH`, as
  when no source can be chosen (#72).
- A local address of `::1` reaches `::1` and the interface's own
  addresses, and nothing else. On a loopback link, the only link that
  carries `::1` (ADR 0015), packets to them never leave the node.
  Otherwise the interface's new `Error.hostUnreachable`, which the socket
  API raises as `EHOSTUNREACH` (macOS 65, Linux 113) with `noSuchThing`,
  as Lean's sockets do on macOS.

A link-local destination is refused too. macOS does not refuse it
without a zone, presumably taking the zone from the bound address's
interface, `lo0`; smollet has one link, and `fe80::2` there is another
host.

**The new row in ADR 0007's table:**

| Failure | errno | `IO.Error` |
|---|---|---|
| The socket is bound to an address that cannot reach the peer: `[::1]`, for another host | `EHOSTUNREACH` | `noSuchThing` |

**IPv4 is left for #78**, which keeps 127/8 inside the host, and for #83,
which takes over its connects. Bound to `127.0.0.1`, macOS raises
`EADDRNOTAVAIL` for another host, so the errno differs by family there,
and #83 records it.

## Consequences

- A client bound to `[::1]` fails at once for another host, where it
  waited for a timeout or forever.
- The socket API gains an errno, `Smollet.Errno.ehostunreach`, and the
  interface an error, `hostUnreachable`.
- The engine is unchanged: `Socket.connect` takes the local address it is
  given, as smoltcp's does, and no vector step changes.
