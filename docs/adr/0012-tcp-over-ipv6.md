# ADR 0012: TCP over IPv6, before refinement

## Status

Accepted (#42). This changes two decisions:

- It replaces the line in ADR 0001 that makes IPv6 "the milestone after the
  patch series".
- It replaces ADR 0005's placing of IPv6 under "Later".

Both ADRs stand everywhere else. ADR 0002 stands too: the IPv6 layer is
ported from smoltcp 0.14.0 like the rest.

## Context

ADR 0001 limits v0.1 to TCP over IPv4. It also says the TCP core is kept
independent of the address family, so that adding IPv6 is additive. ADR
0005 puts IPv6 last, after M4 (refinement against RFC 9293), M5 (end-to-end
stream safety) and smolnet's patch series.

**The core is not independent of the family.** `Std.Net.IPv4Addr` runs
through it:

- `Endpoint`, `ListenEndpoint`, `Cidr` and `Context` hold IPv4 addresses
  (`Smollet/TCP/Socket.lean`).
- Every phase of `process` takes `src dst : IPv4Addr`.
- `Wire.TCP.pseudoHeader` builds the IPv4 pseudo-header.
- `Isn` hashes the 4-byte addresses.
- The MSS our SYN announces (`Dispatch.lean`) and `effectiveMss`
  (`Socket.lean`) each subtract a fixed `ipv4HeaderLen` of 20 from the IP
  MTU.

**The proofs are not tied to the family.** Nearly 40 theorem signatures in
`Smollet/TCP/Invariants/`, `Frame.lean` and `Step.lean` mention
`IPv4Addr`, but none uses an address's
bits or the header length: the proofs only pass addresses through.
Changing the type means changing signatures, not proofs. Each theorem M4
and M5 add over `process` would be one more to change, so the change is
cheapest now.

**The patch series assumes both families.** smolnet's path-MTU patch
(8d68473) handles ICMPv4's fragmentation-needed and ICMPv6's Packet Too
Big. It also floors the MTU at 576 for IPv4 and 1280 for IPv6. Porting the
series before IPv6 means porting half of that patch now and the other half
later.

**IPv6 has an oracle.** smoltcp's TCP tests in `socket/tcp.rs` choose
their addresses by feature. With `proto-ipv4` they use 192.168.1.1 and
192.168.1.2 with a base MSS of 1460. With `proto-ipv6` alone they use
`fe80::1` and `fe80::2` with a base MSS of 1440. The recorder prints
addresses through smoltcp's `Display` and has no IPv4-specific code, so the
same tests can be recorded a second time over IPv6.

**The users need it.** smolnet, whose smoltcp smollet ports, enables
`proto-ipv6`. `Std.Net` has `IPAddr`, `IPv6Addr` and `SocketAddress.v6`,
and `Std.Async.TCP` takes IPv6 socket addresses. smollet's socket API
refuses them with `EAFNOSUPPORT`.

## Decision

**Order.** IPv6 is the next milestone, before M4. The milestones keep their
numbers, so M4 and M5 stay as the README, AGENTS.md and the issues name
them. ADR 0005's table gains a row between M3 and M4:

| Milestone | Contents |
|---|---|
| IPv6 | TCP over IPv6: a family-neutral core, the IPv6 wire format and its proofs, the IPv6 oracle, the interface and the socket API |

The "Later" row becomes "smolnet's patches in order".

**A family-neutral core comes first, with no change in behaviour.** The
core takes `Std.Net.IPAddr` where it takes `IPv4Addr`, as smoltcp's core
takes `IpAddress`. `Cidr` holds an `IPAddr` and a prefix length valid for
its family. The engine looks at the family only where smoltcp does:

- the IP header's length in the MSS: 20 bytes, or 40 for IPv6;
- the pseudo-header in the checksum: RFC 9293 §3.1 for IPv4, RFC 8200 §8.1
  for IPv6;
- the bytes `Isn` hashes: the addresses in network order, 4 or 16 bytes
  each.

This change lands on its own before any IPv6 code. Its gate is that every
vector replays exactly as before, `lake build Checks` passes, and the
benchmark does not fall. It also makes ADR 0001's claim true.

**The IPv6 layer is a faithful port of smoltcp 0.14.0.** A narrower layer,
with only echo and TCP and no hop-by-hop processing or parameter problems,
was rejected: it would depart from ADR 0002 and help no proof. The port
uses `medium-ip`, `proto-ipv4`,
`proto-ipv6`, `socket-tcp` and `auto-icmp-echo-reply`. That is smolnet's
feature set, less what smollet leaves out under ADR 0001 (UDP, CUBIC,
`async`, larger assembler and address tables). Concretely:

- **What is accepted.** An arriving packet is dropped unless it is IPv6
  with a valid header and a unicast source. Its destination must be one of
  the interface's addresses, the link-local all-nodes group (`ff02::1`), a
  solicited-node group of one of its addresses, or loopback.
- **Hop-by-hop options.** The header is processed. An unknown option is
  handled as its type's two high bits say: skip it, drop the packet, or
  drop it and send a parameter problem (not when the destination is
  multicast, if the type says so).
- **Other next headers.** Any next header other than TCP or ICMPv6 gets a
  parameter problem (unrecognised next header). That includes the
  fragment and routing headers, as in smoltcp without
  `proto-ipv6-fragmentation`. An error reply quotes as much of the packet
  as fits IPv6's minimum MTU of 1280.
- **ICMPv6.** Echo requests are answered. Neighbour discovery and MLD
  are ignored, as smoltcp ignores them on an IP medium. Other messages are
  ignored, as ICMPv4's are until the path-MTU patch.
- **Source address.** A connection with no local address chooses one as
  smoltcp's `get_source_address_ipv6` does, by RFC 6724's rules. Its
  quirks are kept and documented at the definition. One is that it falls
  back to `::1` when the interface has no IPv6 address. Where smoltcp
  asserts that the destination is specified, the port stays total: `connect`
  refuses an unspecified destination before the address is chosen.
- **Outgoing packets.** These have a hop limit of 64 and a flow label of 0,
  as in smoltcp.

Left out: fragmentation and reassembly, extension headers other than
hop-by-hop, jumbograms, neighbour discovery, SLAAC and MLD. A medium-ip
link needs none of them.

**Proofs.** The wire format gets what IPv4's has:

- `Ipv6Repr.parse_emit`;
- `Ipv6Repr.parse_payload_size`, at most 65,535 bytes, since the payload
  length field is 16 bits and jumbograms are left out;
- `TcpRepr.parse_emit` and `TcpRepr.received_of_parse` for segments
  carried by either family;
- `Icmpv6Repr.parse_emit` for echo and the error messages sent.

`process` steps still take `received` segments. PROOF_DEBT's "segments as
an IPv4 packet carries them" becomes "segments as an IP packet carries
them", and it is discharged for both families. The step invariants are
restated over `IPAddr` and otherwise unchanged.

**The oracle records a second feature set.** `oracle/generate.py` takes the
feature set as an argument. It records the IPv4 vectors as now, into
`Tests/vectors/tcp`, and the same tests with `proto-ipv6` in place of
`proto-ipv4` into `Tests/vectors/tcp-ipv6`. `--check` checks both. The
format is unchanged, but `Tests/Vectors.lean` parses IPv6 addresses
(`fe80::1`, `[fe80::1]:80`, `fe80::1/64`). The tests that compile under
each set are recorded, and `oracle/README.md` lists any that differ. ADR
0006 is extended, not replaced. smoltcp's IPv6 wire tests join its IPv4
ones in `lake test`.

**The socket API does what Lean's own sockets do**, since `Std.Async.TCP`
wraps the OS's sockets (ADR 0004). They were probed with Lean v4.37.1 on
macOS (Darwin 27) and on Linux (7.0, `net.ipv6.bindv6only` 0). Lean's
sockets are dual-stack: `Std.Async.TCP` has no IPv6-only option, and
libuv leaves `IPV6_V6ONLY` off.

| Case | macOS | Linux | smollet |
|---|---|---|---|
| Server on `[::]`, IPv4 client | Accepted; the accepted socket's names are IPv4-mapped | Same | Same |
| Server on `0.0.0.0`, IPv6 client | `ECONNREFUSED` | Same | Same |
| Server on `[::1]`, client to `127.0.0.1` | `ECONNREFUSED` | Same | Same |
| Server listening unbound | Bound to `0.0.0.0`, IPv4 only | Same | Same |
| Client to `[::ffff:a.b.c.d]` | Connects over IPv4; the client's names are IPv4-mapped, the server's are not | Same | Same |
| Client bound to IPv4, connecting to IPv6 | `EAFNOSUPPORT` | Same | Same |
| Client bound to IPv6, connecting to IPv4 | `EAFNOSUPPORT` | `EINVAL` | `EAFNOSUPPORT` |
| `0.0.0.0` and `[::]` on one port | `[::]` second binds; `0.0.0.0` second fails with `EADDRINUSE` | `EADDRINUSE` either way | `EADDRINUSE` either way |
| `127.0.0.1` and `[::]` on one port | Both bind, either way | `EADDRINUSE` either way | `EADDRINUSE` either way |
| `127.0.0.1` and `[::1]`, or `0.0.0.0` and `[::1]`, on one port | Both bind | Same | Same |

Where the two differ, smollet takes one rule from each:

- **Port conflicts follow Linux.** A server on `[::]` holds its port on
  every address of both families, whichever binds first. macOS's rule
  depends on the order of the binds and is not symmetric.
- **The errno follows macOS.** A client bound in one family that connects
  to the other raises `EAFNOSUPPORT`, in both directions. ADR 0009
  likewise takes its errors from Lean's sockets on macOS.

Before a socket is bound, ADR 0009 stands: `getSockName` gives
`0.0.0.0:0`, where both OSes raise `EBADF`.

IPv4-mapped addresses exist only in the socket API. The engine and the wire
carry IPv4: a connection to `[::ffff:a.b.c.d]` is an IPv4 connection, and
the slot records that its names are reported mapped. smoltcp's listen
endpoint with no address accepts SYNs of both families, and the engine
keeps that. Which families a server takes is recorded by the interface's
listener, not by the engine's socket, so the engine stays smoltcp's.
Cases the probe did not cover, such as a server bound to an IPv4-mapped
address, are settled the same way when the socket API is written.

**The cases the first probe left out** were probed when the socket API was
written, with the same Lean on the same two OSes. In every port conflict
below, and in the table above, both binds succeed, since `Server.bind`
enables address reuse; the second `listen` is what fails.

| Case | macOS | Linux | smollet |
|---|---|---|---|
| Server on `[::ffff:a.b.c.d]` | Takes IPv4 clients of `a.b.c.d` and refuses IPv6 ones (`ECONNREFUSED`); its names and its accepted sockets' are IPv4-mapped | Same | Same |
| Server on `[::ffff:0.0.0.0]` | Takes IPv4 clients alone, its accepted sockets' names IPv4-mapped; named `[::]` | Same, but named `[::ffff:0.0.0.0]` | As Linux |
| Client bound to `[::]`, connecting to `[::ffff:a.b.c.d]` | Connects over IPv4; its names are IPv4-mapped | Same | Same |
| Client bound to `[::ffff:a.b.c.d]` | Named IPv4-mapped; connects to IPv4-mapped addresses; `EAFNOSUPPORT` for IPv6 or IPv4 ones | `EAFNOSUPPORT` for IPv6 ones, `EINVAL` for IPv4 ones | As macOS |
| Client bound to `[::ffff:0.0.0.0]` | Named `[::]`; connects to IPv4-mapped addresses; `EAFNOSUPPORT` for IPv6 ones | Named `[::ffff:0.0.0.0]`; otherwise the same | As Linux |
| Client bound to `[::1]`, connecting to `[::ffff:a.b.c.d]` | `EAFNOSUPPORT` | `ENETUNREACH` | `EAFNOSUPPORT` |
| Binding `[::ffff:a.b.c.d]` where the host lacks `a.b.c.d` | `EADDRNOTAVAIL` | Same | Same |
| Client to `0.0.0.0`, `[::]` or `[::ffff:0.0.0.0]` | Connects to the host's own loopback address | Same | `ENETUNREACH` |
| Client refused over IPv6, then connecting over IPv4 | `EISCONN` | `ECONNABORTED` | `EAFNOSUPPORT` |
| `[::ffff:127.0.0.1]` and `127.0.0.1`, or itself, on one port | `EADDRINUSE` either way | Same | Same |
| `[::ffff:127.0.0.1]` and `[::]`, or `0.0.0.0`, on one port | Both listen | `EADDRINUSE` either way | `EADDRINUSE` either way |
| `[::ffff:0.0.0.0]` and `0.0.0.0` on one port | `EADDRINUSE` either way | Same | Same |
| `[::ffff:0.0.0.0]` and `[::]` on one port | `[::ffff:0.0.0.0]` second listens; `[::]` second fails with `EADDRINUSE` | `EADDRINUSE` either way | `EADDRINUSE` either way |
| `[::ffff:0.0.0.0]` and `127.0.0.1` on one port | Both listen | `EADDRINUSE` either way | `EADDRINUSE` either way |
| `[::ffff:127.0.0.1]` or `[::ffff:0.0.0.0]`, and `[::1]`, on one port | Both listen | Same | Same |
| `[::]` and `[::1]` on one port | Both listen | `EADDRINUSE` either way | `EADDRINUSE` either way |

Linux's conflicts all follow one rule, which smollet takes: two servers on
one port conflict when the addresses they take overlap, where `[::]`
takes every address of both families, `0.0.0.0` and `[::ffff:0.0.0.0]`
every IPv4 address, and an address itself, an IPv4-mapped one being its
IPv4 address. The errno rule settles the client bound to `[::1]`. The
maintainer decided the rest, which neither rule settles:

- **A socket bound to `[::ffff:0.0.0.0]` is named so, as on Linux.**
  macOS's `[::]` names a dual-stack socket, and this one takes IPv4 alone.
- **An unspecified destination is refused.** `[::]` and
  `[::ffff:0.0.0.0]` raise `ENETUNREACH`, as `0.0.0.0` already does:
  smoltcp's `connect` refuses an unspecified address, and a stack need not
  have a loopback address to stand in for it.
- **A socket keeps its family**, from its first bind or the first connect
  that starts a connection, as an OS makes a descriptor with its family.
  A bind or connect that fails at once leaves it without one, where
  libuv's descriptor would already have a family. ADR 0009 lets a refused
  socket connect again; in the other family that raises `EAFNOSUPPORT`,
  by the errno rule. Lean's sockets refuse any second connect.
- **A stack with no IPv6 address raises `ENETUNREACH` for an IPv6
  destination**, as an OS with no route does. smoltcp's
  `get_source_address_ipv6` falls back to `::1`, which is not the
  interface's address, so the connection would vanish unsent and `connect`
  would fail with `ENOTCONN`.

## Consequences

- The core's public types change: `Endpoint.addr`, `ListenEndpoint.addr`,
  `Cidr` and `Stack.Config.addresses` take `IPAddr`. Before 1.0 this is a
  minor-version change. Code using the socket API is unaffected, as it
  already passes `SocketAddress`.
- M4's and M5's theorems are stated over `IPAddr` from the start.
- `lake test` replays about twice as many vectors.
- `examples/tun` and the benchmark gain IPv6 runs, and CI tests the
  example against Linux's IPv6 stack.
- smolnet's path-MTU patch can be ported whole, with both its ICMPv4 and
  its ICMPv6 halves.
