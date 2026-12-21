# ADR 0015: the interface knows its link is a loopback link

## Status

Accepted. Fixes #71 and #73. Replaces the choice #59 made, and PR #68
recorded in AGENTS.md: that holding `::1` is what makes an interface a
loopback one.

## Context

RFC 4291 §2.5.3:

> The loopback address must not be used as the source address in IPv6
> packets that are sent outside of a single node. An IPv6 packet with a
> destination address of loopback must never be sent outside of a single
> node and must never be forwarded by an IPv6 router. A packet received
> on an interface with a destination address of loopback must be dropped.

and RFC 4007 §6: "the unicast loopback address, ::1, may not be assigned
to any interface other than the loopback interface".

smoltcp 0.14.0's interface does not know what its link is. It takes any
packet to `::1`, and answers one from `::1`. `Link.loopback`, the link
that delivers a stack's packets back to it, is the one link where `::1`
belongs, so a fix had to tell a packet that looped back from one that came
from the link. #59 weighed two ways:

- **Holds `::1`**: an interface that holds `::1` is a loopback interface.
  PR #68 took this. `Interface.loopbackAllowed` takes a packet to `::1`
  only if the interface holds `::1` and the packet comes from one of its
  own addresses, and `icmpv6Reply` answers nothing from `::1` to an
  address the interface does not hold.
- **A loopback flag**: the link says it is a loopback link, and the
  interface takes `::1` only there.

The first was the smaller change, with no new field. It leaves two gaps
(#71): a packet from the link whose source is `::1` is answered, to `::1`,
and a host on the link that forges one of the interface's addresses as its
source reaches `::1`. An interface that holds `::1` beside real addresses,
as smoltcp's test `setup` does, cannot close either, because nothing on it
says which packets looped back. Nor does it stop a connection sending from
`::1` onto the link when source selection chooses it (#72).

## Decision

**The link says whether it is a loopback link.** `Link` gains
`isLoopback : Bool := false`, which `Link.loopback` sets. `Stack.new`
copies it into `Interface.loopbackLink`, which defaults to false as
smoltcp's interface has no such notion. The field is not named
`Link.loopback`, which is the function that makes the link.

**On any other link, `::1` neither arrives nor leaves.**

- `processIpv6` drops a packet whose source or destination is `::1`,
  before its hop-by-hop header, so no error answers it
  (`loopbackAllowed`).
- Nothing is sent from `::1` or to it: `Interface.sendable`, beside the
  MTU check at both exits (`ingress`'s reply and `egress`), drops such a
  packet, as a packet too long for the MTU is dropped, without telling
  the socket. This catches a segment whose source `Context.sourceAddress`
  chose as `::1` (#72), which remains a bug to fix at its source; this is
  the backstop.
- `Stack.new` refuses the address `::1` on such a link, with a
  `userError`, as RFC 4291 §2.5.3 says `::1` "must not be assigned to any
  physical interface". The interface itself does not refuse it, so tests
  can still run on smoltcp's `setup`, which holds `::1` on a link that is
  not a loopback link.

**On a loopback link, `::1` is taken as before.** A packet to `::1` is
taken only by an interface that holds `::1`, and only from one of its own
addresses. Every packet the stack sent itself passes, so the source test
changes nothing for them; it is kept so that a loopback interface still
holds `::1` before it takes it, as an IPv4 interface takes 127.0.0.1 only
if it holds it. `icmpv6Reply`'s guard stays too: an interface with no IPv6
address answers nothing from `::1`, on either kind of link.

**IPv4 is left for #78.** RFC 1122 §3.2.1.3 (g) says 127/8 "MUST NOT
appear outside a host", and the interface takes it from the link today.
The flag is named for the link, not for `::1`, so that fix can use it. It
changes smoltcp's ported IPv4 tests, which send from and to 127/8 on
`setup`, so it is its own PR, as AGENTS.md asks of each fix.

## Consequences

- #71 is fixed: on a link that is not a loopback link, a packet from
  `::1`, and one to `::1` with a forged source, are dropped.
- A stack that reaches itself over `::1` must be on `Link.loopback` and
  hold `::1`. A custom link that loops back must set `isLoopback`.
- A configuration that gave `::1` to a stack on any other link, which
  RFC 4007 forbids, now fails in `Stack.new`.
- The interface's tests that ran `::1` traffic on `setup` treated it as a
  loopback interface. They now run on `{ setup with loopbackLink := true }`,
  and on `setup` the same packets are dropped.
- No vector step changes: the engine does not look at the link.
