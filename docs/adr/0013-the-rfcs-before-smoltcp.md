# ADR 0013: the RFCs before smoltcp

## Status

Accepted. Supersedes ADR 0002's behavioural reference where an RFC
speaks, and its consequence that fidelity to smoltcp is a goal in its own
right. Amends ADR 0003's refinement. ADR 0002 stands for the oracle, the
staged baseline and pristine sources. ADRs 0010 and 0011 were the first
two departures; this ADR makes them the rule, not the exception.

Amended 2026-12-28 (#140): a change that only strengthens a proved property,
as its issue asks, needs no ADR.

## Context

ADR 0002 made smoltcp 0.14.0 the behavioural reference: smollet keeps its
states, timers, options and the RFC corners it cuts, so that smoltcp can
serve as an oracle. AGENTS.md followed from it: keep smoltcp's bugs,
document them, pin them with a test and file an issue; fixing one departs
from smoltcp and needs an ADR. ADR 0003 planned for refinement (M4) to
encode smoltcp's deviations from RFC 9293 as named relaxations.

That served while smollet had no stack of its own: the vectors gave the
engine a precise target, and every difference from smoltcp was a bug in
the port. smollet now has a working stack over both families, and its
proofs describe what it does. Keeping smoltcp's bugs now means proving
that smollet has them.

Two departures were made under the old rule, each because smoltcp's
behaviour broke an invariant milestone 3 proves (ADR 0010, ADR 0011).
Four smoltcp bugs are kept and filed:

- #35: closing in SYN-RECEIVED takes the ACK of our SYN for the ACK of a
  FIN never sent, so the FIN is never sent.
- #27: a receive buffer of 2³⁰ bytes gets window scale 15, past RFC 7323's
  limit of 14.
- #48: `has_solicited_node` compares the last 16 bits alone, so the
  interface takes foreign unicast destinations for its own.
- #50: four ways the ICMPv6 errors depart from RFC 4443 and RFC 8200.

## Decision

**The RFCs come before smoltcp.** Where an RFC that smollet implements
speaks, smollet does what it says, whatever smoltcp does. Those RFCs are
RFC 9293 and the ones it and the ported code rely on: among them RFC 791,
792, 1122, 4443, 5681, 6298, 6528, 7323 and 8200. The requirement levels
are RFC 2119's:

- **MUST and MUST NOT** are kept. Where smoltcp breaks one, that is a bug
  in smollet to fix.
- **SHOULD and SHOULD NOT** are kept unless there is a recorded reason not
  to, given in the issue and at the definition.
- **MAY, and what the RFCs leave open**, keep smoltcp's choice: its
  timers, defaults and algorithms where the RFCs allow them.

A bug that breaks no RFC text but is wrong by any reading, such as a
counter that overflows or state that disagrees with itself, is fixed as
well.

**smoltcp stays the reference for the rest.** New code is still ported
from pristine smoltcp 0.14.0 and keeps its behaviour wherever the RFCs
allow it, so that the vectors and smoltcp's tests keep their value.
smolnet's patches still come later, in order (ADR 0002, ADR 0005), and
are held to this rule as each lands.

**A fix needs an issue, not an ADR.** A change that brings smollet in
line with an RFC needs an issue that quotes the RFC text and says what
smoltcp does, and a PR that fixes it, pins it with a test and states the
wire-visible change in RELEASE.md. An ADR is still needed for:

- keeping a departure from an RFC for good, not only until it is fixed;
- a choice the RFCs leave open where smoltcp's will not do;
- a change to the socket API, or to what a proved invariant states.

A change that only strengthens a proved property, and which its issue asks
for, needs no ADR.

Whether to report a bug upstream is decided for each, as before.

**The vectors stay, with their departures listed.** The vectors remain
the regression suite and are still recorded from smoltcp. A fix that
changes what a step does is listed, in one place in `Tests`, with the
vector set, the vector, the socket and the step, the issue, and what
smollet sends or holds there instead. The replay checks a listed step
against its entry, so it is still checked, and fails an entry whose step
no longer differs from smoltcp, so the list holds every departure and
nothing else. The replay counts are then exact except for the listed
steps.

**Refinement lists what is kept.** M4's relaxations (ADR 0003) are the
departures from RFC 9293 that smollet keeps: SHOULDs with a recorded
reason, and departures kept for good by an ADR. Where M4 finds a
departure it does not cover, it is filed and fixed under this rule, or
kept by an ADR and listed. smoltcp's `CLOSE_DELAY` of 10 s in place of
2MSL is the first such case for M4 to settle.

## Consequences

- #35, #27, #48 and #50 can be fixed, each in its own PR, and come before
  M4: #35 first, since refinement would meet it in SYN-RECEIVED, then #27,
  then #48 and #50 in the IPv6 layer. Their pinning tests change from
  pinning smoltcp's behaviour to pinning the RFC's.
- smollet and smoltcp will differ on the wire. Each difference is stated
  in RELEASE.md and, where a vector shows it, in the list of departures.
- The vectors can no longer be the whole definition of correct, and
  nothing reaches the list of departures unless a test pins the RFC's
  behaviour.
- AGENTS.md's porting rules change to match: port from smoltcp, keep its
  behaviour where the RFCs allow it, and fix it where they do not.
