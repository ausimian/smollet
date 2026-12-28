# ADR 0017: refinement against RFC 9293's event processing

## Status

Accepted. Designs milestone 4 (ADR 0005), tracked in #94. Amends ADR
0003's refinement: the list of relaxations is proved sufficient and
tested for necessity, rather than "machine-checked to be complete". ADR
0013 stands: what the relaxations may hold is what it lets smollet keep.

Amended in M4's first slice: urgent data is left out of the spec, as it
is out of the engine, and so is not a relaxation (below, and ADR 0018).

Amended in M4's second slice: a labelled step shows a list of labels,
and a refused call is a labelled step too; `Spec.follow` takes the
relaxations and the successors to keep; the spec allows RFC 793's RST
check beside RFC 5961's, as the engine makes it; three relaxations join
the list (ADR 0019, ADR 0020, ADR 0021) (below).

Amended in M4's third slice: four relaxations join the list (ADR 0022 to
ADR 0025); the spec keeps a closed connection's unread octets, and lets
the RST of an abandoned connection carry an ACK and a window; and STATUS
is in scope, by a theorem of its own (below).

Amended in M4's fourth slice: SND.NXT is the ISS until our SYN goes, and
`Refines` relates the open's origin in SYN-SENT, RCV.WND in LISTEN and
the window scales before the connection is synchronized (below).

Amended after a review of the spec: a keep-alive goes only with no data
outstanding, and our SYN sent again offers the same window scale; an RST is
tested by its sequence number alone (#128); and our FIN counts against the
peer's window (#130) (below).

Amended before M4's fifth slice: a FIN just past the receive window is taken, as
a relaxation (ADR 0027), and `Refines` lets RCV.NXT pass the window's edge for it
(below).

Amended in M4's fifth slice: six step invariants join the ten that `Refines`
includes (below).

Amended before M4's sixth slice: a SYN,ACK sent again may offer 65,535 octets
whatever was offered before it (#150) (below).

Amended in M4's sixth slice: two more step invariants join, about the timers,
and `Socket.refines` is proved (below).

## Context

ADR 0003 makes refinement the showcase: the engine refines an abstract
RFC 9293 state machine, with each departure a named, documented
relaxation. ADR 0013 narrows the relaxations to the departures smollet
keeps: SHOULDs with a recorded reason, and departures an ADR keeps for
good. Neither ADR says what the machine is, how a step of the engine
meets a step of it, or what "complete" means as a theorem.

M3 proved ten step invariants of every engine step. They are about the
engine's arithmetic and bookkeeping, not a functional specification
(`PROOF_DEBT.md`): rewinding SND.NXT on a fast retransmission, or queuing
a byte that never arrived, breaks none of them. Until now the replays
against smoltcp caught such bugs. Since ADR 0013 smoltcp is no longer the
definition of correct, and nothing yet states what the engine does in
terms of the RFC.

RFC 9293 §3.10 describes TCP as an endpoint responding to events: the
user calls OPEN, SEND, RECEIVE, CLOSE, ABORT and STATUS; SEGMENT ARRIVES;
and the USER, RETRANSMISSION and TIME-WAIT timeouts. It also gives itself
room:

> The processing depicted in this section is an example of one possible
> implementation. Other implementations may have slightly different
> processing sequences, but they should differ from those in this section
> only in detail, not in substance.

Elsewhere the RFC leaves much open: when to send, how much, when to
acknowledge (§3.7.4, §3.8.6), and the timers' values (§3.8.1). A
specification that fixed these would be smoltcp's, not the RFC's.

Five things about the engine shape the design:

- `Socket.Step` (`Smollet/TCP/Step.lean`) relates a socket to the next
  and drops the rest: the event, the segment that arrived, the segment
  sent and what a user call returned. A refinement needs all of them.
- The engine did not keep all of the RFC's variables. It kept no SND.WL1
  or SND.WL2, and took the peer's window from every acceptable segment;
  since #86 it keeps them (`sndWl1`, `sndWl2`). After a retransmission
  timeout `runTimers` rewinds `remoteLastSeq` to SND.UNA. Since #85 the
  socket also keeps the highest sequence number sent (`sndMax`), which
  it never rewinds.
- Some steps have no RFC event: `bind`, `reset`, the setters, and
  `prepare` without `afterSend`, which the interface keeps when it has no
  room to send.
- Some RFC events happen across two steps. `abort` moves to CLOSED, and
  the RST goes at the next `dispatch`. A reply to a segment goes with
  `process`, but a delayed ACK goes with a later `dispatch`.
- The TIME-WAIT delay was smoltcp's `CLOSE_DELAY` of 10 s. RFC 9293
  §3.6.1 (MUST-13): "When a connection is closed actively, it MUST
  linger in the TIME-WAIT state for a time 2xMSL", and §3.4.2: "For this
  specification the MSL is taken to be 2 minutes." ADR 0013 named this
  the first case for M4 to settle. It is now settled (below).

## Decision

**The specification is RFC 9293 §3.10, written as a relation.** A new
module, `Smollet.Spec.Rfc9293`, defines the abstract
machine. It imports `Smollet.Seq` and `Smollet.Time`, not the engine.
Each clause cites the RFC's section, and its requirement ID (MUST-n,
SHLD-n, MAY-n) where Appendix B gives one. Where the RFC leaves a choice
open, the relation allows every choice. It is written for clarity, not
speed: nothing at run time calls it.

Its parts:

- **The TCB.** The state, and §3.3.1's variables: SND.UNA, SND.NXT,
  SND.WND, SND.WL1, SND.WL2, ISS, RCV.NXT, RCV.WND and IRS. SND.UP and
  RCV.UP are left out, since smollet keeps no urgent data (ADR 0018).
  Also kept: the endpoints, the send MSS and window scales (RFC 6691,
  RFC 7323), the bytes queued to send from SND.UNA, the bytes received
  and not yet read, the segments held out of order (SHLD-31), whether a
  FIN is queued, and the instants the timers count from.
- **Sequence numbers wrap**, as in §3.4. The spec uses `SeqNum` with
  `slt` and `sle`, and its lemmas carry the "within 2³¹" hypotheses that
  M3's already do. The RFC's tests, and M3's lemmas, are stated over
  wrapped numbers. Unwrapped positions would make byte streams easier to
  state, and M5 may add them to the spec without changing the engine.
- **Segments** are the RFC's: SEG.SEQ, SEG.ACK, SEG.LEN, SEG.WND, the
  control bits and the text, with the MSS and window-scale options.
  `Seg.ofRepr` maps a `TcpRepr` onto one, in a bridge module of its own
  (`Smollet.Spec.OfRepr`), so that the spec imports no wire format. `TcpRepr.parse`
  rejects a segment with more than one of SYN, FIN and RST, so the engine
  never sees one. What the interface does with such a segment is outside
  M4.
- **Events** are §3.10's, with what they return: OPEN (active or
  passive), SEND, RECEIVE, CLOSE, ABORT, STATUS, SEGMENT ARRIVES, and a
  timeout at an instant. STATUS changes nothing. It is kept because it
  reports the state (§3.9.1.5), which the socket API also shows. Some
  departures can be seen only through it (below).
- **A label determines the next step.** `Spec.next rs t l`
  gives the finite list of TCBs the spec may reach from `t` on label
  `l`. The step relation is membership in that list. The RFC's choices
  are about what may be sent, and a label names the segment sent, so a
  list is enough. This makes the spec executable, and it makes a
  universal claim checkable: no step of a stricter spec allows a trace.
  The alternative was a `Prop` relation with a separate checker proved
  equal to it. That is two definitions to keep in step, where this ADR
  wants one.
- **Sending is decoupled from events.** Where §3.10 says "send" in
  answer to an event, the spec records that a segment is owed. A
  separate send step emits a segment the TCB allows: an owed one, data
  from the send queue within SND.WND, a retransmission of anything from
  SND.UNA up to SND.NXT, a window update, a keep-alive or a zero-window
  probe. This covers `abort`'s deferred RST, the delayed ACK, and an
  interface with no room to send. Because M4 is safety only (ADR 0003),
  an owed segment that never goes looks like one the network lost. That
  it does go is a liveness property, out of scope.

  So the spec cannot see a segment sent late. A departure that only
  delays a segment shows, if at all, through STATUS or a user call's
  result. ADR 0014's departure is of this kind: its FIN goes one round
  trip late, and in the meantime STATUS reports SYN-RECEIVED where the
  RFC's state is FIN-WAIT-1.

**The engine gets labelled steps.** `Socket.LStep s ls s'`
(`Smollet.TCP.LStep`) is `Socket.Step` with the labels it shows: the
user call and its result, the segment that arrived and any reply, a
timeout and the segment sent after it, or none. One step can show none,
one or two events, so `ls` is a list of `Spec.Label`s, each carrying
`cx.now`, or the instant of a call that takes no `Context`. A call that
fails leaves the socket as it was, and so is no `Step`, but what it
returned is an event the spec must allow: it is an `LStep` with `s' =
s`. One theorem, `LStep.toStep`, gives a `Step`, or that the socket did
not change, so that every M3 invariant holds along labelled steps
(`LStep.preserves`). Another, `Step.toLStep`, that every `Step` is some
`LStep`, keeps the two lists of steps in step.

A label is what the step was given and returned: the call, the
segments, the octets, and whether a call succeeded. The spec, not the
label, says which are allowed. The engine's errors are coarser than the
RFC's (`invalidState`), so a refused call's error is chosen by the
state, as the one the RFC gives there: the check shows whether a call
was refused, not which error it gave. Where the RFC refuses nothing, as
for a SEND before ESTABLISHED, which it queues, the label carries the
RFC's refusal, "connection illegal for this process", so that the check
shows the departure. `reset`, and a connection whose local address is
gone, are labelled USER TIMEOUT, which the spec allows in every state, so
the check cannot show a connection dropped that way.

**The refinement is a forward simulation through a relation.** The
headline theorem, `Socket.refines`, says: if `Refines s t`
and `LStep s ls s'`, then there is a `t'` with `Refines s' t'` that the
spec reaches from `t` in one step for each of the labels `ls`, in order
(`Spec.Steps`), and none if `ls` is empty. The
initial socket and the initial TCB are related (`Socket.refines_new`).
It assumes a transmit buffer of at most 2³⁰ bytes and an assembler with
room for a range, which no step changes.

`Refines` is a relation, not a function of the socket, because the spec
keeps what the engine does not: the segments it owes (above), which the
engine may have sent already or not yet built. SND.WL1 and SND.WL2 are
`sndWl1` and `sndWl2` (#86). SND.NXT is `sndMax`, the highest sequence
number sent (#85), and `remoteLastSeq`, where sending resumes, lies
between SND.UNA and it. **No ghost field is added to `Socket`.** The
rest of the map follows the field comments: `localSeqNo` is SND.UNA,
`remoteWinLen` is SND.WND, RCV.NXT is `remoteSeqNo` plus the queued
data, and RCV.WND comes from `advertisedEdge` (ADR 0010).

`Refines` includes `Socket.invariants`, so the M3 proofs supply the
facts that the simulation proofs need. The refinement assumes what M3's
proofs assume: segments that are `received`, and a transmit buffer of at
most 2³⁰ bytes.

**Steps with no RFC event stutter.** `bind`, the setters, and a
`prepare` that sends nothing and leaves the TCB alone take the spec
nowhere. `reset` and the timeout in `runTimers` meet the spec's timeouts
and ABORT. A `prepare` whose timers rewind `remoteLastSeq` meets no spec
step, since SND.NXT is `sndMax`, which does not move. The send that
follows is a retransmission, which the spec allows.

**What the spec leaves open, it allows.** The spec does not check:

- when to send, Nagle's algorithm (SHLD-7), silly window syndrome
  avoidance, and when to acknowledge (SHLD-18). These are rules about
  timing, and the relation allows any send the TCB permits;
- congestion control (RFC 5681) and the retransmission timer's value
  (RFC 6298). The spec allows any send within SND.WND. These RFCs can be
  added later, by their own ADR, as a narrower send rule;
- RFC 7323's timestamps and PAWS, and RFC 2018's SACK. The spec accepts
  any timestamp or SACK option and checks none.

The spec states the rest of §3.10 as the RFC does, including
§3.10.7's acceptability test, RST and SYN processing, and the ACK and
window rules. RFC 5961's challenge ACKs are covered too: RFC 9293
§3.10.7.4 includes them, and MAY-12 allows its data-injection check.
Where the engine's order differs from the RFC's, slice 2 shows whether
the difference is "in detail" or "in substance". For example,
`processPhases` checks the ACK (`checkAck`) before the sequence number
(`trimToWindow`), and §3.10.7.4 checks them the other way round.

A few choices the RFC leaves open are narrowed, where allowing the
others would take machinery no engine step could use. The module's
documentation lists each: RFC 5961's SYN check is taken rather than RFC
793's, a FIN that arrives after a hole is never held, our SYN
carries no data (RFC 7413), and TIME-WAIT is never reopened by a new SYN
(MAY-2). Narrowing only strengthens what `Socket.refines` says, and
if the engine makes one of the other choices, slice 2's check shows it.

**Relaxations are named and enabled one by one.** `Spec.Relaxation`
is an inductive type. Each constructor's documentation cites
the RFC text it relaxes and the ADR or issue that keeps the departure.
The spec's step relation takes a list of relaxations, and a relaxed
clause applies only when its relaxation is in the list.
`Spec.kept : List Relaxation` is the list smollet keeps,
and `Socket.refines` is stated against `Spec.Step kept`.

"Complete" means two things:

- **Sufficiency is proved.** `Socket.refines` shows that every
  behaviour of the engine is the RFC's plus the kept relaxations.
- **Necessity is tested.** Each kept relaxation has a witness: a
  sequence of engine steps whose labels `Spec.Step kept` allows and
  `Spec.Step (kept.erase r)` does not. Because `Spec.next` lists every
  successor, "does not" is a finite search. `lake test` checks each
  witness and fails if a relaxation is no longer needed, as
  `Tests/Departures.lean` fails a stale entry. A witness may be proved by
  `decide` where the kernel can evaluate it. `native_decide` stays banned
  (ADR 0003), so the rest stay tests.

The list starts with what ADR 0014 keeps:

- **A close in SYN-RECEIVED waits for the ACK of our SYN** (ADR 0014),
  against §3.10.4's "form a FIN segment and send it, and enter
  FIN-WAIT-1 state". The relaxed CLOSE clause keeps SYN-RECEIVED with
  the close queued. The ACK of our SYN then leads to FIN-WAIT-1, and a
  FIN that comes with it leads to LAST-ACK. That makes two differences
  from the RFC, and each has a witness:
  - **While the close waits.** STATUS reports SYN-RECEIVED where the RFC
    is in FIN-WAIT-1. The witness is `close` in SYN-RECEIVED, then
    STATUS.
  - **When the peer's FIN comes first.** It arrives with the ACK of our
    SYN, before our FIN has gone, and smollet moves to LAST-ACK. The RFC
    has already sent its FIN, so it is in FIN-WAIT-1, and §3.10.7.4's
    FIN step there says: "If our FIN has been ACKed (perhaps in this
    segment), then enter TIME-WAIT ...; otherwise, enter the CLOSING
    state". So the RFC enters CLOSING and then TIME-WAIT, where smollet
    enters LAST-ACK and then CLOSED. TIME-WAIT falls to the peer, which
    closed first on the wire, so the exchange stays consistent. The
    witness is `close` in SYN-RECEIVED, then a segment with FIN that
    acknowledges our SYN, then STATUS, which reports LAST-ACK.

The second slice's check added three, each witnessed by an engine trace
from `Socket.new` that `Spec.kept` follows and `kept.erase r` does not:

- **SYN-RECEIVED checks the ACK before the sequence number** (ADR 0019),
  as §3.5.2 gives the reset, against §3.10.7.4's first step.
- **Text on a SYN,ACK is dropped** (ADR 0020), against §3.10.7.3's
  "continue processing at the sixth step".
- **The peer's MSS has a floor** (ADR 0021): an MSS option below 48 is
  taken as 48, and one of 0 as absent, against MUST-16.

The third slice added the four that the user calls meet, each witnessed
in the same way:

- **Unread octets outlast the connection** (ADR 0022), against §3.10.3's
  "connection closing" in CLOSING, LAST-ACK and TIME-WAIT, and against
  the TCB's deletion.
- **Abandoning a connection sends an RST** (ADR 0023), where §3.10.4,
  §3.10.5 and §3.10.8 delete the TCB and send nothing.
- **An active OPEN in LISTEN is refused** (ADR 0024), against §3.10.1's
  change "from passive to active".
- **An ACK after a zero-window probe goes before the probe's octet** (ADR
  0026), where §3.10.7.4 sends it at SND.NXT.
- **A FIN just past the receive window is taken** (ADR 0027), where
  §3.10.7.4 refuses its segment or trims it off.
- **SEND and RECEIVE are refused before ESTABLISHED** (ADR 0025), where
  §3.10.2 and §3.10.3 queue them.

**`CLOSE_DELAY` (settled: fixed, #89).** MUST-13 made this a bug under
ADR 0013, unless an ADR kept it. The maintainer chose to fix it, so it
is not a relaxation.

- **Chosen: fix it.** TIME-WAIT lasts 2×MSL with the RFC's MSL of
  2 minutes (`Smollet.TCP.msl`, `closeDelay`). A TIME-WAIT socket then
  holds its slot and port for 4 minutes rather than 10 s. A stack that
  opens many connections in a row to one peer would exhaust its
  ephemeral ports sooner. The RFC's own ways to shorten TIME-WAIT,
  reopening from it on a new SYN (MAY-2) and the timestamp-based method
  SHLD-4 recommends, could follow later.
- **Not chosen: keep 10 s** as a relaxation, by an ADR that states why,
  for example that smollet's links are short-lived.

**Urgent data (settled: kept, #87).** The wire format ignores URG and
the urgent pointer on receipt and sends them as zero
(`Smollet.Wire.TCP`). MUST-30 asks for "support for urgent pointer", and
SHLD-13 tells new applications not to use it. ADR 0018 keeps the
departure. This ADR first listed it as a relaxation, with a witness: a
segment with URG set followed by a RECEIVE, which reports no urgent
condition. That witness needs a spec that signals urgent data, and so
keeps RCV.UP and the URG bit, only for the relaxation to turn them off;
and no engine label could show it, since `TcpRepr` drops URG. So the
spec leaves urgent data out, as it leaves out PUSH, timestamps and SACK:
`Spec.Seg` has no URG, the TCB no SND.UP or RCV.UP, and a RECEIVE
reports no urgent condition. It is not a relaxation, and has no witness.

**Scope.** One engine socket, over every step `Socket.Step` lists. Left
out:

- the interface: §3.10.7.1's segments for a connection that does not
  exist, the listeners and backlog of ADR 0004, demultiplexing, and
  ICMP (§3.9.2.2);
- how the ISS is chosen. The spec takes it from the step, as the engine
  takes it from `Context.isn`. RFC 6528 is the interface's;
- DiffServ and liveness.

STATUS is in scope, though no engine step shows it: `Socket.state` is a
field, and reading it changes nothing. `refines_status` says that the
state a socket is in is the one the spec's STATUS answers, or in CLOSED
that the connection does not exist.

A socket in LISTEN, and its move to SYN-RECEIVED, are in scope.
`Step.lean`'s "by inspection" claim, that its steps are the only ways
the interface and the socket API change a socket, is inherited and goes
in `PROOF_DEBT.md`.

**Checked before it is proved.** As M1 did for the invariants, the
refinement is checked at run time first. Two functions make it
executable:

- `Spec.seed : Socket → Tcb` (`Smollet.TCP.Refinement`) gives a TCB
  related to a socket. It takes SND.NXT from `sndMax`, and SND.WL1 and
  SND.WL2 from `sndWl1` and `sndWl2` (#86).
- `Spec.follow rs t l keep` chooses, from `Spec.next rs t l`, the first
  successor `keep` accepts, and `Spec.followAll` does so through a list
  of labels, trying every successor at every label. `next` lists more
  than one successor only for a choice no label shows, so the choice is
  made by the socket after the step: the check keeps the TCBs related to
  it. Both are proved to choose only what the spec reaches
  (`Spec.follow_mem`, `Spec.followAll_steps`), and the simulation proofs
  can use the choice as their witness. They take the relaxations, which
  `next` needs, so the signature is not `Tcb → Label → Option Tcb`.

`Tests/Refinement.lean` replays every step of both vector
sets. It seeds each vector's first socket, follows each step's label,
and checks that the result is related to the socket after the step. A
vector's `set` step, which writes fields directly, seeds again. As in
`PROOF_DEBT.md`, 162 steps in each set start from a socket that a test
wrote to break an invariant. `Refines` includes the invariants, so no
TCB is related to those sockets. Those steps are skipped and counted, as
the invariant check counts them. A step the spec rejects is a bug in the
engine, a bug in the spec, or a relaxation. Each is filed, and fixed or
listed under ADR 0013. Engine traces from `Socket.new` witness the
departures no vector shows, through the same labels and relation.

The second slice's check followed 814 of the 835 steps in each set, 819
once the MSS floor was kept, and 822 once CLOSE and `listen` answered
RFC 9293's errors (#102, #103). Of those, 242 show no label: a dispatch
that sends nothing, a setter, or a query that is no step at all. Runs
between seeds are short, most of them a step or none, so the history a
TCB carries (the RSTs owed, MAX.SND.WND, SND.WL1 and SND.WL2) is seldom
checked over many steps; the engine traces carry it further. A seed
took MAX.SND.WND as SND.WND, the widest MAY-12 allows after it, until #99
gave the engine its own (`maxSndWnd`), which `Refines` now relates.

The check changed two of the spec's readings. RFC 793's RST check is
allowed beside RFC 5961's, as RFC 9293 gives RFC 5961's only to stacks
that implement it: an RST whose SEQ is in the window but not at RCV.NXT
may reset the connection. TIME-WAIT's timer restarts where the first
step drops the peer's retransmitted FIN, rather than at the fifth step,
which a FIN before RCV.NXT never reaches; another segment dropped there
may restart it or not. The departures it found are listed in the test,
and `bind`, which in SYN-RECEIVED would have changed whether the
connection came from a passive OPEN, is a step only in CLOSED.

The third slice settled the departures the user calls meet, and in each
set 833 of the 835 steps are now followed. One is rejected, a FIN just
past a zero window (slice 5), and one starts from the socket it leaves.
Two more of the spec's readings changed:

- After an RST the unread octets may be kept for a RECEIVE in CLOSED, or
  flushed: §3.10.7.4's "should be flushed" carries no requirement ID. So a
  deleted TCB may hold octets, and `Refines` relates them to the socket's
  in every state.
- The RST of an abandoned connection may carry an ACK of RCV.NXT, and any
  window, neither of which a peer in a synchronized state reads. (A peer
  in SYN-SENT checks the ACK first.) Its sequence number is exact.
  An RST that answers a segment stays as the RFC gives it.

`Refines` gained two parts that the calls need and the check had not
asked for: nothing is received before ESTABLISHED, and a close is queued
only in SYN-RECEIVED.

The fourth slice changed one more reading. The RFC sets SND.NXT to
ISS + 1 at an OPEN, and at a SYN in LISTEN, as it sends our SYN. The spec
sends the SYN in a step of its own, and had set SND.NXT before it, so that
an ACK of a SYN not yet sent was acceptable. The TCB then took the peer's
window scale with none of its own, and the engine, with `sndMax` still the
ISS, put SND.UNA above SND.NXT. SND.NXT is now the ISS until our SYN goes,
so it is `sndMax` in every state, and such an ACK draws the reset §3.5.2
asks for one that "acknowledges something not yet sent" (#120). The
acceptance tests of SYN-RECEIVED compare with `slt` alone, since with
SND.UNA = SND.NXT an ACK exactly 2³¹ away passes one that mixes it with
`sle`. An abort before our SYN goes sends its RST at the ISS, where #107
had sent it at ISS + 1.

`Refines` gained the parts that SEGMENT ARRIVES in LISTEN and SYN-SENT
needs. The open is known to be active in SYN-SENT, as a simultaneous open
carries it into SYN-RECEIVED. RCV.WND is 0 in LISTEN, as it is in
SYN-RECEIVED until our SYN,ACK goes. And the window scales agree before
the connection is synchronized: ours is the one our SYN offered, once it
has gone, and in SYN-RECEIVED the peer's is the one its SYN offered, with
ours 0 if it offered none. The part for SYN-RECEIVED is proved on entry
here, and slice 5 needs it for the ACK that ends that state.

Before the fifth slice, #152 changed the reading of a SYN in SYN-RECEIVED
after a passive OPEN. Only one in the window returns the connection to
LISTEN. The spec had done so for the peer's own SYN too, when it came again
with text that reaches into the window. The first step's "One could tailor
actual segments ... by trimming off any portions that lie outside the window
(including SYN and FIN)" lets such a SYN be trimmed off and the rest
processed, or the segment be dropped, as the engine does. Either is allowed.

#151 changed the reading of a second FIN at RCV.NXT, after the peer's FIN has
been received. The eighth step says "advance RCV.NXT over the FIN" whatever the
state, and the spec did so, which moved RCV.NXT past the end of the peer's stream
a second time. But "Remain in the CLOSE-WAIT state" fits only a retransmission of
the first FIN, which lies before RCV.NXT. The spec now ignores a second FIN and
processes the rest of its segment. The engine used to drop the segment, and now
does the same.

In TIME-WAIT, a retransmission of the peer's FIN may now restart the timer or
not, like any other segment dropped there. The engine checks a segment's ACK
before its sequence number, so it drops a FIN with a missing or unacceptable ACK
without restarting the timer. The RFC gives "restart the 2 MSL timeout" no
requirement ID. MUST-13, which asks for a TIME-WAIT of 2×MSL, is met either way.

#149 changed the reading of text that overlaps octets already held and disagrees
with them. §3.10 has the segment reconstructed "to contain just the new data",
and the spec kept the octets held. The engine, like smoltcp, writes the new ones
over them. The RFC calls its description "a natural way to think about processing
incoming segments", and gives it no requirement ID. A peer that follows the RFC
never sends two different octets with one sequence number. So the spec now allows
a segment to replace the octets it overlaps, all of them or none.

ADR 0027 settled the last departure the vectors showed, a FIN just past a zero
window. All 835 steps in each set are now followed. `Refines` had asked that
RCV.NXT not be past the edge advertised, and that condition is gone.

Before the sixth slice, #150 changed the window a SYN,ACK may offer. RFC 7323
§2.2 says that the window field in a SYN or SYN,ACK "MUST NOT be scaled", so it
holds at most 65,535. An ACK sent in SYN-RECEIVED is scaled, and with a larger
receive buffer it can offer more. The spec refused a SYN,ACK sent again after
one, as a window that shrinks (SHLD-14). It now allows a SYN,ACK to offer 65,535
whatever was offered before. RCV.WND keeps the furthest edge, and one that offers
less than 65,535 is still held to SHLD-14. The engine did this already.

A review of the spec before slice 5 found two clauses of sending that
allowed too much. Neither was a choice the engine makes.

- An empty keep-alive was allowed with data outstanding, though MUST-26
  asks that keep-alives go "only ... when no sent data is outstanding"
  whether or not they carry an octet. With one octet outstanding,
  SND.NXT − 1 is SND.UNA, so an ACK that goes at SND.UNA after a
  retransmission timeout (#98) passed as a keep-alive.
- Our SYN or SYN,ACK sent again could offer another window scale. RFC 7323
  §2.1 says the scale "is fixed in each direction when a connection is
  opened", without a requirement on the copies of a SYN; the spec now reads
  it as one, since the peer may take any copy. A SYN,ACK in a simultaneous
  open still offers none if the peer's SYN offered none, whatever our SYN
  offered (§2.2).

The review also found the first step of §3.10.7.4 wrong about an RST. The
spec tested it as any segment, by Table 6, and so let one at RCV.NXT with
text be dropped at a zero window. §3.5.3 validates an RST "by checking [its]
SEQ fields", and MUST-66 has it processed "even when the receive window is
zero". The spec now tests an RST by SEG.SEQ alone. The engine made the same
mistake, and is fixed with it (#128).

It also found our FIN left out of the send window's test. §3.4 counts the FIN
in the segment's length, and RFC 7323 §2.4 has "The initial transmission ...
within the window announced by the most recent <ACK>", a MUST. The spec now
counts it. A FIN with no data left before it may be the zero-window probe:
§3.8.6.1 speaks of "at least one octet of new data (if available)", and
without a probe a CLOSE would hang at a zero window. The engine sent its FIN
whatever the window, and is fixed with it (#130).

Slice 5 added six step invariants to the ten `Refines` held. A socket that
breaks one of them can be related to a TCB, and SEGMENT ARRIVES then does what
the spec does not allow. No trace from `Socket.new` reaches such a socket, and
the invariants say so. The spec still follows 835 vector steps in each set.

Slice 6 added two more for the same reason. The close timer runs only in
TIME-WAIT and CLOSED, and the zero-window probe timer only at a zero window.

**Slices**, each its own PR, as in M3:

1. This ADR. The spec module, with the TCB, segments, events,
   `Relaxation` and `kept`. No proofs.
2. `LStep`, `Refines`, and the executable check over both vector sets.
   The issues that the check finds are filed.
3. The user calls: OPEN, SEND, RECEIVE, CLOSE, ABORT and STATUS.
4. SEGMENT ARRIVES in LISTEN and SYN-SENT (§3.10.7.2 and §3.10.7.3). A
   CLOSED socket `accepts` nothing, so §3.10.7.1 is the interface's.
5. SEGMENT ARRIVES in the other states (§3.10.7.4).
6. Sending and timeouts: `prepare`, `afterSend` and `dispatch`, with the
   necessity witnesses. `Socket.refines` goes in `Checks/Axioms.lean`
   and the README's table.

## Consequences

- **No cost at run time.** The spec, `LStep`, `Refines` and the proofs
  are never called by the engine. The engine changes only to fix
  departures M4 finds, each under ADR 0013 with its own issue, test and
  RELEASE.md entry. No ghost state is added to `Socket`, and nothing uses
  `implemented_by`. The CI benchmark would show any engine change made
  along the way.
- The spec says what the engine does in the RFC's terms, which the
  invariants do not: the byte streams, SND.NXT's high-water mark, and the
  segments each state may send. M5 can state stream safety over two spec
  machines and carry it to the engine through `Socket.refines`.
- The executable check will likely find departures the vectors cannot
  show. Each is filed before the proof that would meet it. Drafting this
  ADR found two. The engine took the peer's window without SND.WL1 and
  SND.WL2, and `checkAck` took an ACK up to everything queued, sent or
  not, where §3.10.7.4 bounds it by SND.NXT. Both are fixed (#86, #85),
  and the fixes keep the SND.WL1, SND.WL2 and SND.NXT that `Refines`
  reads (`sndWl1`, `sndWl2`, `sndMax`).
- Congestion control, the retransmission timer and timestamps are not
  checked against their RFCs, only allowed. They need their own ADRs.
- The relaxations list is proved sufficient, not necessary. Necessity is
  only as good as the witnesses, as the departures list is only as good
  as the vectors.
- Proof-checking time grows. ADR 0003 already allows moving the proofs
  into their own library if dependents feel it.
