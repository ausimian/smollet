# ADR 0018: urgent data is delivered in line, without the signal

## Status

Accepted. Keeps a departure from RFC 9293 for good, under ADR 0013:
smollet does not support TCP's urgent mechanism (MUST-30 to MUST-33,
MUST-62). Settles #87. M4 leaves urgent data out of its spec (ADR
0017), so it is not a relaxation there.

## Context

TCP's urgent mechanism lets a sender mark a point in its stream. It sets
the URG flag and the urgent pointer, and the receiver tells its
application that urgent data lies ahead, so that the application can
read up to it before anything else. Telnet used it to make an interrupt
take effect at once, rather than after the output queued ahead of it.
The bytes themselves stay in the stream, in order.

RFC 9293 §3.8.5 discourages its use but still requires it:

> As a result of implementation differences and middlebox interactions,
> new applications SHOULD NOT employ the TCP urgent mechanism (SHLD-13).
> However, TCP implementations MUST still include support for the urgent
> mechanism (MUST-30).

The same section requires urgent data of any length (MUST-31), an
urgent pointer that points to the octet after the urgent data (MUST-62),
telling the application layer "asynchronously whenever it receives an
urgent pointer and there was previously no pending urgent data, or
whenever the urgent pointer advances in the data stream" (MUST-32), and a
way for the application to learn how much urgent data remains (MUST-33).
§3.10.7.4 ("Sixth, check the URG bit") sets RCV.UP and signals the user.

RFC 6093 records why applications should not rely on it.
Implementations disagree on where the pointer points. Many present
urgent data as a single "out-of-band" byte, which RFC 6093 §2.1 rules
out:

> The TCP urgent mechanism is NOT a mechanism for sending "out-of-band"
> data: the so-called "urgent data" should be delivered "in-line" to the
> TCP user.

And §3.4: "some middleboxes clear the urgent indications by clearing the
URG flag and setting the Urgent Pointer to zero", which "should
discourage applications from depending on urgent indications for their
correct operation". §6 requires applications that still use it to have
urgent data delivered in line (`SO_OOBINLINE`), and to work even when a
middlebox clears the flag.

smollet, like smoltcp 0.14.0, ignores URG and the urgent pointer when it
parses a segment, and always sends them as zero (`Smollet.Wire.TCP`). The
socket keeps no SND.UP or RCV.UP. The socket API mirrors Lean's
`Std.Async.TCP` (ADR 0004), which, as of Lean v4.37.1, has no call to
send urgent data or to learn of it.

Supporting the mechanism would take:

- SND.UP and RCV.UP in `Socket`, updated as §3.10 does;
- URG and the urgent pointer carried through the wire format;
- calls of smollet's own to send urgent data and to learn that it is
  pending, which `Std.Async.TCP` does not have.

No application on smollet could use any of it without that last part.

## Decision

**smollet does not support the urgent mechanism, and keeps the
departure.**

- **Receiving.** URG and the urgent pointer are ignored. The bytes are
  delivered in line, in order, with the rest of the stream. RFC 6093
  asks applications that use urgent data to have it delivered this way.
  The application loses only the early signal that urgent data is
  pending. A middlebox that clears the flag removes the same signal, and
  RFC 6093 §6 already asks applications to cope with that.
- **Sending.** smollet never sets URG, and sends the urgent pointer as
  zero. MUST-62 then has nothing to apply to.
- **The socket API** has no urgent calls.

**M4 leaves urgent data out of its spec** (ADR 0017), as it is out of
the engine. The spec has no URG bit, no SND.UP and no RCV.UP, and
§3.10.7.4's sixth step is not in it. This ADR first had M4 list the
departure as a relaxation, with a witness: a segment with URG set
followed by a RECEIVE that reports no urgent condition. A spec able to
reject that witness would have to model urgent data only for the
relaxation to turn it off, and no engine step could show the URG bit,
which `TcpRepr` drops. M4's first slice amended this.

**What would reopen it:** `Std.Async.TCP` gaining a call for urgent or
out-of-band data, or an application on smollet that must interoperate
with a peer that depends on the urgent signal. A later ADR would then
supersede this one.

## Consequences

- Nothing changes on the wire or in the engine, and no vector step
  changes. smoltcp's tests never set URG.
- A peer that uses urgent data, such as a Telnet client sending an
  interrupt, still gets its bytes through in order. The application on
  smollet acts on the urgent data only when it reads that far.
- ADR 0017's open question on urgent data is settled. ADR 0017's spec
  leaves urgent data out, so its list of relaxations does not include
  this one.
- `Smollet.Wire.TCP`'s note on URG cites this ADR.
