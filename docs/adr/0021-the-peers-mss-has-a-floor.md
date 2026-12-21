# ADR 0021: the peer's MSS has a floor

## Status

Accepted. Keeps a departure from RFC 9293 §3.7.1 (MUST-16) for good,
under ADR 0013, and lists it as M4's relaxation `peerMssFloor` (ADR
0017).

## Context

The send MSS is what the peer's MSS option says. RFC 9293 §3.7.1:

> If an MSS Option is not received at connection setup, TCP
> implementations MUST assume a default send MSS of 536 (576 - 40) for
> IPv4 or 1220 (1280 - 60) for IPv6 (MUST-15).
>
> The maximum size of a segment that a TCP endpoint really sends, the
> "effective send MSS", MUST be the smaller (MUST-16) of the send MSS
> (that reflects the available reassembly buffer size at the remote
> host, the EMTU_R [19]) and the largest transmission size permitted by
> the IP layer (EMTU_S [19])

where "SendMSS is the MSS value received from the remote host".

`Socket.takeMss` takes an MSS option of 0 as absent, and raises any other
below 48 to 48 (`minRemoteMss`), as smoltcp 0.14.0 does. smoltcp's
comment on `MIN_REMOTE_MSS`:

> Minimum MSS we accept from the remote, same value as Linux's
> `TCP_MIN_SND_MSS`. Without it, a peer advertising a tiny MSS could
> force segments to carry little or no payload once the TCP options
> length is subtracted from the effective MSS, stalling the connection
> in an endless stream of empty segments.

Linux took the same floor for CVE-2019-11479, where a peer forced tiny
segments to exhaust the sender's resources. With an MSS of 0, the RFC's
effective send MSS is 0, and no data can ever be sent. With one no larger
than the options a segment carries, such as 12 bytes of timestamps, none
fits either. smoltcp's `test_established_tiny_mss_with_options_makes_progress`
pins the floor.

The floor sends the peer nothing it is bound to refuse. The MSS option
"reflects the available reassembly buffer size at the remote host", and
every host must reassemble datagrams of 576 octets over IPv4 (RFC 1122
§3.3.2) and 1500 over IPv6 (RFC 8200 §5). A 48-octet segment, or one at
the default send MSS, fits in either.

`remoteMssInRange`, an invariant M3 proves, states the floor, and the
vectors record it (`test_listen_syn_tiny_mss_is_clamped`,
`test_listen_syn_zero_mss_is_ignored` and their SYN-SENT twins). M4's
refinement check showed the departure at those five vector steps in each
set.

## Decision

**Keep the floor.** An MSS option of 0 counts as absent, so the send MSS
is MUST-15's default. Any other below 48 counts as 48. Segments may then
be larger than the peer asked for, against MUST-16, but never larger
than every host must reassemble. In return, a peer cannot stall a
connection, or make it send a segment per handful of octets.

## Consequences

- Nothing changes in the engine or on the wire, and no vector step
  changes.
- M4's spec has the relaxation `peerMssFloor`: relaxed, the send MSS a
  SYN gives is computed this way, in LISTEN and in SYN-SENT
  (`Spec.Tcb.sendMssOf`). `Spec.kept` holds it. Its witnesses are two
  engine traces, a SYN with an MSS option of 10 and a SYN,ACK with one
  of 0, followed with `kept` and rejected without the relaxation.
- `remoteMssInRange` and its proof stand.
