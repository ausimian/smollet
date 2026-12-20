# The smoltcp oracle

smollet's TCP engine is checked against smoltcp 0.14.0's own socket tests
(ADR 0002, ADR 0006). This directory records those tests as JSON test
vectors, which are committed, so building and testing smollet never needs
Rust. The tests are recorded twice, once for each feature set (ADR 0012):

| Set | smoltcp's protocol feature | Addresses | Base MSS | Vectors |
| --- | --- | --- | --- | --- |
| `ipv4` | `proto-ipv4` | `192.168.1.1`, `192.168.1.2` | 1460 | `Tests/vectors/tcp` |
| `ipv6` | `proto-ipv6` | `fe80::1`, `fe80::2` | 1440 | `Tests/vectors/tcp-ipv6` |

`Tests/Replay.lean` replays both sets alike.

## Regenerating

```console
python3 oracle/generate.py              # rewrite both sets' vectors
python3 oracle/generate.py ipv6         # rewrite one set's
python3 oracle/generate.py --check      # fail if either set's vectors are stale
```

The script needs Python 3.9 or later, `cargo` and `patch`. On its first run it
also needs network access, to download smoltcp 0.14.0 from crates.io into
`oracle/work/`. It checks the download against the SHA-256 pinned in the
script, unpacks a fresh copy, adds the recorder, and runs the crate's TCP
socket tests with `SMOLTCP_VECTOR_DIR` set, once for each set. The output
is deterministic: the tests use no clock and no randomness.

The `ipv4` set runs the tests with smoltcp's features `std`, `medium-ip`,
`proto-ipv4`, `socket-tcp` and `socket-tcp-reno`. The `ipv6` set has
`proto-ipv6` in place of `proto-ipv4`. Since CUBIC is not enabled, every
socket starts with Reno congestion control, the baseline milestone 1 ports.
The tests choose their addresses and MSS by feature (the table above), and
the harness gives the interface `192.168.1.1/24` and `127.0.0.1/8` under
`proto-ipv4`, and `fe80::1/64`, `::1/128` and `fdbe::1/64` under
`proto-ipv6`. The recorder has no code for either family: it prints
addresses as smoltcp's `Display` does.

### The recorder

No smoltcp source file is committed; the patch carries only the context
lines of its hunks. The recorder is two files:

- `recorder/vectors.rs` becomes `src/socket/tcp/vectors.rs`. It snapshots a
  socket's state and writes a test's vector when its sockets are dropped.
  It is adapted from SmolNet's recorder (ausimian/smolnet#178), which
  recorded SmolNet's patched smoltcp.
- `recorder/smoltcp.patch` hooks the recorder into the test module. The test
  harness's `send`, `recv` and `recv_nothing` record their steps, and
  `TestSocket` gains wrappers that record the socket calls the tests make. The
  patch also adds test-only accessors for three private fields: the ring
  buffer's read position, Reno's state and the interface's addresses. It
  changes nothing outside `#[cfg(test)]` code.

To change the recorder, run `python3 oracle/generate.py --edit`, which
unpacks a patched copy into `oracle/work/edit`. Edit it there, save the
edits back with `python3 oracle/generate.py --update-patch`, and
regenerate. Generating builds in `oracle/work/build` and never touches the
copy you are editing. Bump `VERSION` in `vectors.rs`, and the reader in
`Tests/Vectors.lean`, for any change to the format.

## What is and is not covered

Each set's `index.json` lists all 195 of smoltcp 0.14.0's socket tests
(`#[test]` functions in `src/socket/tcp.rs`), and the features it was
recorded with. Each entry has:

- `vector`: whether the test has a vector. 191 do. Two are compiled out of
  either feature set (`socket-tcp-pause-synack`, `segmentation-offload`). Two
  test `RttEstimator` and `Timer` directly, without a socket.
- `note`: a caveat, such as an assertion on an internal function that the
  vector does not record.
- `panics`: the test expects a panic (`#[should_panic]`). Its vector stops
  before the call that panics, and has `panicked: true`.

### The two sets

No test's coverage differs between the sets. The same 193 tests compile
under each, the same 191 record a vector, and each IPv6 vector takes the
same steps as its IPv4 one: the same sockets, operations, calls and
results. Mapped back to the IPv4 addresses (`fe80::1` to `192.168.1.1`, and
so on), 157 IPv6 vectors are identical to their IPv4 ones. The other 34
differ only in what the base MSS decides: the MSS option of the SYNs
(1440 or 1360 in place of 1460 or 1380), `remote_mss` and Reno's `mss`,
`cwnd` and `ssthresh`, and in
`test_established_options_reduce_payload_when_remote_mss_limited`, how
many bytes `send_slice` queues.

`test_segmentation_offload` is the one test with code for each family, and it
is compiled out of both.

The unit tests of smoltcp's `Assembler`, `RingBuffer`, `RttEstimator`, `Timer`
and `Reno` test those components directly, so they are ported as Lean unit
tests instead: `Tests/Storage.lean` and `Tests/Congestion.lean`.
`Tests/RingVectors.lean` also checks the ring buffer against the buffers the
vectors record around each `send_slice`, `recv`, `recv_slice` and
`peek_slice`.

## Format

A vector is one JSON object (version 1):

| Field | Meaning |
| --- | --- |
| `format`, `version` | `"smollet.tcp_vector"`, `1`. Any change to the format bumps the version. |
| `test` | The Rust test's name. |
| `time_unit` | `"us"`: every instant and duration is in microseconds, as smoltcp's `Instant` and `Duration` count, except the RTT estimator's fields (below). |
| `context` | How the test harness builds a socket: `ip_mtu` (1500), `assembler_capacity` (4, the default build's maximum number of out-of-order ranges), `initial_seq_no` (10000: the tests stub the random ISN). |
| `panicked` | The test panicked, as `#[should_panic]` tests do. |
| `sockets` | Each socket the test made, in order (`index`). Most tests make one. Some make a second as a reference to compare against, and a few make one per loop iteration. |

A socket is its `initial` state and its `steps`. The initial state is what
`Socket::new` gives with the test's buffer sizes and no delayed ACK. The
recorder snapshots the socket's state before and after every step. A step's
`state` holds the fields the step changed, so the state after step *n* is
`initial` with the `state` of steps 0 to *n* merged in.

Time can go backwards between steps. smoltcp's `send!` and `recv!` mean
time 0 when the test gives no time, and some tests use them after later
times. A `call` happens at the time of the last `input` or `dispatch` before it,
or 0 if there was none.

| `op` | Fields | Meaning |
| --- | --- | --- |
| `set` | `state` | The test changed the socket outside the recorded operations: it wrote fields directly, as the fixtures do to put a socket in a state, or changed the interface's addresses. Replay takes the changed fields as given. |
| `input` | `at`, `src_addr`, `dst_addr`, `segment`, `reply` | A segment from the remote arrives at `at` (`send!` in the tests), in an IP packet between the two addresses. The socket accepted it (the harness asserts `accepts`), and `reply` is the segment it answered with at once, or null. |
| `dispatch` | `at`, `result`, `segment`, `hop_limit`, `psh_compared` | The socket is asked for one segment to send (`recv!`). `result` is `segment` (it sent `segment`, in an IP packet with `hop_limit`), `nothing`, or `error`. `psh_compared` is false where the Rust test ignored the PSH flag, as most do. It is information only: the recorded segment has the flag as smoltcp sent it, and replay compares it. |
| `call` | `at`, `name`, `args`, `result` | A socket call, by its smoltcp name: `accepts` (whether the socket takes a segment between `src_addr` and `dst_addr`), `poll_at`, `send_slice`, `recv`, `recv_slice`, `peek_slice`, `listen`, `connect`, `close`, `abort`, `reset` and the `set_*` options. `result` is `{"ok": value}` or `{"error": name}` for calls that can fail, the value otherwise (null for none). `recv`'s `len` is how many bytes the test's closure took. Its result has them as `data`, and how many bytes it was offered, which depends on where the ring buffer wraps, as `offered`. |

Every step also has `state`.

Addresses are strings, as smoltcp's `Display` prints them, which for its
addresses is Rust's `core::net`'s: a dotted quad for IPv4, and RFC 5952's
form for IPv6, lowercase with the first longest run of two or more zero
groups compressed (`fe80::1`, `::`). An endpoint is `address:port` with no
brackets around an IPv6 address, so `fe80::2:49500` and `:::0` (`::` port
0): the port is after the last colon. ADR 0012 gives `[fe80::1]:80`, which
is not what smoltcp prints. A CIDR is `address/prefix`, as `fe80::1/64`.

A segment is an object with these fields:

- `src_port`, `dst_port`.
- `control`: `none`, `psh`, `syn`, `fin` or `rst`.
- `seq` and `ack`: unsigned 32-bit wire values, with `ack` null when the ACK
  flag is clear.
- `window_len`: the 16-bit field, before scaling.
- `window_scale`, `max_seg_size`: null when the option is absent.
- `sack_permitted`.
- `sack_ranges`: `[left, right]` pairs.
- `timestamp`: `{tsval, tsecr}`, or null.
- `payload`: hex.

A state holds the socket's fields under their smoltcp names. Sequence
numbers are unsigned 32-bit, optional values are null when absent, and a
`usize::MAX` (Reno's initial `ssthresh`) is the string `"max"`.

| Field | Meaning |
| --- | --- |
| `state` | RFC 793 state, snake case (`syn_received`, `fin_wait_1`, ...). |
| `tuple`, `listen_endpoint` | `{local, remote}` as `address:port` strings; `{addr, port}`. |
| `local_seq_no`, `remote_last_seq` | `SND.UNA` and `SND.NXT`. |
| `remote_seq_no`, `remote_last_ack`, `remote_last_win` | `RCV.NXT`; the last ACK number and window sent. |
| `remote_win_len`, `remote_win_shift`, `remote_win_scale`, `remote_mss`, `remote_has_sack` | The peer's window (scaled, bytes), our and its window scale, its MSS, and SACK permitted. |
| `rx_buffer`, `tx_buffer` | `{capacity, read_at, data}`: the size of the ring, where its data starts in it, and the bytes queued, in order, as hex. `read_at` matters because smoltcp sends and offers contiguous slices of the ring. |
| `assembler` | Out-of-order data held, as `[start, end)` offsets from `RCV.NXT`. |
| `rx_fin_received` | A FIN has arrived. |
| `timer` | `{kind, ...}`: `idle` (`keep_alive_at`), `retransmit` (`expires_at`), `fast_retransmit`, `zero_window_probe` (`expires_at`, `delay`), `close` (`expires_at`). |
| `rtte` | RTT estimator: `have_measurement`, `srtt`, `rttvar` and `rto` (milliseconds, as smoltcp keeps them), `sample` (`{at, seq}` being timed), `max_seq_sent`, `rto_count`. |
| `timeout`, `keep_alive` | The user timeout and keep-alive interval. |
| `hop_limit` | The hop limit set on the socket. |
| `ack_delay`, `ack_delay_timer` | Delayed-ACK delay; timer `idle`, `waiting` (`at`) or `immediate`. |
| `challenge_ack_timer` | When the next challenge ACK may be sent. |
| `nagle` | Nagle's algorithm enabled. |
| `local_rx_last_seq`, `local_rx_last_ack`, `local_rx_dup_acks` | The last segment's sequence and ACK numbers; the duplicate ACK count. |
| `pending_fast_retransmit` | Three duplicate ACKs seen, retransmission due. |
| `congestion` | `{kind: "none"}`, or Reno's `cwnd`, `mss`, `ssthresh`, `rwnd`, `in_fast_recovery` and `in_rto_recovery`. |
| `tsval`, `last_remote_tsval` | The value the timestamp generator gives (the tests use a constant), or null when timestamps are off; the peer's last TSval. |
| `remote_last_ts` | When the socket last heard from the peer. |
| `interface_addresses` | The interface's addresses as CIDR strings. They are not the socket's, but a test that changes them changes what the socket may send from. |
| `observed` | What the public queries answer: `poll_at` (`{kind: "now" \| "ingress"}` or `{kind: "time", at}`), `is_open`, `is_listening`, `is_active`, `may_send`, `may_recv`, `can_send`, `can_recv`, `send_queue`, `recv_queue`, `timestamp_enabled`. |

## Replaying

`Tests/Replay.lean` replays each socket of a vector, in both sets, against
a *subject*: an implementation that starts from a recorded state and
answers each step. A replay stops at the first difference, naming the set,
test, socket, step and what differed. Segments compare whole, PSH flag included, even where the Rust
test ignored it. The subject chooses which state fields to compare after
every step.

There are two subjects. The first answers from the vector itself, after
checking that the runner gave it exactly what the step recorded. `lake test`
replays every vector through it, checks that each vector is consistent
(states name known fields, and every segment survives smollet's `emit` and
`parse`), and checks that the runner reports a perturbed step at the step
perturbed: a reply, a dispatched segment or its PSH flag, an input segment or
its addresses, a time, a call's arguments or result, or a state field. Each
segment is emitted and parsed between the set's own addresses, so with the
set's pseudo-header. Every check and count names its set.

The second is smollet's engine (`Tests/Engine.lean`), compared on every
field. `lake test` checks that every recorded state decodes into the engine
and encodes back unchanged, `observed` included; that every step, started
from the state recorded before it, gives the recorded result and state; and
that every socket replays whole from its initial state. Steps that start with
out-of-order data held are left out of the step-by-step check, because a
state records only the received bytes that are queued; the whole replays
cover them.
