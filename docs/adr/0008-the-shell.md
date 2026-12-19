# ADR 0008: the shell is a task that owns the interface

## Status

Accepted. Supersedes ADR 0001's paragraph on the shell, which put the
stack's state behind a `Std.Mutex` and rejected an actor with a mailbox.
The rest of ADR 0001 stands.

## Context

ADR 0001 had user calls and arriving packets take a mutex around the
stack's state, run the pure step and send the result, with one background
task for timers. It rejected a task owning the state, with a mailbox,
because the extra hop seemed to buy nothing in Lean.

It buys in-place updates. Lean's runtime marks an object multi-threaded
once another thread can reach it, and storing a value in a reference that
is itself multi-threaded marks the value too. `lean_is_exclusive` is false
for every multi-threaded object, so such an object is never updated in
place, whatever its reference count. A mutex shared with any task holds a
multi-threaded reference, so every step copies each object it changes,
and the socket buffers are `ByteArray`s of their full capacity.

Measured with Lean v4.37.1, compiled, on an Apple-silicon Mac:

- One write to a buffer held behind a mutex cost 41 ns at 64 KiB while no
  task had touched the mutex. Once a task had, it cost 1.8 µs at 64 KiB and
  20 µs at 1 MiB, growing with the buffer.
- Over the in-memory pair at an MTU of 1500, a mutex-based stack moved
  16 MB at 348 Mb/s with 64 KiB buffers, 277 Mb/s with 1 MiB and 148 Mb/s
  with 4 MiB. ADR 0005 rejects designs that rule out hundreds of Mb/s.
- A task owning the same buffer as a local value updated it in place at
  every capacity. A call that waits for the task's reply cost 6 to 7 µs.

## Decision

**One owner task per stack.** A dedicated task holds the `Interface` as a
local value, and nothing else touches it. The interface is never reachable
from another thread, so after its first write it stays single-threaded and
its buffers are updated in place. The packets and calls the owner receives
are multi-threaded, but the owner only reads them.

**The inbox.** Everything reaches the owner through one unbounded channel.
An arriving packet (`Stack.ingress`) is posted and forgotten, so it never
blocks, and a link may call it from anywhere, including its own `send`. A
user call is posted with a function on the interface and a promise for its
result. A call that cannot finish yet (a receive with no data, an accept
with no connection) names the socket or listener it waits on: the owner
keeps it and retries it whenever that socket or listener changes. Waiting
happens in the owner, not in a lock held by the caller.

**Batches.** The owner waits for a message or for the interface's next
deadline (`Interface.pollAt`), whichever is first. It then handles every
message already waiting, up to a limit, sending each packet's reply at
once as smoltcp does. It retries the calls waiting on what changed until
a round finishes none, and only then runs `Interface.egress`, so that a
sender woken by an ACK refills its buffer before egress decides what to
send; egressing first sent short segments that Nagle's algorithm and the
peer's delayed ACK then held up, at 40 Mb/s against 820 Mb/s in one
measurement. If egress wakes a waiting call, it retries and egresses
again. Only then does it resolve the finished calls' promises. The timer
task of ADR 0001 is gone: the deadline is part of the owner's wait.

**What changed.** `Interface` records the sockets and listeners each step
may have changed, and the owner takes that record after each batch. It
errs towards too many: a spurious entry costs a retry, a missing one a call
that waits forever. A listener counts as changed when one of its queued
connections does, since the final ACK of a handshake reaches the
connection, not the listener.

**Links do not report capacity.** A link is ADR 0001's `send` and `mtu`.
`send` takes every packet without blocking and may drop it, as a
non-blocking write to a TUN device does; TCP retransmits what is lost. A
link that throws has dropped the packet. Reporting capacity, with the
stack holding back what the link cannot take and the link waking it when
it drains, was rejected: it adds a second way to wake the stack for no
gain over the window, which already bounds what is in flight.

**The in-memory links** deliver through a pipe per direction: `send`
queues, and a task of the pipe's own delivers to the receiving stack's
`ingress`, dropping, duplicating and reordering from a seeded generator.

**Stopping.** `Stack.stop` closes the inbox. Calls already posted run,
waiting calls fail, later calls fail at once, and arriving packets are
dropped.

## Consequences

- The interface and its buffers are updated in place. The rule in
  AGENTS.md (take a socket out of the interface before changing it) still
  applies inside the owner.
- Every user call pays a hand-off between threads, a few microseconds.
  Data moves in calls of up to a buffer's worth, so this is small per byte.
- `Stack.step`, which blocks its thread for the owner's reply, must not run
  on the owner's own thread. The owner resolves promises after a batch,
  and `Std.Async` continuations run on the thread pool unless created with
  `sync := true`.
- A result handed back to a caller becomes multi-threaded. Results are
  fresh values (bytes received, handles, states), not parts of the
  interface, so the interface stays single-threaded.
- One thread per stack, plus one per direction of each in-memory link.
