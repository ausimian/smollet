import Std.Sync.Channel
import Std.Async.Timer
import Std.Data.HashMap
import Smollet.Interface
import Smollet.Link

/-!
# The stack

The effectful shell around the pure interface (ADR 0001, ADR 0008). One
dedicated task, the stack's owner, holds the `Interface` as a local value
and is the only code that touches it. Everything else reaches it through
the stack's inbox: an arriving packet is posted and forgotten, and a call
is posted with a promise that the owner resolves with the call's result.

The owner exists because of how Lean's runtime treats threads. A value
that another thread can reach, such as one stored in a `Std.Mutex`, is
marked multi-threaded, and a multi-threaded value is never updated in
place: every write to a socket buffer would copy the whole buffer
(ADR 0008). A local value of one task is never marked, so the interface
and its buffers are updated in place, as `Interface` expects.

The owner runs in batches:

1. It takes a message already waiting, if there is one. Otherwise it
   waits for a message, or until `Interface.pollAt` says the interface
   next has work, whichever comes first. Only then does it ask
   `pollAt`, the earliest wake of the interface's ready set (#62), and
   arm a timer (#65).
2. It handles that message and any others already waiting, up to
   `batchLimit`: `Interface.ingress` for a packet, sending its reply at
   once as smoltcp does, and the call's own function for a call.
3. It retries the calls waiting on the sockets and listeners that the
   batch changed (`Interface.takeChanges`), until a round finishes none.
4. It runs `Interface.egress` and sends what it produces, in order, then
   goes back to 3 if that wakes a waiting call.
5. It resolves the promises of the calls that finished.

Retrying before egress matters. When an ACK frees room in a send buffer,
a sender waiting for room refills it before egress decides what to send.
Egressing first sent the short leftover segment instead, and with Nagle's
algorithm and the peer's delayed ACK each round then waited out the ACK
delay: 40 Mb/s where retrying first gives 820 Mb/s, with 64 KiB buffers
over a 65535-byte MTU.

A call that cannot finish yet, such as a receive with no data, waits in
the owner, not in its caller: the owner keeps it with the socket or
listener it waits on and retries it when that changes. The changes the
interface records may include sockets that did not change in a way the
call cares about, which costs a retry, but never miss one that did.
-/

namespace Smollet

open Smollet.TCP
open Std.Async (Async)

/-- Monotonic time in microseconds, from an arbitrary origin. -/
def monotonicClock : IO Instant := do
  return ⟨(← IO.monoNanosNow).toUInt64 / 1000⟩

/-- A random secret for RFC 6528's generator. -/
def randomIsnSecret : IO IsnSecret := do
  let b ← IO.getRandomBytes 16
  return { k0 := (b.extract 0 8).toUInt64LE!, k1 := (b.extract 8 16).toUInt64LE! }

/-- A random first ephemeral port. -/
def randomPort : IO UInt16 := do
  let b ← IO.getRandomBytes 2
  let r := (b.get! 0).toNat * 256 + (b.get! 1).toNat
  return (ephemeralFirst.toNat + r % (65536 - ephemeralFirst.toNat)).toUInt16

namespace Stack

/-- How to make a stack. -/
structure Config where
  /-- The stack's addresses, in order, of either family (ADR 0012). `::1`
  only on a loopback link (ADR 0015). -/
  addresses : List Cidr
  /-- The clock. Tests may supply their own. -/
  clock : IO Instant := monotonicClock
  /-- The secret for RFC 6528's generator: random unless given. -/
  isnSecret : Option IsnSecret := none
  /-- Where the search for an ephemeral port starts: random unless given. -/
  firstPort : Option UInt16 := none
  /-- The receive buffer of each connection the socket API makes, in
  bytes. At most 1 GiB, as smoltcp requires. -/
  rxCapacity : Nat := 65536
  /-- The send buffer of each connection the socket API makes, in bytes.
  At most 1 GiB, like the receive buffer: smoltcp asks for no limit, but
  the proof that the sequence numbers sent stay consistent
  (`Step.sendSequence`) needs one under 2³¹. -/
  txCapacity : Nat := 65536
  /-- The user timeout of each connection the socket API makes: a
  connection that hears nothing from its peer for this long while it has
  something to send, or while keep-alives are on, is aborted with
  `ETIMEDOUT` (ADR 0009). `none`, smoltcp's default, waits forever. -/
  timeout : Option Duration := none

/-- What a waiting call waits for a change to. -/
inductive Waitable where
  | socket (h : SocketHandle)
  | listener (h : ListenerHandle)
  deriving BEq, Hashable

/-- A call for the owner to run. -/
structure Call where
  /-- What the call waits on when it cannot finish: `none` for a call that
  always finishes. -/
  on : Option Waitable
  /-- Try the call. It gives the interface back, with the action that
  hands its result to the caller when it finished, or `none` when it cannot
  finish yet, in which case it must leave the interface unchanged. -/
  attempt : Instant → Interface → Interface × Option (BaseIO Unit)
  /-- Fail the call: the stack has stopped, or the call was cancelled. -/
  fail : IO.Error → BaseIO Unit
  /-- Whether `Stack.cancelWaits` may drop the call while it waits: true
  for a selector's wait for readiness. -/
  cancellable : Bool := false

/-- What the owner receives. -/
inductive Message where
  | packet (frame : ByteArray)
  | call (c : Call)
  /-- Fail the cancellable calls waiting on a socket or listener. -/
  | cancel (on : Waitable)

/-- The calls waiting in the owner, by what they wait on. -/
structure Waiters where
  calls : Std.HashMap Waitable (Array Call) := {}

namespace Waiters

def add (w : Waiters) (on : Waitable) (c : Call) : Waiters :=
  { calls := w.calls.alter on fun cs => some ((cs.getD #[]).push c) }

/-- Remove and return the calls waiting on `on`. -/
def takeOn (w : Waiters) (on : Waitable) : Waiters × Array Call :=
  match w.calls[on]? with
  | some cs => ({ calls := w.calls.erase on }, cs)
  | none => (w, #[])

/-- Remove and return the calls waiting on what changed: those on the
sockets, then those on the listeners, in the order the changes give. -/
def take (w : Waiters) (changes : Interface.Changes) : Waiters × Array Call :=
  let step (acc : Waiters × Array Call) (on : Waitable) :=
    let (w, out) := acc
    let (w, cs) := w.takeOn on
    (w, out ++ cs)
  let acc := changes.sockets.foldl (fun acc h => step acc (.socket h)) (w, #[])
  changes.listeners.foldl (fun acc h => step acc (.listener h)) acc

/-- Remove and return the cancellable calls waiting on `on`. -/
def cancel (w : Waiters) (on : Waitable) : Waiters × Array Call :=
  match w.calls[on]? with
  | none => (w, #[])
  | some cs =>
    let (gone, rest) := cs.partition (·.cancellable)
    ({ calls := if rest.isEmpty then w.calls.erase on else w.calls.insert on rest }, gone)

/-- Every waiting call. -/
def all (w : Waiters) : Array Call :=
  w.calls.fold (init := #[]) fun acc _ cs => acc ++ cs

end Waiters

end Stack

/-- A TCP/IP stack on one link. -/
structure Stack where
  inbox : Std.CloseableChannel Stack.Message
  link : Link
  clock : IO Instant
  /-- Resolved once the owner has finished. -/
  finished : IO.Promise Unit
  /-- The buffer sizes and user timeout of the socket API's connections. -/
  rxCapacity : Nat
  txCapacity : Nat
  timeout : Option Duration

namespace Stack

/-- What a call on a stopped stack says. -/
def stoppedMessage : String := "smollet: the stack has been stopped"

/-- The error a call on a stopped stack raises. -/
def stoppedError : IO.Error := .userError stoppedMessage

/-- The error a cancelled wait fails with. Nobody sees it: a wait is
cancelled once its selector has lost. -/
def cancelledError : IO.Error := .userError "smollet: the wait was cancelled"

/-- The most messages the owner handles before it egresses. -/
def batchLimit : Nat := 64

/-! ## The owner -/

/-- Hand a packet to the link. A link that throws has dropped the packet,
which a link may do. -/
def transmit (s : Stack) (p : IpPacket) : IO Unit :=
  try s.link.send p.emit catch _ => pure ()

/-- What the owner holds: the interface, the waiting calls, and `done`,
the actions that give the batch's finished calls their results once the
batch ends.

Every function here takes the record apart before it changes the
interface, and builds a new one afterwards, so that the interface has a
single reference while it changes. Changing `o.iface` while `o` is still
live leaves it a second one, and every write to a buffer then copies the
buffer (ADR 0008). -/
structure Owner where
  iface : Interface
  waiters : Waiters := {}
  done : Array (BaseIO Unit) := #[]

namespace Owner

/-- Run `f` on the interface, which nothing else holds while it runs. -/
@[inline] def withIface {α : Type} (o : Owner) (f : Interface → Interface × α) : Owner × α :=
  let { iface, waiters, done } := o
  let (iface, a) := f iface
  ({ iface, waiters, done }, a)

/-- Run `f` on the waiting calls, which nothing else holds while it runs. -/
@[inline] def withWaiters {α : Type} (o : Owner) (f : Waiters → Waiters × α) : Owner × α :=
  let { iface, waiters, done } := o
  let (waiters, a) := f waiters
  ({ iface, waiters, done }, a)

/-- Try a call, keeping it to wait if it cannot finish. -/
def tryCall (o : Owner) (now : Instant) (c : Call) : Owner :=
  let { iface, waiters, done } := o
  match c.attempt now iface with
  | (iface, some k) => { iface, waiters, done := done.push k }
  | (iface, none) =>
    { iface, done, waiters := if let some on := c.on then waiters.add on c else waiters }

/-- Retry the calls waiting on what changed, until a round finishes none. -/
partial def retry (o : Owner) (now : Instant) : Owner :=
  let (o, changes) := o.withIface (·.takeChanges)
  let (o, calls) := o.withWaiters (·.take changes)
  if calls.isEmpty then o
  else
    let before := o.done.size
    let o := calls.foldl (·.tryCall now ·) o
    if o.done.size == before then o else o.retry now

end Owner

/-- Handle one message. -/
def handle (s : Stack) (now : Instant) (o : Owner) : Message → IO Owner
  | .packet frame => do
    let (o, reply) := o.withIface (·.ingress now frame)
    if let some p := reply then s.transmit p
    return o
  | .call c => return o.tryCall now c
  | .cancel on => do
    let (o, gone) := o.withWaiters (·.cancel on)
    for c in gone do c.fail cancelledError
    return o

/-- Retry waiting calls, then egress, until egress wakes none. -/
partial def settle (s : Stack) (now : Instant) (o : Owner) : IO Owner := do
  let (o, out) := (o.retry now).withIface (·.egress now)
  for p in out do s.transmit p
  let before := o.done.size
  let o := o.retry now
  if o.done.size == before then return o
  s.settle now o

/-- What the owner's wait for a message ends with. -/
inductive Wake where
  /-- A message arrived. -/
  | message (m : Message)
  /-- The inbox is closed and empty: the stack has stopped. -/
  | closed
  /-- The deadline came first, with the receive still outstanding. -/
  | timeout

/-- What a finished receive from the inbox ends the wait with. -/
def Wake.ofReceived : Option Message → Wake
  | some m => .message m
  | none => .closed

/-- Wait for the next message, or until `deadline`. Arms a timer for a
deadline still to come, so the owner asks only once no message is
waiting (`ownerLoop`). -/
def next (recv : Task (Option Message)) (now : Instant) (deadline : Option Instant) :
    IO Wake := do
  match deadline with
  | none => return .ofReceived (← IO.wait recv)
  | some d =>
    if d ≤ now then
      return if ← IO.hasFinished recv then .ofReceived recv.get else .timeout
    let ms := (d.micros - now.micros + 999) / 1000
    let sleep ← (Std.Async.Sleep.mk (.ofNat ms.toNat)).block
    let slept ← sleep.wait.toIO
    let r ← IO.waitAny [recv.map (sync := true) Wake.ofReceived,
      Task.map (sync := true) (fun _ => .timeout) slept]
    sleep.stop
    return r

/-- Handle the messages already waiting, up to `n` of them. -/
partial def drain (s : Stack) (now : Instant) (o : Owner) (n : Nat) : IO Owner := do
  if n == 0 then return o
  let some m ← s.inbox.tryRecv | return o
  s.drain now (← s.handle now o m) (n - 1)

/-- The owner's loop. `recv` is a receive from the inbox left outstanding
when the timer came first: it may already hold the next message. -/
partial def ownerLoop (s : Stack) (o : Owner) (recv : Option (Task (Option Message))) :
    IO Unit := do
  let now ← s.clock
  let recv ← recv.getDM s.inbox.recv
  -- A message already waiting needs neither the deadline nor a timer:
  -- under load there nearly always is one, and arming and stopping a timer
  -- for it took a tenth of the owner's time (#65).
  let first ← if ← IO.hasFinished recv then pure (Wake.ofReceived recv.get)
    else next recv now o.iface.pollAt
  -- Time has passed while waiting.
  let now ← s.clock
  let (o, recv) ← match first with
    | .closed =>
      -- Stopped: fail the waiting calls and finish.
      for c in o.waiters.all do c.fail stoppedError
      return
    | .message m => do
      let o ← s.handle now o m
      pure (← s.drain now o (batchLimit - 1), none)
    | .timeout => pure (o, some recv)
  let { iface, waiters, done } ← s.settle now o
  for k in done do k
  s.ownerLoop { iface, waiters } recv

/-- Once the owner has finished, normally or by throwing: close the inbox
and fail what is still in it, so that no caller waits forever. -/
partial def abandon (s : Stack) : BaseIO Unit := do
  let _ ← s.inbox.close.toBaseIO
  let rec failAll : BaseIO Unit := do
    match ← s.inbox.tryRecv with
    | some (.call c) => c.fail stoppedError; failAll
    | some (.packet _) | some (.cancel _) => failAll
    | none => pure ()
  failAll
  s.finished.resolve ()

/-! ## Using a stack -/

/-- Make a stack on `link` and start its owner. Attach the link's arriving
packets to `ingress`. The address `::1` is refused unless the link is a
loopback link (`Link.isLoopback`): RFC 4291 §2.5.3 has it "not be assigned
to any physical interface" (ADR 0015). So is an address in 127/8, which RFC
1122 §3.2.1.3 (g) has "NOT appear outside a host" (#78). -/
def new (link : Link) (cfg : Config) : IO Stack := do
  -- smoltcp's `Socket::new` panics past 1 GiB, which `Socket.new` leaves as
  -- a precondition.
  if cfg.rxCapacity > 1 <<< 30 then
    throw (.userError "smollet: a receive buffer is limited to 1 GiB")
  if cfg.txCapacity > 1 <<< 30 then
    throw (.userError "smollet: a send buffer is limited to 1 GiB")
  if !link.isLoopback && cfg.addresses.any (·.address == .v6 ipv6Loopback) then
    throw (.userError "smollet: ::1 is for a loopback link alone")
  if !link.isLoopback && cfg.addresses.any (fun c => match c.address with
      | .v4 a => isLoopbackV4 a
      | .v6 _ => false) then
    throw (.userError "smollet: 127.0.0.0/8 is for a loopback link alone")
  let isnSecret ← cfg.isnSecret.getDM randomIsnSecret
  let nextPort ← cfg.firstPort.getDM randomPort
  let iface : Interface := { addresses := cfg.addresses, ipMtu := link.mtu,
                             loopbackLink := link.isLoopback, isnSecret, nextPort }
  let s : Stack := { inbox := ← Std.CloseableChannel.new, link, clock := cfg.clock,
                     finished := ← IO.Promise.new, rxCapacity := cfg.rxCapacity,
                     txCapacity := cfg.txCapacity, timeout := cfg.timeout }
  let _ ← IO.asTask (prio := .dedicated) do
    try s.ownerLoop { iface } none finally s.abandon
  return s

/-- Hand the stack an arriving IP packet. It never blocks. Once the stack
has stopped, the packet is dropped. -/
def ingress (s : Stack) (frame : ByteArray) : BaseIO Unit :=
  discard <| s.inbox.trySend (.packet frame)

/-- Make a stack on one end of an in-memory link, attached to it. -/
def onPort (port : Link.Port) (cfg : Config) : IO Stack := do
  let s ← Stack.new port.link cfg
  port.attach fun frame => s.ingress frame
  return s

/-- Post a call whose result `f` gives when it can finish, retried
whenever `on` changes, and give the promise of its result. -/
def submit {α : Type} (s : Stack) (on : Option Waitable)
    (f : Instant → Interface → Interface × Option α) (cancellable := false) :
    BaseIO (IO.Promise (Except IO.Error α)) := do
  let p ← IO.Promise.new
  let call : Call := {
    on,
    attempt := fun now i => match f now i with
      | (i, some a) => (i, some (p.resolve (.ok a)))
      | (i, none) => (i, none),
    fail := fun e => p.resolve (.error e),
    cancellable }
  unless ← s.inbox.trySend (.call call) do p.resolve (.error stoppedError)
  return p

/-- Post a call that always finishes, with the result `f` gives. -/
def submitStep {α : Type} (s : Stack) (f : Instant → Interface → Interface × α) :
    BaseIO (IO.Promise (Except IO.Error α)) :=
  s.submit none fun now i => let (i, a) := f now i; (i, some a)

/-- Run `f` in the owner, waiting for its result. Fails once the stack has
stopped. It blocks its thread, so it must not run on the owner's: as a
continuation of a promise the owner resolves, run with `sync := true`. -/
def step {α : Type} (s : Stack) (f : Instant → Interface → Interface × α) : IO α := do
  let p ← s.submitStep f
  match ← IO.wait p.result? with
  | some r => MonadExcept.ofExcept r
  | none => throw stoppedError

/-- Wait until `f` can finish, trying it now and again whenever a step
changes `on`. `f` gives the interface back, with `none` when it cannot
finish yet, in which case it must leave the interface unchanged. Fails
once the stack has stopped. -/
def waitUntil {α : Type} (s : Stack) (on : Waitable)
    (f : Instant → Interface → Interface × Option α) : Async α :=
  Async.ofPromise (s.submit (some on) f) (error := stoppedMessage)

/-- Run `f` in the owner, without blocking a thread for its result. Fails
once the stack has stopped. Use this rather than `step` inside `Async`. -/
def stepAsync {α : Type} (s : Stack) (f : Instant → Interface → Interface × α) : Async α :=
  Async.ofPromise (s.submitStep f) (error := stoppedMessage)

/-- As `waitUntil`, for a selector's wait for readiness: the promise of its
result, which `cancelWaits` fails if it is still waiting. -/
def waitCancellable {α : Type} (s : Stack) (on : Waitable)
    (f : Instant → Interface → Interface × Option α) : BaseIO (IO.Promise (Except IO.Error α)) :=
  s.submit (some on) f (cancellable := true)

/-- Fail every cancellable wait on `on` still waiting, as a selector's
`unregisterFn` does once another has won. It never blocks. -/
def cancelWaits (s : Stack) (on : Waitable) : BaseIO Unit :=
  discard <| s.inbox.trySend (.cancel on)

/-- Read the interface, for inspection and tests. What `f` gives reaches
another thread and is marked multi-threaded, so a part of the interface,
such as a socket, is copied the next time it changes (ADR 0008): give
small, fresh values. -/
def inspect {α : Type} (s : Stack) (f : Interface → α) : IO α :=
  s.step fun _ i => (i, f i)

/-- Stop the stack and wait for its owner to finish. Calls already posted
run, waiting calls fail, and later calls fail at once. Arriving packets
are dropped, and connections send nothing more. -/
def stop (s : Stack) : IO Unit := do
  try s.inbox.close catch _ => pure ()
  let _ ← IO.wait s.finished.result?

end Stack

end Smollet
