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
  let word (i : Nat) : UInt64 := Id.run do
    let mut w : UInt64 := 0
    for j in [0:8] do
      w := w ||| ((b.get! (i + j)).toUInt64 <<< (8 * j).toUInt64)
    return w
  return { k0 := word 0, k1 := word 8 }

/-- A random first ephemeral port. -/
def randomPort : IO UInt16 := do
  let b ← IO.getRandomBytes 2
  let r := (b.get! 0).toNat * 256 + (b.get! 1).toNat
  return (ephemeralFirst.toNat + r % (65536 - ephemeralFirst.toNat)).toUInt16

namespace Stack

/-- How to make a stack. -/
structure Config where
  /-- The stack's addresses, in order, of either family (ADR 0012). -/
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
  sockets : Std.HashMap SocketHandle (Array Call) := {}
  listeners : Std.HashMap ListenerHandle (Array Call) := {}

namespace Waiters

def add (w : Waiters) (on : Waitable) (c : Call) : Waiters :=
  match on with
  | .socket h => { w with sockets := w.sockets.alter h fun cs => some ((cs.getD #[]).push c) }
  | .listener h => { w with listeners := w.listeners.alter h fun cs => some ((cs.getD #[]).push c) }

/-- Remove and return the calls waiting on what changed. -/
def take (w : Waiters) (changes : Interface.Changes) : Array Call × Waiters := Id.run do
  let mut out := #[]
  let mut w := w
  for h in changes.sockets do
    if let some cs := w.sockets[h]? then
      out := out ++ cs
      w := { w with sockets := w.sockets.erase h }
  for h in changes.listeners do
    if let some cs := w.listeners[h]? then
      out := out ++ cs
      w := { w with listeners := w.listeners.erase h }
  return (out, w)

/-- Remove and return the cancellable calls waiting on `on`. -/
def cancel (w : Waiters) (on : Waitable) : Array Call × Waiters :=
  let split (cs : Array Call) := (cs.filter (·.cancellable), cs.filter (!·.cancellable))
  let keep {κ : Type} [BEq κ] [Hashable κ] (m : Std.HashMap κ (Array Call)) (k : κ) :
      Array Call × Std.HashMap κ (Array Call) :=
    match m[k]? with
    | none => (#[], m)
    | some cs =>
      let (gone, rest) := split cs
      (gone, if rest.isEmpty then m.erase k else m.insert k rest)
  match on with
  | .socket h => let (gone, m) := keep w.sockets h; (gone, { w with sockets := m })
  | .listener h => let (gone, m) := keep w.listeners h; (gone, { w with listeners := m })

/-- Every waiting call. -/
def all (w : Waiters) : Array Call :=
  let out := w.sockets.fold (init := #[]) fun acc _ cs => acc ++ cs
  w.listeners.fold (init := out) fun acc _ cs => acc ++ cs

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

/-- The error a call on a stopped stack raises. -/
def stoppedError : IO.Error := .userError "smollet: the stack has been stopped"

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

/-- Try a call, keeping it to wait if it cannot finish. -/
def tryCall (now : Instant) (i : Interface) (w : Waiters) (done : Array (BaseIO Unit))
    (c : Call) : Interface × Waiters × Array (BaseIO Unit) :=
  match c.attempt now i with
  | (i, some k) => (i, w, done.push k)
  | (i, none) => match c.on with
    | some on => (i, w.add on c, done)
    | none => (i, w, done)

/-- Handle one message. -/
def handle (s : Stack) (now : Instant) (i : Interface) (w : Waiters) (done : Array (BaseIO Unit)) :
    Message → IO (Interface × Waiters × Array (BaseIO Unit))
  | .packet frame => do
    let (i, reply) := i.ingress now frame
    if let some p := reply then s.transmit p
    return (i, w, done)
  | .call c => return tryCall now i w done c
  | .cancel on => do
    let (gone, w) := w.cancel on
    for c in gone do c.fail cancelledError
    return (i, w, done)

/-- Retry the calls waiting on what changed, until a round finishes none. -/
partial def retry (now : Instant) (i : Interface) (w : Waiters) (done : Array (BaseIO Unit)) :
    Interface × Waiters × Array (BaseIO Unit) :=
  let (i, changes) := i.takeChanges
  let (calls, w) := w.take changes
  if calls.isEmpty then (i, w, done)
  else
    let before := done.size
    let (i, w, done) := calls.foldl (init := (i, w, done)) fun (i, w, done) c =>
      tryCall now i w done c
    if done.size == before then (i, w, done) else retry now i w done

/-- Retry waiting calls, then egress, until egress wakes none. -/
partial def settle (s : Stack) (now : Instant) (i : Interface) (w : Waiters)
    (done : Array (BaseIO Unit)) : IO (Interface × Waiters × Array (BaseIO Unit)) := do
  let (i, w, done) := retry now i w done
  let (i, out) := i.egress now
  for p in out do s.transmit p
  let before := done.size
  let (i, w, done) := retry now i w done
  if done.size == before then return (i, w, done)
  settle s now i w done

/-- Wait for the next message, or until `deadline`. Gives `none` when the
deadline comes first, with the receive still outstanding, and
`some none` once the inbox is closed and empty. Arms a timer for a
deadline still to come, so the owner asks only once no message is
waiting (`ownerLoop`). -/
def next (recv : Task (Option Message)) (now : Instant) (deadline : Option Instant) :
    IO (Option (Option Message)) := do
  match deadline with
  | none => return some (← IO.wait recv)
  | some d =>
    if d ≤ now then
      return if ← IO.hasFinished recv then some recv.get else none
    let ms := (d.micros - now.micros + 999) / 1000
    let sleep ← (Std.Async.Sleep.mk (.ofNat ms.toNat)).block
    let slept ← sleep.wait.toIO
    let r ← IO.waitAny [recv.map (sync := true) some,
      Task.map (sync := true) (fun _ => none) slept]
    sleep.stop
    return r

/-- Handle the messages already waiting, up to `n` of them. -/
partial def drain (s : Stack) (now : Instant) (i : Interface) (w : Waiters) (done : Array (BaseIO Unit))
    (n : Nat) : IO (Interface × Waiters × Array (BaseIO Unit)) := do
  if n == 0 then return (i, w, done)
  let some m ← s.inbox.tryRecv | return (i, w, done)
  let (i, w, done) ← s.handle now i w done m
  drain s now i w done (n - 1)

/-- The owner's loop. `recv` is a receive from the inbox left outstanding
when the timer came first: it may already hold the next message. -/
partial def ownerLoop (s : Stack) (i : Interface) (w : Waiters) (recv : Option (Task (Option Message))) :
    IO Unit := do
  let now ← s.clock
  let recv ← match recv with
    | some r => pure r
    | none => s.inbox.recv
  -- A message already waiting needs neither the deadline nor a timer:
  -- under load there nearly always is one, and arming and stopping a timer
  -- for it took a tenth of the owner's time (#65).
  let first ← if ← IO.hasFinished recv then pure (some recv.get)
    else next recv now (i.pollAt now)
  -- Time has passed while waiting.
  let now ← s.clock
  let (i, w, done, recv) ← match first with
    | some none =>
      -- Stopped: fail the waiting calls and finish.
      for c in w.all do c.fail stoppedError
      return
    | some (some m) => do
      let (i, w, done) ← s.handle now i w #[] m
      let (i, w, done) ← s.drain now i w done (batchLimit - 1)
      pure (i, w, done, none)
    | none => pure (i, w, #[], some recv)
  let (i, w, done) ← s.settle now i w done
  for k in done do k
  ownerLoop s i w recv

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
packets to `ingress`. -/
def new (link : Link) (cfg : Config) : IO Stack := do
  -- smoltcp's `Socket::new` panics past 1 GiB, which `Socket.new` leaves as
  -- a precondition.
  if cfg.rxCapacity > 1 <<< 30 then
    throw (.userError "smollet: a receive buffer is limited to 1 GiB")
  if cfg.txCapacity > 1 <<< 30 then
    throw (.userError "smollet: a send buffer is limited to 1 GiB")
  let isnSecret ← match cfg.isnSecret with
    | some k => pure k
    | none => randomIsnSecret
  let nextPort ← match cfg.firstPort with
    | some p => pure p
    | none => randomPort
  let iface : Interface := { addresses := cfg.addresses, ipMtu := link.mtu, isnSecret, nextPort }
  let s : Stack := { inbox := ← Std.CloseableChannel.new, link, clock := cfg.clock,
                     finished := ← IO.Promise.new, rxCapacity := cfg.rxCapacity,
                     txCapacity := cfg.txCapacity, timeout := cfg.timeout }
  let _ ← IO.asTask (prio := .dedicated) do
    try s.ownerLoop iface {} none finally s.abandon
  return s

/-- Hand the stack an arriving IP packet. It never blocks. Once the stack
has stopped, the packet is dropped. -/
def ingress (s : Stack) (frame : ByteArray) : BaseIO Unit := do
  let _ ← s.inbox.trySend (.packet frame)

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

/-- Run `f` in the owner, waiting for its result. Fails once the stack has
stopped. It blocks its thread, so it must not run on the owner's: as a
continuation of a promise the owner resolves, run with `sync := true`. -/
def step {α : Type} (s : Stack) (f : Instant → Interface → Interface × α) : IO α := do
  let p ← s.submit none fun now i => let (i, a) := f now i; (i, some a)
  match ← IO.wait p.result? with
  | some r => MonadExcept.ofExcept r
  | none => throw stoppedError

/-- Wait until `f` can finish, trying it now and again whenever a step
changes `on`. `f` gives the interface back, with `none` when it cannot
finish yet, in which case it must leave the interface unchanged. Fails
once the stack has stopped. -/
def waitUntil {α : Type} (s : Stack) (on : Waitable)
    (f : Instant → Interface → Interface × Option α) : Async α :=
  Async.ofPromise (s.submit (some on) f) (error := "smollet: the stack has been stopped")

/-- Run `f` in the owner, without blocking a thread for its result. Fails
once the stack has stopped. Use this rather than `step` inside `Async`. -/
def stepAsync {α : Type} (s : Stack) (f : Instant → Interface → Interface × α) : Async α :=
  Async.ofPromise (s.submit none fun now i => let (i, a) := f now i; (i, some a))
    (error := "smollet: the stack has been stopped")

/-- As `waitUntil`, for a selector's wait for readiness: the promise of its
result, which `cancelWaits` fails if it is still waiting. -/
def waitCancellable {α : Type} (s : Stack) (on : Waitable)
    (f : Instant → Interface → Interface × Option α) : BaseIO (IO.Promise (Except IO.Error α)) :=
  s.submit (some on) f (cancellable := true)

/-- Fail every cancellable wait on `on` still waiting, as a selector's
`unregisterFn` does once another has won. It never blocks. -/
def cancelWaits (s : Stack) (on : Waitable) : BaseIO Unit := do
  let _ ← s.inbox.trySend (.cancel on)

/-- Read the interface, for inspection and tests. What `f` gives reaches
another thread and is marked multi-threaded, so a part of the interface,
such as a socket, is copied the next time it changes (ADR 0008): give
small, fresh values. -/
def inspect {α : Type} (s : Stack) (f : Interface → α) : IO α :=
  s.step fun _ i => let a := f i; (i, a)

/-- Stop the stack and wait for its owner to finish. Calls already posted
run, waiting calls fail, and later calls fail at once. Arriving packets
are dropped, and connections send nothing more. -/
def stop (s : Stack) : IO Unit := do
  try s.inbox.close catch _ => pure ()
  let _ ← IO.wait s.finished.result?

end Stack

end Smollet
