import Std.Sync.Channel

/-!
# Links

A link carries a stack's IP packets (ADR 0001). The stack sends through
`Link.send`; packets arrive by whoever owns the link calling
`Stack.ingress`. A link does not report capacity before the stack sends
(ADR 0008): `send` takes every packet and may drop it, as a non-blocking
write to a TUN device does, and TCP retransmits what is lost.

The library's own links are in memory. Each direction is a pipe: `send`
queues the packet and a task of the pipe's own delivers it, mistreated as
the pipe's `Impairment` says, so sending never waits on the receiver.

- `Link.loopback` delivers a stack's packets back to it, and says so
  (`Link.isLoopback`), so that the stack takes `::1` from it alone.
- `Link.pair` joins two stacks, each direction with an `Impairment` that
  drops, duplicates or reorders packets at random from a seed, so a run
  is repeatable as far as the order in which the pipes' tasks run allows.
-/

namespace Smollet

/-- How a stack sends IP packets. -/
structure Link where
  /-- The largest IP packet the link carries. -/
  mtu : Nat
  /-- Hand a packet to the link. The stack's owner task calls this, so it
  must not block (ADR 0008): it may queue the packet, or pass it to a
  stack's `ingress`, which only queues it, but must not wait for a stack.
  It may drop the packet, and a throw counts as a drop. -/
  send : ByteArray → IO Unit
  /-- The link delivers the stack's packets back to it, and nothing else:
  a loopback link. Only a stack on one takes `::1`, as RFC 4291 §2.5.3
  asks: on any other link a packet from or to `::1` is dropped, both
  arriving and leaving, and `Stack.new` refuses the address `::1` (ADR
  0015). -/
  isLoopback : Bool := false

namespace Link

/-- A link that drops every packet. -/
def discard (mtu : Nat := 1500) : Link := { mtu, send := fun _ => pure () }

/-- How a pipe mistreats packets: each probability is in parts per
million, drawn from a generator seeded with `seed`. -/
structure Impairment where
  /-- Drop the packet. -/
  loss : Nat := 0
  /-- Deliver the packet twice. -/
  duplicate : Nat := 0
  /-- Hold the packet back and deliver it after the next one, or once the
  pipe is idle. -/
  reorder : Nat := 0
  seed : Nat := 0
  deriving Inhabited, Repr

/-- One direction of an in-memory link. -/
structure Pipe where
  queue : Std.CloseableChannel ByteArray
  /-- Where packets go, once someone attaches. -/
  receiver : IO.Promise (ByteArray → IO Unit)
  /-- Resolved when the delivery task has finished. -/
  finished : IO.Promise Unit

namespace Pipe

/-- A draw below `ppm` parts per million. -/
def chance (gen : StdGen) (ppm : Nat) : Bool × StdGen :=
  if ppm == 0 then (false, gen)
  else
    let (r, gen) := randNat gen 0 999_999
    (r < ppm, gen)

/-- Deliver a packet, ignoring the receiver's errors: they are the
receiver's to report. -/
def give (deliver : ByteArray → IO Unit) (p : ByteArray) : IO Unit :=
  try deliver p catch _ => pure ()

/-- The delivery loop: take each packet from the queue and pass it on,
mistreated as `imp` says, until the queue is closed and drained. -/
partial def deliverLoop (queue : Std.CloseableChannel ByteArray) (deliver : ByteArray → IO Unit)
    (imp : Impairment) (gen : StdGen) (held : Option ByteArray) : IO Unit := do
  -- With a packet held back, deliver it as soon as the queue is empty.
  let next ← match held with
    | none => IO.wait (← queue.recv)
    | some h => match ← queue.tryRecv with
      | some p => pure (some p)
      | none =>
        give deliver h
        deliverLoop queue deliver imp gen none
        return
  let some p := next | return
  let (lose, gen) := chance gen imp.loss
  if lose then return ← deliverLoop queue deliver imp gen held
  let (dup, gen) := chance gen imp.duplicate
  let (hold, gen) := chance gen imp.reorder
  if hold && held.isNone then
    if dup then give deliver p
    return ← deliverLoop queue deliver imp gen (some p)
  give deliver p
  if dup then give deliver p
  if let some h := held then give deliver h
  deliverLoop queue deliver imp gen none

/-- A pipe, with its delivery task waiting for a receiver. -/
def new (imp : Impairment := {}) : IO Pipe := do
  let queue ← Std.CloseableChannel.new
  let receiver ← IO.Promise.new
  let finished ← IO.Promise.new
  let _ ← IO.asTask (prio := .dedicated) do
    try
      if let some deliver ← IO.wait receiver.result? then
        deliverLoop queue deliver imp (mkStdGen imp.seed) none
    finally
      finished.resolve ()
  return { queue, receiver, finished }

/-- Queue a packet: dropped if the pipe is closed. -/
def send (p : Pipe) (packet : ByteArray) : IO Unit :=
  Functor.discard <| p.queue.trySend packet

/-- Close the pipe: it delivers what is queued, then its task finishes.
Without a receiver, what is queued is dropped. -/
def close (p : Pipe) : IO Unit := do
  try p.queue.close catch _ => pure ()
  p.receiver.resolve fun _ => pure ()

/-- Close the pipe and wait for its task to finish. -/
def shutdown (p : Pipe) : IO Unit := do
  p.close
  let _ ← IO.wait p.finished.result?

end Pipe

/-- One end of an in-memory link. -/
structure Port where
  /-- The link a stack at this end sends through. -/
  link : Link
  /-- Deliver the packets arriving at this end to `f`, normally a stack's
  `ingress`. Packets that arrive first wait until then. Only the first
  call has an effect. -/
  attach : (ByteArray → IO Unit) → BaseIO Unit
  /-- Stop both directions, waiting for their tasks to finish. -/
  shutdown : IO Unit

/-- A link that delivers a stack's packets back to it: a loopback link
(`isLoopback`). A stack on it that talks to itself over `::1` must hold
`::1`, and the interface then takes a packet to `::1` only from its own
addresses (`Interface.loopbackAllowed`, ADR 0015). -/
def loopback (mtu : Nat := 65535) : IO Port := do
  let pipe ← Pipe.new
  return { link := { mtu, send := pipe.send, isLoopback := true },
           attach := fun f => pipe.receiver.resolve f,
           shutdown := pipe.shutdown }

/-- Two ends of a link, packets from the first end going through a pipe
impaired by `aToB` and those from the second through one impaired by
`bToA`. -/
def pair (mtu : Nat := 1500) (aToB bToA : Impairment := {}) : IO (Port × Port) := do
  let ab ← Pipe.new aToB
  let ba ← Pipe.new bToA
  let stop : IO Unit := do ab.close; ba.close; ab.shutdown; ba.shutdown
  return ({ link := { mtu, send := ab.send },
            attach := fun f => ba.receiver.resolve f,
            shutdown := stop },
          { link := { mtu, send := ba.send },
            attach := fun f => ab.receiver.resolve f,
            shutdown := stop })

end Link

end Smollet
