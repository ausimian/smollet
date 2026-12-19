import Std.Time
import Std.Async.Select
import Std.Async.IO
import Smollet.Stack
import Smollet.Errno

/-!
# The socket API

`Smollet.TCP.Socket.Server` and `Client` mirror `Std.Async.TCP.Socket`
(ADR 0004): the same functions with the same signatures, except that `mk`
takes the stack to make the socket on. Porting code from Lean's sockets
means changing an import and how sockets are made.

Every call runs in the stack's owner task (ADR 0008). A call that cannot
finish yet, such as a receive with no data, waits there, retried whenever
its socket changes, and `Async` calls never block a thread to wait. The
calls typed `IO` block their thread for the owner's reply, so they must not
run on the owner's own thread.

Failures raise the `IO.Error` Lean's own sockets raise (ADR 0007,
ADR 0009); `Smollet.Errno` has the table.

## Semantics

- `send` completes once all its bytes are in the send buffer, not when
  they are acknowledged. Two `send`s on one socket at once may interleave.
- `listen` queues up to `backlog` connections that are not yet accepted
  (at least one); further SYNs are dropped silently, as Linux does.
- A connection closed by an RST, or by the user timeout
  (`Stack.Config.timeout`), raises its error once, from the next `connect`,
  `send` or `recv?`; later calls see the connection as gone.
- `close` sends a FIN once the send buffer has drained, or an RST when
  received data is unread, as Linux does, and waiting calls on the socket
  fail with `EBADF`. The stack keeps the connection until it has closed.
- `noDelay` disables Nagle's algorithm, as `TCP_NODELAY` does, whatever
  Lean's docstring says. On a server it applies to the connections it
  accepts afterwards.
- `keepAlive` sends a keep-alive after `delay` seconds without traffic and
  every `delay` seconds after that, smoltcp's single interval. It gives up
  only through the user timeout.
- A selector's wait for readiness is cancelled when it loses, for every
  selector on the socket at once, as libuv's `cancelRecv` and
  `cancelAccept` do.
- IPv6 addresses fail with `EAFNOSUPPORT` until IPv6 lands.
-/

namespace Smollet.TCP.Socket

open Std.Net (SocketAddress SocketAddressV4 IPAddr IPv4Addr)
open Std.Async (Async Selector)
open Std.Async.IO (AsyncRead AsyncWrite)
open Smollet.Errno

/-- A TCP server socket on a stack, accepting connections. -/
structure Server where
  private ofHandle ::
    stack : Stack
    handle : ListenerHandle
    id : Nat

/-- A TCP client socket on a stack: one connection, made by `connect` or
accepted by a server. -/
structure Client where
  private ofHandle ::
    stack : Stack
    handle : SocketHandle
    id : Nat

/-! ## Helpers -/

private def anyAddr : IPv4Addr := ⟨#v[0, 0, 0, 0]⟩

/-- The socket address of an endpoint: `0.0.0.0` with no address. -/
private def socketAddress (addr : Option IPAddr) (port : UInt16) : SocketAddress :=
  match addr.getD (.v4 anyAddr) with
  | .v4 addr => .v4 { addr, port }
  | .v6 addr => .v6 { addr, port }

/-- An IPv4 socket address, or `EAFNOSUPPORT`. -/
private def v4 : SocketAddress → Except IO.Error SocketAddressV4
  | .v4 a => .ok a
  | .v6 _ => .error familyNotSupported

private def liftExcept {α : Type} : Except IO.Error α → Async α
  | .ok a => pure a
  | .error e => throw e

/-- What a bound address means on the interface: `none` for any of its
addresses, or `EADDRNOTAVAIL` for one it lacks. -/
private def bindAddr (i : Interface) (a : IPAddr) : Except IO.Error (Option IPAddr) :=
  if isUnspecified a then .ok none
  else if i.hasIpAddr a then .ok (some a)
  else .error addressNotAvailable

/-- A socket for the stack's connections. -/
private def fresh (stack : Stack) : Socket :=
  (Socket.new stack.rxCapacity stack.txCapacity).setTimeout stack.timeout

/-- The keep-alive interval, as `Std.Async.TCP` checks it. -/
private def keepAliveDelay (delay : Std.Time.Second.Offset) : Except IO.Error Duration :=
  let seconds := delay.val.toNat
  if seconds < UInt32.size then .ok (Duration.ofMillis (seconds * 1000))
  else .error (.userError s!"keep-alive delay of {seconds} s is too large")

private def reasonError : CloseReason → IO.Error
  | .reset => connectionReset
  | .refused => connectionRefused
  | .timedOut => Smollet.Errno.timedOut

/-- The error a closed connection has still to raise, marked raised. -/
private def pendingError (slot : Slot) : Option (Slot × IO.Error) :=
  match slot.closedBy with
  | some r => if slot.errorReported then none else some ({ slot with errorReported := true }, reasonError r)
  | none => none

private def checkRecvSize (size : UInt64) : Except IO.Error Unit :=
  if size == 0 then .error (badArgument "receive buffer size must be positive")
  else if size.toNat ≥ 1 <<< 32 then
    .error (badArgument "receive buffer size must be smaller than 4 GiB")
  else .ok ()

private def checkSendSize (data : ByteArray) : Except IO.Error Unit :=
  if data.size ≥ 1 <<< 32 then .error (badArgument "buffer to send must be smaller than 4 GiB")
  else .ok ()

/-! ## Clients -/

namespace Client

/-- Apply `f` to the client's slot. `f` gives the slot back, with `none` to
wait, or whether it changed the socket and the result. A closed client
fails with `EBADF`. -/
@[inline] private def onSlot {α : Type} (c : Client) (i : Interface)
    (f : Slot → Slot × Option (Bool × Except IO.Error α)) : Interface × Option (Except IO.Error α) :=
  let (i, r) := i.withSlot c.handle.idx (some (false, .error badDescriptor)) fun slot =>
    if slot.id != c.id || slot.released then (some slot, some (false, .error badDescriptor))
    else let (slot, r) := f slot; (some slot, r)
  match r with
  | some (true, r) => (i.markSocket c.handle.idx, some r)
  | some (false, r) => (i, some r)
  | none => (i, none)

/-- `onSlot` for a call that never waits. -/
@[inline] private def onSlotNow {α : Type} (c : Client) (i : Interface)
    (f : Slot → Slot × Bool × Except IO.Error α) : Interface × Except IO.Error α :=
  match c.onSlot i fun slot => let (slot, changed, r) := f slot; (slot, some (changed, r)) with
  | (i, some r) => (i, r)
  | (i, none) => (i, .error badDescriptor)

/-- Run a call that never waits, blocking for its result. -/
private def call {α : Type} (c : Client) (f : Slot → Slot × Bool × Except IO.Error α) : IO α := do
  MonadExcept.ofExcept (← c.stack.step fun _ i => c.onSlotNow i f)

/-- Run a call, waiting in the owner until it can finish. -/
private def wait {α : Type} (c : Client) (f : Slot → Slot × Option (Bool × Except IO.Error α)) :
    Async α := do
  liftExcept (← c.stack.waitUntil (.socket c.handle) fun _ i => c.onSlot i f)

/-- Creates a new TCP client socket on `stack`. -/
def mk (stack : Stack) : IO Client := do
  let (handle, id) ← stack.step fun _ i =>
    let (i, h) := i.addSocket (fresh stack)
    (i, (h, (i.slotId? h).getD 0))
  return { stack, handle, id }

/-- Binds the socket to a local address before connecting. -/
def bind (c : Client) (addr : SocketAddress) : IO Unit := do
  let a ← MonadExcept.ofExcept (v4 addr)
  MonadExcept.ofExcept (← c.stack.step fun _ i =>
    let ad := bindAddr i a.addr
    c.onSlotNow i fun slot =>
      if slot.opened || slot.socket.state != .closed || slot.bound != {} then
        (slot, false, .error invalidArgument)
      else match ad with
        | .error e => (slot, false, .error e)
        | .ok ad => ({ slot with bound := { addr := ad, port := a.port } }, false, .ok ()))

/-- Start connecting: the first half of `connect`. -/
private def startConnect (c : Client) (now : Instant) (i : Interface) (remote : Endpoint) :
    Interface × Except IO.Error Unit :=
  let st := (i.slot? c.handle c.id).map fun slot => (slot.released, slot.socket.state)
  match st with
  | none | some (true, _) => (i, .error badDescriptor)
  | some (false, state) =>
    if state != .closed then (i, .error alreadyConnected)
    else match i.connectAt now c.handle remote with
      | .ok i => (i, .ok ())
      | .error .invalidState => (i, .error alreadyConnected)
      | .error .unaddressable => (i, .error networkUnreachable)
      | .error .addressInUse => (i, .error addressInUse)
      | .error .noFreePort => (i, .error addressNotAvailable)

/-- Whether a connection has left the handshake: the second half of
`connect`. -/
private def established (slot : Slot) : Slot × Option (Bool × Except IO.Error Unit) :=
  match slot.socket.state with
  | .synSent | .synReceived => (slot, none)
  | .closed => match pendingError slot with
    | some (slot, e) => (slot, some (false, .error e))
    | none => (slot, some (false, .error notConnected))
  | _ => (slot, some (false, .ok ()))

/-- Connects the client socket to the given address. -/
def connect (c : Client) (addr : SocketAddress) : Async Unit := do
  let a ← liftExcept (v4 addr)
  let remote : Endpoint := { addr := a.addr, port := a.port }
  liftExcept (← c.stack.stepAsync fun now i => c.startConnect now i remote)
  c.wait established

/-- Queue as much of `data` from `off` as fits, waiting for room, and give
how much was queued. -/
private def sendFrom (c : Client) (data : ByteArray) (off : Nat) : Async Nat :=
  c.wait fun slot =>
    if !slot.opened then (slot, some (false, .error notConnected))
    else match slot.socket.state with
      | .synSent | .synReceived => (slot, none)
      | _ =>
        if !slot.socket.maySend then
          match pendingError slot with
          | some (slot, e) => (slot, some (false, .error e))
          | none => (slot, some (false, .error brokenPipe))
        else if slot.socket.txBuffer.isFull then (slot, none)
        else
          -- Only what fits, so a large send is not copied whole each time.
          let chunk := data.extract off (off + slot.socket.txBuffer.window)
          let s := slot.socket
          match s.sendSlice chunk with
          | .ok (s, n) => ({ slot with socket := s }, some (true, .ok n))
          | .error _ => ({ slot with socket := s }, some (false, .error brokenPipe))

private partial def sendLoop (c : Client) (data : ByteArray) (off : Nat) : Async Unit := do
  let n ← c.sendFrom data off
  if off + n < data.size then c.sendLoop data (off + n)

/--
Sends multiple data buffers through the client socket. Throws an `IO.Error.invalidArgument` if a
buffer is 4 GiB or larger.
-/
def sendAll (c : Client) (data : Array ByteArray) : Async Unit := do
  for d in data do liftExcept (checkSendSize d)
  for d in data do c.sendLoop d 0

/--
Sends data through the client socket. Throws an `IO.Error.invalidArgument` if `data` is 4 GiB or
larger.
-/
def send (c : Client) (data : ByteArray) : Async Unit := do
  liftExcept (checkSendSize data)
  c.sendLoop data 0

/-- Receive up to `size` bytes, giving `none` to wait. -/
private def recvStep (size : Nat) (slot : Slot) : Slot × Option (Bool × Except IO.Error (Option ByteArray)) :=
  if slot.socket.canRecv then
    let s := slot.socket
    match s.recvSlice size with
    | .ok (s, b) => ({ slot with socket := s }, some (true, .ok (some b)))
    | .error _ => ({ slot with socket := s }, some (false, .ok none))
  else match pendingError slot with
  | some (slot, e) => (slot, some (false, .error e))
  | none =>
    if !slot.opened then (slot, some (false, .error notConnected))
    else match slot.socket.state with
      | .synSent | .synReceived => (slot, none)
      | _ =>
        if slot.socket.mayRecv then (slot, none)
        -- A reset already raised leaves no connection; an orderly close, the end of the stream.
        else if slot.closedBy.isSome then (slot, some (false, .error notConnected))
        else (slot, some (false, .ok none))

/-- Whether `recvStep` would finish now, without running it. -/
private def readable (slot : Slot) : Bool :=
  slot.socket.canRecv || (slot.closedBy.isSome && !slot.errorReported) || !slot.opened ||
    match slot.socket.state with
    | .synSent | .synReceived => false
    | _ => !slot.socket.mayRecv

/--
Receives data from the client socket. If data is received, it’s wrapped in .some. If EOF is reached,
the result is .none, indicating no more data is available. Receiving data in parallel on the same
socket is not supported. Furthermore calling this function in parallel with `recvSelector` is not
supported.

Throws an `IO.Error.invalidArgument` if `size` is 0 or at least 4 GiB.
-/
def recv? (c : Client) (size : UInt64) : Async (Option ByteArray) := do
  liftExcept (checkRecvSize size)
  c.wait (recvStep size.toNat)

/--
Creates a `Selector` that resolves once `c` has data available, up to at most `size` bytes,
and provides that data. It must not be used in parallel with `recv?`. Fails with an
`IO.Error.invalidArgument` if `size` is 0 or at least 4 GiB, like `recv?`.
-/
def recvSelector (c : Client) (size : UInt64) : Selector (Option ByteArray) where
  tryFn := do
    liftExcept (checkRecvSize size)
    match ← c.stack.stepAsync (fun _ i => c.onSlot i (recvStep size.toNat)) with
    | none => return none
    | some r => return some (← liftExcept r)
  registerFn waiter := do
    -- Wait for readiness without taking anything; receive only once the race is won.
    let ready ← c.stack.waitCancellable (.socket c.handle) fun _ i =>
      c.onSlot i fun slot => (slot, if readable slot then some (false, .ok ()) else none)
    IO.chainTask (t := ready.result?) fun
      | none => pure ()
      | some (.error e) | some (.ok (.error e)) =>
        waiter.race (lose := pure ()) fun p => p.resolve (.error e)
      | some (.ok (.ok ())) => waiter.race (lose := pure ()) fun p => do
        try
          let t ← (c.recv? size).toIO
          discard <| BaseIO.mapTask (t := t) p.resolve
        catch e => p.resolve (.error e)
  unregisterFn := c.stack.cancelWaits (.socket c.handle)

/-- Shuts down the write side of the client socket. -/
def shutdown (c : Client) : Async Unit := do
  liftExcept (← c.stack.stepAsync fun _ i => c.onSlotNow i fun slot =>
    if !slot.opened then (slot, false, .error notConnected)
    else match slot.socket.state with
      | .synReceived | .established | .closeWait =>
        let s := slot.socket
        ({ slot with socket := s.close }, true, .ok ())
      | .finWait1 | .finWait2 | .closing | .lastAck | .timeWait => (slot, false, .ok ())
      | _ => (slot, false, .error notConnected))

/--
Closes the client socket. Pending operations fail, and so does every later one. Closing twice does
nothing.
-/
def close (c : Client) : IO Unit := do
  try
    c.stack.step fun _ i =>
      match (i.slot? c.handle c.id).map fun slot => (slot.released, slot.socket.canRecv) with
      | some (false, unread) =>
        let i := i.modifySocket c.handle fun s => if unread then s.abort else s.close
        (i.release c.handle, ())
      | _ => (i, ())
  catch _ =>
    -- The stack has stopped, which closed everything.
    pure ()

/-- Gets the remote address of the client socket. -/
def getPeerName (c : Client) : IO SocketAddress :=
  c.call fun slot => match slot.socket.remoteEndpoint with
    | some ep => (slot, false, .ok (socketAddress (some ep.addr) ep.port))
    | none => (slot, false, .error notConnected)

/-- Gets the local address of the client socket. -/
def getSockName (c : Client) : IO SocketAddress :=
  c.call fun slot => match slot.socket.localEndpoint with
    | some ep => (slot, false, .ok (socketAddress (some ep.addr) ep.port))
    | none => (slot, false, .ok (socketAddress slot.bound.addr slot.bound.port))

/-- Disables Nagle's algorithm for the client socket, as `TCP_NODELAY` does. -/
def noDelay (c : Client) : IO Unit :=
  c.call fun slot =>
    let s := slot.socket
    ({ slot with socket := s.setNagleEnabled false }, true, .ok ())

/-- Enables TCP keep-alive with a specified delay for the client socket. -/
def keepAlive (c : Client) (enable : Bool) (delay : Std.Time.Second.Offset)
    (_ : delay.val ≥ 0 := by decide) : IO Unit := do
  let d ← MonadExcept.ofExcept (keepAliveDelay delay)
  -- libuv refuses to enable keep-alives with no delay.
  if enable && d.micros == 0 then throw invalidArgument
  c.call fun slot =>
    let s := slot.socket
    ({ slot with socket := s.setKeepAlive (if enable then some d else none) }, true, .ok ())

end Client

instance : AsyncRead Client (Option ByteArray) where
  read c := c.recv? 65536

instance : AsyncWrite Client ByteArray where
  write := Client.send
  writeAll := Client.sendAll

/-! ## Servers -/

namespace Server

/-- Apply `f` to the server's listener. A closed server fails with `EBADF`. -/
@[inline] private def onListener {α : Type} (s : Server) (i : Interface)
    (f : Listener → Interface → Interface × Except IO.Error α) : Interface × Except IO.Error α :=
  match i.listenerWithId? s.handle s.id with
  | none => (i, .error badDescriptor)
  | some l => f l i

/-- Run a call on the listener, blocking for its result. -/
private def call {α : Type} (s : Server)
    (f : Listener → Interface → Interface × Except IO.Error α) : IO α := do
  MonadExcept.ofExcept (← s.stack.step fun _ i => s.onListener i f)

/-- Creates a new TCP server socket on `stack`. -/
def mk (stack : Stack) : IO Server := do
  let (handle, id) ← stack.step fun _ i =>
    let (i, h) := i.reserveListener (fresh stack)
    (i, (h, ((i.listener? h).map (·.id)).getD 0))
  return { stack, handle, id }

/-- Give the listener an ephemeral port on `addr`, if it has no port. -/
private def ensureBound (s : Server) (l : Listener) (i : Interface) (addr : Option IPAddr) :
    Except IO.Error Interface :=
  if l.template.listenEndpoint.port != 0 then .ok i
  else match i.ephemeralPortOn addr with
    | none => .error addressNotAvailable
    | some (i, port) => .ok (i.modifyTemplate s.handle ({ · with listenEndpoint := { addr, port } }))

/--
Binds the server socket to the specified address. Address reuse is enabled to allow rebinding the
same address: two servers may bind it, and the second to listen fails.
-/
def bind (s : Server) (addr : SocketAddress) : IO Unit := do
  let a ← MonadExcept.ofExcept (v4 addr)
  s.call fun l i =>
    if l.template.state == .listen || l.template.listenEndpoint != {} then (i, .error invalidArgument)
    else match bindAddr i a.addr with
      | .error e => (i, .error e)
      | .ok ad =>
        if a.port == 0 then match s.ensureBound l i ad with
          | .ok i => (i, .ok ())
          | .error e => (i, .error e)
        else (i.modifyTemplate s.handle ({ · with listenEndpoint := { addr := ad, port := a.port } }),
          .ok ())

/-- Listens for incoming connections with the given backlog, binding to an
ephemeral port first if the socket is not bound. -/
def listen (s : Server) (backlog : UInt32) : IO Unit :=
  s.call fun l i =>
    match s.ensureBound l i none with
    | .error e => (i, .error e)
    | .ok i => match i.startListening s.handle (max backlog.toNat 1) with
      | .ok i => (i, .ok ())
      | .error .addressInUse => (i, .error addressInUse)
      | .error _ => (i, .error invalidArgument)

/-- Take a connection that has finished its handshake, if there is one. -/
private def acceptStep (s : Server) (i : Interface) : Interface × Except IO.Error (Option Client) :=
  s.onListener i fun l i =>
    if l.template.state != .listen then (i, .error invalidArgument)
    else match i.accept s.handle with
      | (i, none) => (i, .ok none)
      | (i, some h) =>
        let (i, id) := i.withSlot h.idx 0 fun slot => (some { slot with opened := true }, slot.id)
        (i, .ok (some { stack := s.stack, handle := h, id }))

/-- Accepts an incoming connection. -/
def accept (s : Server) : Async Client := do
  liftExcept (← s.stack.waitUntil (.listener s.handle) fun _ i =>
    match s.acceptStep i with
    | (i, .ok none) => (i, none)
    | (i, .ok (some c)) => (i, some (.ok c))
    | (i, .error e) => (i, some (.error e)))

/-- Tries to accept an incoming connection. -/
def tryAccept (s : Server) : IO (Option Client) := do
  MonadExcept.ofExcept (← s.stack.step fun _ i => s.acceptStep i)

/-- Whether `acceptStep` would finish now, without taking a connection. -/
private def acceptable (s : Server) (i : Interface) : Option (Except IO.Error Unit) :=
  match i.listenerWithId? s.handle s.id with
  | none => some (.error badDescriptor)
  | some l =>
    if l.template.state != .listen then some (.error invalidArgument)
    else if l.queue.any fun c => match i.socket? c with
        | some sk => sk.state != .synReceived
        | none => false then some (.ok ())
    else none

/--
Creates a `Selector` that resolves once `s` has a connection available. Calling this function
does not start the connection wait, so it must not be called in parallel with `accept`.
-/
def acceptSelector (s : Server) : Selector Client where
  tryFn := do liftExcept (← s.stack.stepAsync fun _ i => s.acceptStep i)
  registerFn waiter := do
    let ready ← s.stack.waitCancellable (.listener s.handle) fun _ i => (i, s.acceptable i)
    IO.chainTask (t := ready.result?) fun
      | none => pure ()
      | some res =>
        waiter.race (lose := pure ()) fun promise => do
          -- A connection is pending, so this accept does not wait.
          match ← (do MonadExcept.ofExcept (res.bind fun r => r); s.tryAccept).toBaseIO with
          | .ok (some client) => promise.resolve (.ok client)
          | .ok none =>
            promise.resolve (.error (.userError "the pending connection was accepted concurrently"))
          | .error e => promise.resolve (.error e)
  unregisterFn := s.stack.cancelWaits (.listener s.handle)

/--
Closes the server socket: it stops listening, the connections it has not
yet accepted are reset, a pending accept fails, and so does every later
operation. Closing twice does nothing.
-/
def close (s : Server) : IO Unit := do
  try
    s.stack.step fun _ i =>
      if (i.listenerWithId? s.handle s.id).isSome then (i.unlisten s.handle, ()) else (i, ())
  catch _ =>
    -- The stack has stopped, which closed everything.
    pure ()

/-- Gets the local address of the server socket. -/
def getSockName (s : Server) : IO SocketAddress :=
  s.call fun l i =>
    let ep := l.template.listenEndpoint
    (i, .ok (socketAddress ep.addr ep.port))

/-- Disables Nagle's algorithm for the client sockets this server accepts
from now on, as `TCP_NODELAY` does. -/
def noDelay (s : Server) : IO Unit :=
  s.call fun _ i => (i.modifyTemplate s.handle (·.setNagleEnabled false), .ok ())

/-- Enables TCP keep-alive for the client sockets this server accepts from
now on. -/
def keepAlive (s : Server) (enable : Bool) (delay : Std.Time.Second.Offset)
    (_ : delay.val ≥ 1 := by decide) : IO Unit := do
  let d ← MonadExcept.ofExcept (keepAliveDelay delay)
  s.call fun _ i =>
    (i.modifyTemplate s.handle (·.setKeepAlive (if enable then some d else none)), .ok ())

end Server

end Smollet.TCP.Socket
