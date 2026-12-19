import Smollet
import Tests.Harness

/-!
# The socket API

`Smollet.TCP.Socket.Server` and `Client` over the in-memory links: data
both ways, each failure raising the `IO.Error` that ADR 0007 and ADR 0009
give (what Lean's own sockets raised on macOS), and the selectors. Every
wait is bounded, so a missed wake-up fails the test instead of hanging it.
-/

namespace Smollet.Tests.Socket

open Smollet Smollet.TCP Smollet.Errno
open Smollet.TCP.Socket (Server Client)
open Std.Async (Async Selectable)
open Std.Net (IPv4Addr SocketAddress)

instance : Repr IPv4Addr := ⟨fun a _ => toString a⟩

def addr (a b c d : UInt8) : IPv4Addr := ⟨#v[a, b, c, d]⟩

def sa (a : IPv4Addr) (port : UInt16) : SocketAddress := .v4 { addr := a, port }

def cidr (a : IPv4Addr) : Cidr := { address := a, prefixLen := 24 }

/-- Run `x`, giving up after `ms` milliseconds. -/
def await {α : Type} (x : Async α) (ms : UInt32 := 5_000) : IO (Except IO.Error α) := do
  let t ← x.toIO
  -- A libuv timer, stopped afterwards: a sleeping thread would hold up the
  -- process's exit.
  let sleep ← (Std.Async.Sleep.mk (.ofNat ms.toNat)).block
  let timeout ← sleep.wait.toIO
  let timedOut : Task (Except IO.Error α) :=
    Task.map (sync := true) (fun _ => .error (.userError s!"timed out after {ms} ms")) timeout
  let r ← IO.waitAny [t, timedOut]
  sleep.stop
  return r

/-- The constructor, code and message of an error. -/
def describe : IO.Error → String × UInt32 × String
  | .resourceVanished c d => ("resourceVanished", c, d)
  | .noSuchThing _ c d => ("noSuchThing", c, d)
  | .timeExpired c d => ("timeExpired", c, d)
  | .resourceBusy c d => ("resourceBusy", c, d)
  | .unsupportedOperation c d => ("unsupportedOperation", c, d)
  | .invalidArgument _ c d => ("invalidArgument", c, d)
  | .alreadyExists _ c d => ("alreadyExists", c, d)
  | e => ("other", 0, toString e)

/-- `r` failed with constructor `ctor` and `errno`'s code and message. -/
def expectErr {α : Type} (name : String) (r : Except IO.Error α) (ctor : String) (errno : Errno) :
    TestM Unit :=
  match r with
  | .ok _ => check name false "succeeded"
  | .error e => checkEq name (describe e) (ctor, errno.code, errno.details)

def expectOk {α : Type} (name : String) (r : Except IO.Error α) : TestM (Option α) :=
  match r with
  | .ok a => return some a
  | .error e => do check name false (toString e); return none

def port (a : SocketAddress) : UInt16 :=
  match a with
  | .v4 a => a.port
  | .v6 a => a.port

def host (a : SocketAddress) : Option IPv4Addr :=
  match a with
  | .v4 a => some a.addr
  | .v6 _ => none

/-- `n` bytes of a pattern that does not repeat every 256. -/
def pattern (n : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity n
  for k in [0:n] do b := b.push (k * 7 + k / 251).toUInt8
  return b

/-- Read until the end of the stream. -/
partial def recvAll (c : Client) (acc : ByteArray := .empty) : Async ByteArray := do
  match ← c.recv? 65536 with
  | some b => recvAll c (acc ++ b)
  | none => return acc

/-- Two stacks on an in-memory pair: 10.0.0.1 and 10.0.0.2. -/
def withPair (f : Stack → Stack → TestM Unit) (aToB bToA : Link.Impairment := {})
    (cfg : Stack.Config := { addresses := [] }) : TestM Unit := do
  let (pa, pb) ← Link.pair 1500 aToB bToA
  let a ← Stack.onPort pa { cfg with addresses := [cidr (addr 10 0 0 1)] }
  let b ← Stack.onPort pb { cfg with addresses := [cidr (addr 10 0 0 2)] }
  f a b
  a.stop
  b.stop
  pa.shutdown

/-- A server on `b` port 80 and a client on `a` connected to it, accepted. -/
def connected (a b : Stack) : TestM (Option (Server × Client × Client)) := do
  let srv ← Server.mk b
  srv.bind (sa (addr 0 0 0 0) 80)
  srv.listen 4
  let c ← Client.mk a
  let accepted ← IO.asTask (await srv.accept)
  let some () ← expectOk "connect" (← await (c.connect (sa (addr 10 0 0 2) 80))) | return none
  let some s ← expectOk "accept" (← IO.ofExcept accepted.get) | return none
  return some (srv, c, s)

/-! ## Moving data -/

/-- Send `n` bytes from a client to a server and back, closing after
sending: what arrives must be what was sent. -/
def echo (name : String) (aToB bToA : Link.Impairment) (n : Nat) (ms : UInt32) : TestM Unit :=
  withPair (aToB := aToB) (bToA := bToA) fun a b => do
    let some (srv, c, s) ← connected a b | return
    let data := pattern n
    let received ← IO.asTask (await (recvAll s) ms)
    let some () ← expectOk s!"{name}: send" (← await (c.send data) ms) | return
    -- Closing at once still delivers every byte, then the end of the stream.
    c.close
    let some got ← expectOk s!"{name}: receive" (← IO.ofExcept received.get) | return
    checkEq s!"{name}: bytes received" got.size data.size
    check s!"{name}: bytes intact" (got.data == data.data)
    s.close
    srv.close

def loopback : TestM Unit := do
  let p ← Link.loopback
  let st ← Stack.onPort p { addresses := [{ address := addr 127 0 0 1, prefixLen := 8 }] }
  let srv ← Server.mk st
  srv.listen 1
  let local_ ← srv.getSockName
  checkEq "loopback: unbound listen gets any address" (host local_) (some (addr 0 0 0 0))
  check "loopback: unbound listen gets an ephemeral port" (port local_ ≥ 49152)
  let c ← Client.mk st
  -- Accept, then an `IO` call on the accepted socket, in one `Async`: the
  -- continuation must not run on the owner's thread, where the call would
  -- wait for itself.
  let accepted ← IO.asTask (await (do
    let s ← srv.accept
    let peer ← s.getPeerName
    let mine ← s.getSockName
    return (s, peer, mine)))
  let some () ← expectOk "loopback: connect"
    (← await (c.connect (sa (addr 127 0 0 1) (port local_)))) | return
  let some (s, peer, mine) ← expectOk "loopback: accept" (← IO.ofExcept accepted.get) | return
  checkEq "loopback: peer name" (port peer) (port (← c.getSockName))
  checkEq "loopback: sock name" (port mine) (port local_)
  checkEq "loopback: client peer name" (host (← c.getPeerName)) (some (addr 127 0 0 1))
  let some () ← expectOk "loopback: send" (← await (c.send (pattern 1000))) | return
  let some got ← expectOk "loopback: recv" (← await (s.recv? 10)) | return
  checkEq "loopback: recv at most size" (got.map (·.size)) (some 10)
  -- Through `AsyncWrite` and `AsyncRead`.
  let some () ← expectOk "loopback: write" (← await (Std.Async.IO.AsyncWrite.writeAll s
    #[(pattern 20).extract 0 10, (pattern 20).extract 10 20])) | return
  IO.sleep 50
  let some got ← expectOk "loopback: read"
    (← await (Std.Async.IO.AsyncRead.read (β := Option ByteArray) c)) | return
  checkEq "loopback: read what was written" (got.map (·.data)) (some (pattern 20).data)
  c.close
  s.close
  srv.close
  st.stop
  p.shutdown

/-! ## Failures -/

def failures : TestM Unit := withPair fun a b => do
  -- Before connecting.
  let c ← Client.mk a
  expectErr "recv before connect" (← await (c.recv? 10)) "invalidArgument" enotconn
  expectErr "send before connect" (← await (c.send (pattern 1))) "invalidArgument" enotconn
  expectErr "shutdown before connect" (← await c.shutdown) "invalidArgument" enotconn
  expectErr "peer name before connect" (← c.getPeerName.toBaseIO) "invalidArgument" enotconn
  checkEq "sock name before bind" (port (← c.getSockName)) 0
  -- Arguments `Std.Async.TCP` checks itself.
  expectErr "recv size 0" (← await (c.recv? 0)) "invalidArgument"
    { einval with details := "receive buffer size must be positive" }
  expectErr "recv size 4 GiB" (← await (c.recv? ((1 : UInt64) <<< 32))) "invalidArgument"
    { einval with details := "receive buffer size must be smaller than 4 GiB" }
  expectErr "keep-alive delay 0" (← (c.keepAlive true 0).toBaseIO) "invalidArgument" einval
  -- Addresses.
  let v6 : SocketAddress := .v6 { addr := ⟨#v[0, 0, 0, 0, 0, 0, 0, 1]⟩, port := 80 }
  expectErr "ipv6 connect" (← await (c.connect v6)) "unsupportedOperation" eafnosupport
  expectErr "ipv6 bind" (← (c.bind v6).toBaseIO) "unsupportedOperation" eafnosupport
  let s3 ← Server.mk b
  expectErr "bind an address the stack lacks" (← (s3.bind (sa (addr 10 9 9 9) 0)).toBaseIO)
    "unsupportedOperation" eaddrnotavail
  expectErr "accept before listen" (← await s3.accept) "invalidArgument" einval
  s3.close
  -- Nothing listening: refused.
  expectErr "refused" (← await (c.connect (sa (addr 10 0 0 2) 81))) "noSuchThing" econnrefused
  -- Bound to a port, then connected from it.
  let c2 ← Client.mk a
  c2.bind (sa (addr 10 0 0 1) 40000)
  checkEq "sock name after bind" (port (← c2.getSockName)) 40000
  expectErr "bind twice" (← (c2.bind (sa (addr 10 0 0 1) 40001)).toBaseIO) "invalidArgument" einval
  let srv ← Server.mk b
  srv.bind (sa (addr 10 0 0 2) 80)
  -- Binding a bound endpoint again succeeds; listening on it twice does not.
  let srv2 ← Server.mk b
  srv2.bind (sa (addr 0 0 0 0) 80)
  srv.listen 4
  srv.listen 4
  expectErr "listen in use" (← (srv2.listen 4).toBaseIO) "resourceBusy" eaddrinuse
  expectErr "bind after listen" (← (srv.bind (sa (addr 10 0 0 2) 81)).toBaseIO)
    "invalidArgument" einval
  checkEq "try accept: none" ((← srv.tryAccept).isSome) false
  let some () ← expectOk "connect" (← await (c2.connect (sa (addr 10 0 0 2) 80))) | return
  checkEq "connected from bound port" (port (← c2.getSockName)) 40000
  expectErr "connect again" (← await (c2.connect (sa (addr 10 0 0 2) 80))) "alreadyExists" eisconn
  expectErr "bind after connect" (← (c2.bind (sa (addr 0 0 0 0) 0)).toBaseIO) "invalidArgument" einval
  IO.sleep 50
  let some s ← srv.tryAccept | check "try accept: some" false
  -- Shut down: sending fails, and the peer reads the end of the stream.
  let some () ← expectOk "shutdown" (← await c2.shutdown) | return
  expectErr "send after shutdown" (← await (c2.send (pattern 1))) "resourceVanished" epipe
  let some r ← expectOk "recv after peer shutdown" (← await (s.recv? 10)) | return
  checkEq "end of stream" (r.map (·.size)) none
  -- Closed: everything fails, and closing again does nothing.
  let pending ← IO.asTask (await (c2.recv? 10))
  IO.sleep 50
  c2.close
  expectErr "pending recv at close" (← IO.ofExcept pending.get) "invalidArgument" ebadf
  expectErr "recv after close" (← await (c2.recv? 10)) "invalidArgument" ebadf
  expectErr "send after close" (← await (c2.send (pattern 1))) "invalidArgument" ebadf
  expectErr "peer name after close" (← c2.getPeerName.toBaseIO) "invalidArgument" ebadf
  c2.close
  -- A closed server: a pending accept fails, as does every later call.
  let accepting ← IO.asTask (await srv.accept)
  IO.sleep 50
  srv.close
  expectErr "pending accept at close" (← IO.ofExcept accepting.get) "invalidArgument" ebadf
  expectErr "accept after close" (← await srv.accept) "invalidArgument" ebadf
  expectErr "sock name after close" (← srv.getSockName.toBaseIO) "invalidArgument" ebadf
  srv.close
  s.close
  srv2.close

/-- The peer closes with data unread, which resets the connection. -/
def reset : TestM Unit := withPair fun a b => do
  let some (srv, c, s) ← connected a b | return
  let some () ← expectOk "reset: send" (← await (c.send (pattern 3))) | return
  IO.sleep 50
  s.close
  IO.sleep 50
  -- Raised once, then the connection is gone.
  expectErr "reset: recv" (← await (c.recv? 10)) "resourceVanished" econnreset
  expectErr "reset: recv again" (← await (c.recv? 10)) "invalidArgument" enotconn
  expectErr "reset: send" (← await (c.send (pattern 1))) "resourceVanished" epipe
  c.close
  srv.close

/-- A server closed with a connection not yet accepted resets it. -/
def unaccepted : TestM Unit := withPair fun a b => do
  let srv ← Server.mk b
  srv.bind (sa (addr 10 0 0 2) 80)
  srv.listen 4
  let c ← Client.mk a
  let some () ← expectOk "unaccepted: connect" (← await (c.connect (sa (addr 10 0 0 2) 80))) | return
  srv.close
  expectErr "unaccepted: reset" (← await (c.recv? 10)) "resourceVanished" econnreset
  c.close

/-- The user timeout gives up on a peer that never answers. -/
def timeout : TestM Unit := do
  let st ← Stack.new Link.discard
    { addresses := [cidr (addr 10 0 0 1)], timeout := some (Duration.ofMillis 300) }
  let c ← Client.mk st
  expectErr "timed out" (← await (c.connect (sa (addr 10 0 0 2) 80))) "timeExpired" etimedout
  c.close
  st.stop

/-- A stack with no address reaches nobody. -/
def unreachable : TestM Unit := do
  let st ← Stack.new Link.discard { addresses := [] }
  let c ← Client.mk st
  expectErr "unreachable" (← await (c.connect (sa (addr 10 0 0 2) 80))) "noSuchThing" enetunreach
  st.stop

/-- The codes are the host's: what Lean's own sockets gave on macOS, and
Linux's errno values elsewhere. -/
def codes : TestM Unit := do
  let all := [econnreset, epipe, econnrefused, enetunreach, etimedout, eaddrinuse, eaddrnotavail,
    eafnosupport, enotconn, ebadf, einval, eisconn]
  if System.Platform.isOSX then
    checkEq "darwin codes" (all.map (·.code)) [54, 32, 61, 51, 60, 48, 49, 47, 57, 9, 22, 56]
  else
    checkEq "linux codes" (all.map (·.code)) [104, 32, 111, 101, 110, 98, 99, 97, 107, 9, 22, 106]

/-! ## Selectors -/

def selectors : TestM Unit := withPair fun a b => do
  let srv ← Server.mk b
  srv.bind (sa (addr 10 0 0 2) 80)
  srv.listen 4
  -- Nothing to accept: the timer wins, and the accept wait is cancelled.
  let r ← await (do
    Selectable.one #[
      .case srv.acceptSelector (fun _ => pure "accept"),
      .case (← Std.Async.Selector.sleep 50) (fun _ => pure "timer")])
  checkEq "accept selector: timer" (r.toOption) (some "timer")
  let c ← Client.mk a
  let picked ← IO.asTask (await (do
    Selectable.one #[
      .case srv.acceptSelector (fun s => pure (some s)),
      .case (← Std.Async.Selector.sleep 5_000) (fun _ => pure none)]))
  let some () ← expectOk "selectors: connect" (← await (c.connect (sa (addr 10 0 0 2) 80))) | return
  let some (some s) ← expectOk "accept selector" (← IO.ofExcept picked.get)
    | check "accept selector: accepted" false
  -- Nothing to read, many times over: the timer wins each time.
  let mut timers := 0
  for _ in [0:20] do
    let r ← await (do
      Selectable.one #[
        .case (s.recvSelector 100) (fun _ => pure false),
        .case (← Std.Async.Selector.sleep 5) (fun _ => pure true)])
    if r.toOption == some true then timers := timers + 1
  checkEq "recv selector: timer" timers 20
  -- Data arrives: the receive wins, with the data.
  let picked ← IO.asTask (await (do
    Selectable.one #[
      .case (s.recvSelector 100) (fun d => pure d),
      .case (← Std.Async.Selector.sleep 5_000) (fun _ => pure none)]))
  let some () ← expectOk "selectors: send" (← await (c.send (pattern 7))) | return
  let some got ← expectOk "recv selector" (← IO.ofExcept picked.get) | return
  checkEq "recv selector: data" (got.map (·.data)) (some (pattern 7).data)
  -- Data already there: `tryFn` takes it without waiting.
  let some () ← expectOk "selectors: send again" (← await (c.send (pattern 3))) | return
  IO.sleep 50
  let r ← await (Selectable.tryOne #[.case (s.recvSelector 100) (fun d => pure d)])
  checkEq "recv selector: try" (r.toOption.map (·.map (·.map (·.size)))) (some (some (some 3)))
  c.close
  s.close
  srv.close

def suite : TestM Unit := do
  codes
  loopback
  echo "echo" {} {} 200_000 10_000
  echo "lossy echo" { loss := 20_000, duplicate := 10_000, reorder := 20_000, seed := 3 }
    { loss := 20_000, duplicate := 10_000, reorder := 20_000, seed := 4 } 200_000 60_000
  failures
  reset
  unaccepted
  timeout
  unreachable
  selectors

end Smollet.Tests.Socket
