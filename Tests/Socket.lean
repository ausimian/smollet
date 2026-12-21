import Smollet
import Tests.Harness

/-!
# The socket API

`Smollet.TCP.Socket.Server` and `Client` over the in-memory links: data
both ways, each failure raising the `IO.Error` that ADR 0007 and ADR 0009
give (what Lean's own sockets raised on macOS), the selectors, and both
families, as ADR 0012's table gives them (what Lean's own sockets do,
dual-stack). Every wait is bounded, so a missed wake-up fails the test
instead of hanging it.
-/

namespace Smollet.Tests.Socket

open Smollet Smollet.TCP Smollet.Errno
open Smollet.TCP.Socket (Server Client)
open Std.Async (Async Selectable)
open Std.Net (IPv4Addr IPv6Addr SocketAddress)

instance : Repr IPv4Addr := ⟨fun a _ => toString a⟩

def addr (a b c d : UInt8) : IPv4Addr := ⟨#v[a, b, c, d]⟩

def sa (a : IPv4Addr) (port : UInt16) : SocketAddress := .v4 { addr := a, port }

def cidr (a : IPv4Addr) : Cidr := { address := a, prefixLen := 24 }

/-- `fd00::n`, a unique local address. -/
def ula (n : UInt16) : IPv6Addr := IPv6Addr.ofParts 0xfd00 0 0 0 0 0 0 n

def sa6 (a : IPv6Addr) (port : UInt16) : SocketAddress := .v6 { addr := a, port }

/-- `[::ffff:a]:port`, IPv4's `a` to an IPv6 socket. -/
def mapped (a : IPv4Addr) (port : UInt16) : SocketAddress := sa6 (ipv4Mapped a) port

def any4 (port : UInt16) : SocketAddress := sa (addr 0 0 0 0) port
def any6 (port : UInt16) : SocketAddress := sa6 (IPv6Addr.ofParts 0 0 0 0 0 0 0 0) port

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

/-- A socket address's address as Lean prints it, IPv6 in brackets. -/
def hostOf (a : SocketAddress) : String :=
  match a with
  | .v4 a => toString a.addr
  | .v6 a => s!"[{a.addr}]"

/-- A socket address as Lean prints it. -/
def showSA (a : SocketAddress) : String := s!"{hostOf a}:{port a}"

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
  -- Addresses. These stacks have no IPv6 address: an OS has no route, where
  -- smoltcp would send from `::1`.
  expectErr "ipv6 connect without an ipv6 address" (← await (c.connect (sa6 (ula 2) 80)))
    "noSuchThing" enetunreach
  expectErr "ipv6 bind without an ipv6 address" (← (c.bind (sa6 (ula 1) 0)).toBaseIO)
    "unsupportedOperation" eaddrnotavail
  let s3 ← Server.mk b
  expectErr "bind an address the stack lacks" (← (s3.bind (sa (addr 10 9 9 9) 0)).toBaseIO)
    "unsupportedOperation" eaddrnotavail
  expectErr "accept before listen" (← await s3.accept) "invalidArgument" einval
  s3.close
  -- Nothing listening: refused.
  expectErr "refused" (← await (c.connect (sa (addr 10 0 0 2) 81))) "noSuchThing" econnrefused
  -- Bound to any address and no port, then bound again.
  let c1 ← Client.mk a
  c1.bind (any4 0)
  expectErr "bind twice, the first to 0.0.0.0:0" (← (c1.bind (sa (addr 10 0 0 1) 0)).toBaseIO)
    "invalidArgument" einval
  c1.close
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

/-- A stack with no address reaches nobody, and one whose only address is
`::1` reaches nobody but itself: `::1` is never the source for another
host (#72), where smoltcp would send from it. -/
def unreachable : TestM Unit := do
  let st ← Stack.new Link.discard { addresses := [] }
  let c ← Client.mk st
  expectErr "unreachable" (← await (c.connect (sa (addr 10 0 0 2) 80))) "noSuchThing" enetunreach
  st.stop
  let port ← Link.loopback
  let st ← Stack.onPort port { addresses := [{ address := .v6 ipv6Loopback, prefixLen := 128 }] }
  for target in [sa6 (ula 2) 80, sa6 (IPv6Addr.ofParts 0x2001 0xdb8 0 0 0 0 0 1) 80,
      sa6 (IPv6Addr.ofParts 0xfe80 0 0 0 0 0 0 2) 80] do
    let c ← Client.mk st
    expectErr s!"::1 alone: connect to {showSA target}" (← await (c.connect target)) "noSuchThing"
      enetunreach
    c.close
  st.stop
  port.shutdown
  -- Nor does a stack that lacks ::1 reach [::1].
  for (name, address) in [("ipv4 only", cidr (addr 10 0 0 1)),
      ("fd00::1 only", { address := .v6 (ula 1), prefixLen := 64 })] do
    let st ← Stack.new Link.discard { addresses := [address] }
    let c ← Client.mk st
    expectErr s!"{name}: connect to [::1]" (← await (c.connect (sa6 ipv6Loopback 80))) "noSuchThing"
      enetunreach
    c.close
    st.stop
  -- Bound to an address, the same: [fd00::1] does not reach [::1] on a
  -- stack without ::1 (ADR 0016).
  let st ← Stack.new Link.discard { addresses := [{ address := .v6 (ula 1), prefixLen := 64 }] }
  let c ← Client.mk st
  c.bind (sa6 (ula 1) 0)
  expectErr "bound to [fd00::1]: connect to [::1]" (← await (c.connect (sa6 ipv6Loopback 80)))
    "noSuchThing" enetunreach
  c.close
  st.stop

/-- A client bound to `[::1]` reaches `[::1]` and its stack's own
addresses, whose packets never leave the stack, and no other host: that
raises `EHOSTUNREACH`, as Lean's own sockets do on macOS (ADR 0016, #80).
RFC 6724 §4 makes a given source that is not a candidate an error, and RFC
4291 §2.5.3 keeps `::1` inside the node. smoltcp sent from `::1` and the
connection never completed. -/
def boundLoopback : TestM Unit := do
  let port ← Link.loopback
  let st ← Stack.onPort port { addresses := [{ address := .v6 ipv6Loopback, prefixLen := 128 },
                                             { address := .v6 (ula 1), prefixLen := 64 }] }
  for target in [sa6 (ula 2) 80, sa6 (IPv6Addr.ofParts 0x2001 0xdb8 0 0 0 0 0 1) 80,
      sa6 (IPv6Addr.ofParts 0xfe80 0 0 0 0 0 0 2) 80] do
    let c ← Client.mk st
    c.bind (sa6 ipv6Loopback 0)
    expectErr s!"bound to [::1]: connect to {showSA target}" (← await (c.connect target))
      "noSuchThing" ehostunreach
    c.close
  -- To its own addresses it connects.
  let srv ← Server.mk st
  srv.bind (any6 80)
  srv.listen 4
  for target in [sa6 ipv6Loopback 80, sa6 (ula 1) 80] do
    let c ← Client.mk st
    c.bind (sa6 ipv6Loopback 0)
    let accepted ← IO.asTask (await srv.accept)
    let some () ← expectOk s!"bound to [::1]: connect to {showSA target}"
      (← await (c.connect target)) | return
    let some s ← expectOk s!"bound to [::1]: accept from {showSA target}"
      (← IO.ofExcept accepted.get) | return
    checkEq s!"bound to [::1]: {showSA target}: peer" (hostOf (← s.getPeerName)) "[::1]"
    s.close
    c.close
  srv.close
  st.stop
  port.shutdown

/-- The codes are the host's: what Lean's own sockets gave on macOS, and
Linux's errno values elsewhere. -/
def codes : TestM Unit := do
  let all := [econnreset, epipe, econnrefused, enetunreach, etimedout, eaddrinuse, eaddrnotavail,
    eafnosupport, enotconn, ebadf, einval, eisconn, ehostunreach]
  if System.Platform.isOSX then
    checkEq "darwin codes" (all.map (·.code)) [54, 32, 61, 51, 60, 48, 49, 47, 57, 9, 22, 56, 65]
  else
    checkEq "linux codes" (all.map (·.code)) [104, 32, 111, 101, 110, 98, 99, 97, 107, 9, 22, 106, 113]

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

/-! ## Both families

ADR 0012's table, row by row, and the cases it settles, over a pair of
stacks with an address of each family: 10.0.0.1 and `fd00::1`, 10.0.0.2
and `fd00::2`. `127.0.0.1` and `[::1]` in the table are the server's
own 10.0.0.2 and `fd00::2` here. -/

def a4 : IPv4Addr := addr 10 0 0 1
def b4 : IPv4Addr := addr 10 0 0 2
def a6 : IPv6Addr := ula 1
def b6 : IPv6Addr := ula 2

/-- Two stacks on an in-memory pair, each with an address of each family. -/
def withDual (f : Stack → Stack → TestM Unit) (aToB bToA : Link.Impairment := {}) : TestM Unit := do
  let (pa, pb) ← Link.pair 1500 aToB bToA
  let a ← Stack.onPort pa { addresses := [cidr a4, { address := .v6 a6, prefixLen := 64 }] }
  let b ← Stack.onPort pb { addresses := [cidr b4, { address := .v6 b6, prefixLen := 64 }] }
  f a b
  a.stop
  b.stop
  pa.shutdown

/-- A server on `st`, bound to `bindTo` unless it is `none`, listening. -/
def serverOn (st : Stack) (bindTo : Option SocketAddress) : IO Server := do
  let srv ← Server.mk st
  if let some b := bindTo then srv.bind b
  srv.listen 4
  return srv

/-- What the two ends of a connection report: the client's own name and its
peer's, then the accepted socket's, each as its address alone. -/
structure Names where
  client : String × String
  server : String × String
  deriving BEq, Repr

/-- Connect a client on `st`, bound first to `bindTo` if given, to `target`,
and accept it on `srv`: the names both ends report, or the connect's
error. Closes both ends. -/
def namesVia (st : Stack) (srv : Server) (target : SocketAddress)
    (bindTo : Option SocketAddress := none) : IO (Except IO.Error Names) := do
  let c ← Client.mk st
  try
    if let some b := bindTo then c.bind b
    match ← await (c.connect target) with
    | .error e => return .error e
    | .ok () =>
      let s ← IO.ofExcept (← await srv.accept)
      let n : Names := { client := (hostOf (← c.getSockName), hostOf (← c.getPeerName)),
                         server := (hostOf (← s.getSockName), hostOf (← s.getPeerName)) }
      s.close
      return .ok n
  catch e => return .error e
  finally c.close

def expectNames (name : String) (r : Except IO.Error Names) (expected : Names) : TestM Unit :=
  match r with
  | .ok n => checkEq name n expected
  | .error e => check name false (toString e)

def v4Names : Names := { client := ("10.0.0.1", "10.0.0.2"), server := ("10.0.0.2", "10.0.0.1") }
def v6Names : Names := { client := ("[fd00::1]", "[fd00::2]"), server := ("[fd00::2]", "[fd00::1]") }
def mappedClient : Names :=
  { client := ("[::ffff:10.0.0.1]", "[::ffff:10.0.0.2]"), server := ("10.0.0.2", "10.0.0.1") }
def mappedServer : Names :=
  { client := ("10.0.0.1", "10.0.0.2"), server := ("[::ffff:10.0.0.2]", "[::ffff:10.0.0.1]") }
def mappedBoth : Names :=
  { client := ("[::ffff:10.0.0.1]", "[::ffff:10.0.0.2]"),
    server := ("[::ffff:10.0.0.2]", "[::ffff:10.0.0.1]") }

/-- The table's rows on which clients connect. -/
def servers : TestM Unit := withDual fun a b => do
  -- A server on `[::]` takes IPv4 clients, and its accepted socket's names
  -- are IPv4-mapped. IPv6 clients and IPv4-mapped ones it takes too.
  let srv ← serverOn b (some (any6 80))
  checkEq "[::]: sock name" (showSA (← srv.getSockName)) "[::]:80"
  expectNames "[::]: IPv4 client" (← namesVia a srv (sa b4 80)) mappedServer
  expectNames "[::]: IPv6 client" (← namesVia a srv (sa6 b6 80)) v6Names
  expectNames "[::]: IPv4-mapped client" (← namesVia a srv (mapped b4 80)) mappedBoth
  srv.close
  -- A server on `0.0.0.0` refuses IPv6 clients.
  let srv ← serverOn b (some (any4 81))
  expectErr "0.0.0.0: IPv6 client" (← namesVia a srv (sa6 b6 81)) "noSuchThing" econnrefused
  expectNames "0.0.0.0: IPv4 client" (← namesVia a srv (sa b4 81)) v4Names
  srv.close
  -- A server on an IPv6 address refuses clients of its stack's IPv4 one.
  let srv ← serverOn b (some (sa6 b6 82))
  expectErr "[fd00::2]: client to 10.0.0.2" (← namesVia a srv (sa b4 82)) "noSuchThing" econnrefused
  expectErr "[fd00::2]: client to [::ffff:10.0.0.2]" (← namesVia a srv (mapped b4 82))
    "noSuchThing" econnrefused
  expectNames "[fd00::2]: IPv6 client" (← namesVia a srv (sa6 b6 82)) v6Names
  srv.close
  -- A server listening unbound is bound to `0.0.0.0`, IPv4 alone.
  let srv ← serverOn b none
  let name ← srv.getSockName
  checkEq "unbound listen: 0.0.0.0" (hostOf name) "0.0.0.0"
  check "unbound listen: an ephemeral port" (port name ≥ 49152)
  expectErr "unbound listen: IPv6 client" (← namesVia a srv (sa6 b6 (port name)))
    "noSuchThing" econnrefused
  expectNames "unbound listen: IPv4 client" (← namesVia a srv (sa b4 (port name))) v4Names
  srv.close
  -- A client to `[::ffff:a.b.c.d]` connects over IPv4: its names are
  -- IPv4-mapped, the server's are not.
  let srv ← serverOn b (some (sa b4 83))
  expectNames "client to [::ffff:10.0.0.2]" (← namesVia a srv (mapped b4 83)) mappedClient
  srv.close

/-- A client bound in one family connecting to the other raises
`EAFNOSUPPORT`, in both directions, as on macOS. -/
def crossFamily : TestM Unit := withDual fun a b => do
  let srv ← serverOn b (some (any6 80))
  let cases : List (String × SocketAddress × SocketAddress) := [
    ("bound to 10.0.0.1, to [fd00::2]", sa a4 0, sa6 b6 80),
    ("bound to 0.0.0.0, to [::ffff:10.0.0.2]", any4 0, mapped b4 80),
    ("bound to 10.0.0.1, to [::ffff:10.0.0.2]", sa a4 0, mapped b4 80),
    ("bound to [fd00::1], to 10.0.0.2", sa6 a6 0, sa b4 80),
    ("bound to [::], to 10.0.0.2", any6 0, sa b4 80),
    -- Bound to an address of the other family than the destination's.
    ("bound to [fd00::1], to [::ffff:10.0.0.2]", sa6 a6 0, mapped b4 80),
    ("bound to [::ffff:10.0.0.1], to [fd00::2]", mapped a4 0, sa6 b6 80),
    ("bound to [::ffff:10.0.0.1], to 10.0.0.2", mapped a4 0, sa b4 80),
    ("bound to [::ffff:0.0.0.0], to [fd00::2]", mapped (addr 0 0 0 0) 0, sa6 b6 80)]
  for (name, bindTo, target) in cases do
    expectErr name (← namesVia a srv target bindTo) "unsupportedOperation" eafnosupport
  srv.close

/-- Two servers on one port: the second to listen fails with `EADDRINUSE`
when the addresses they take overlap, as on Linux, whichever is first. -/
def portConflicts : TestM Unit := withDual fun _ b => do
  let m4 := mapped b4 0
  let mAny := mapped (addr 0 0 0 0) 0
  let cases : List (SocketAddress × SocketAddress × Bool) := [
    (any4 0, any6 0, true), (sa b4 0, any6 0, true), (sa b4 0, sa6 b6 0, false),
    (any4 0, sa6 b6 0, false), (any6 0, sa6 b6 0, true), (any6 0, any6 0, true),
    (any4 0, any4 0, true), (sa6 b6 0, sa6 b6 0, true),
    -- IPv4-mapped addresses are their IPv4 address.
    (m4, sa b4 0, true), (m4, any6 0, true), (m4, sa6 b6 0, false), (m4, any4 0, true),
    (m4, m4, true), (mAny, any4 0, true), (mAny, any6 0, true), (mAny, sa6 b6 0, false),
    (mAny, sa b4 0, true)]
  let withPort (p : UInt16) : SocketAddress → SocketAddress
    | .v4 x => .v4 { x with port := p }
    | .v6 x => .v6 { x with port := p }
  let mut p : UInt16 := 2000
  for (x, y, clash) in cases do
    for (first, second) in [(x, y), (y, x)] do
      let s1 ← serverOn b (some (withPort p first))
      let s2 ← Server.mk b
      s2.bind (withPort p second)
      let name := s!"{hostOf first} then {hostOf second}"
      let r ← (s2.listen 4).toBaseIO
      if clash then expectErr name r "resourceBusy" eaddrinuse
      else check name r.toBool (match r with | .error e => toString e | .ok _ => "")
      s1.close
      s2.close
      p := p + 1

/-- A simultaneous open shut down in SYN-RECEIVED (#35), with the peer
played by hand on the far end of the link. Sending fails at once, and our
FIN follows our SYN once the peer acknowledges it. smoltcp would take that
ACK for the ACK of a FIN never sent, and never send one. -/
def shutdownMidHandshake : TestM Unit := do
  let (pa, pb) ← Link.pair
  let a ← Stack.onPort pa { addresses := [cidr (addr 10 0 0 1)] }
  let me := addr 10 0 0 1
  let peer := addr 10 0 0 2
  let seen ← IO.mkRef (#[] : Array Wire.TcpRepr)
  pb.attach fun bytes => do
    if let .ok (h, payload) := Wire.Ipv4Repr.parse bytes then
      if let .ok r := Wire.TcpRepr.parse (.v4 h.src) (.v4 h.dst) payload then
        seen.modify (·.push r)
  let inject (control : Wire.Control) (seq : UInt32) (ack : Option UInt32) : IO Unit := do
    let segment : Wire.TcpRepr :=
      { srcPort := 80, dstPort := 40000, control, seqNumber := ⟨seq⟩, ackNumber := ack.map (⟨·⟩),
        windowLen := 1024, windowScale := none, maxSegSize := none, sackPermitted := false,
        sackRanges := [], timestamp := none, payload := .empty }
    if let some p := IpPacket.ofTcp { src := .v4 peer, dst := .v4 me, hopLimit := 64, segment } then
      pb.link.send p.emit
  let c ← Client.mk a
  c.bind (sa me 40000)
  let connecting ← IO.asTask (await (c.connect (sa peer 80)))
  IO.sleep 50
  -- The peer's SYN crosses ours: SYN-RECEIVED, and our SYN|ACK.
  inject .syn 5000 none
  IO.sleep 50
  let sent ← seen.get
  match sent.find? (·.control == .syn) with
  | none => check "shutdown mid-handshake: our SYN" false
  | some syn =>
    checkEq "shutdown mid-handshake: our SYN|ACK"
      ((sent.filter (·.control == .syn)).map (·.ackNumber.map (·.val)))
      #[none, some 5001]
    let some () ← expectOk "shutdown mid-handshake: shutdown" (← await c.shutdown) | pure ()
    expectErr "shutdown mid-handshake: send" (← await (c.send (pattern 1)) 1_000)
      "resourceVanished" epipe
    checkEq "shutdown mid-handshake: no FIN before our SYN is acknowledged"
      ((← seen.get).any (·.control == .fin)) false
    -- The peer acknowledges our SYN: the FIN goes, after it.
    inject .none 5001 (some (syn.seqNumber.val + 1))
    let some () ← expectOk "shutdown mid-handshake: connect" (← IO.ofExcept connecting.get)
      | pure ()
    IO.sleep 50
    checkEq "shutdown mid-handshake: our FIN follows our SYN"
      (((← seen.get).filter (·.control == .fin)).map fun r =>
        (r.seqNumber.val, r.ackNumber.map (·.val)))
      #[(syn.seqNumber.val + 1, some 5001)]
  c.close
  a.stop
  pa.shutdown

/-- Cases ADR 0012's table leaves out, settled by what Lean's own sockets
did on macOS and Linux, or by ADR 0012 where they differ. -/
def settled : TestM Unit := withDual fun a b => do
  -- Before a socket is bound: `0.0.0.0:0` (ADR 0009).
  let c ← Client.mk a
  checkEq "client before bind" (showSA (← c.getSockName)) "0.0.0.0:0"
  c.close
  let srv ← Server.mk b
  checkEq "server before bind" (showSA (← srv.getSockName)) "0.0.0.0:0"
  srv.close
  -- A server on an IPv4-mapped address takes IPv4 clients of that address,
  -- with IPv4-mapped names, and refuses IPv6 clients.
  let srv ← serverOn b (some (mapped b4 80))
  checkEq "[::ffff:10.0.0.2]: sock name" (showSA (← srv.getSockName)) "[::ffff:10.0.0.2]:80"
  expectNames "[::ffff:10.0.0.2]: IPv4 client" (← namesVia a srv (sa b4 80)) mappedServer
  expectNames "[::ffff:10.0.0.2]: IPv4-mapped client" (← namesVia a srv (mapped b4 80)) mappedBoth
  expectErr "[::ffff:10.0.0.2]: IPv6 client" (← namesVia a srv (sa6 b6 80)) "noSuchThing" econnrefused
  srv.close
  -- `[::ffff:0.0.0.0]` takes IPv4 alone, and is named as bound, as on Linux.
  let srv ← serverOn b (some (mapped (addr 0 0 0 0) 81))
  checkEq "[::ffff:0.0.0.0]: sock name" (showSA (← srv.getSockName)) "[::ffff:0.0.0.0]:81"
  expectNames "[::ffff:0.0.0.0]: IPv4 client" (← namesVia a srv (sa b4 81)) mappedServer
  expectErr "[::ffff:0.0.0.0]: IPv6 client" (← namesVia a srv (sa6 b6 81)) "noSuchThing" econnrefused
  srv.close
  -- Port 0 on `[::]`: an ephemeral port.
  let srv ← serverOn b (some (any6 0))
  let name ← srv.getSockName
  checkEq "[::]:0: any address" (hostOf name) "[::]"
  check "[::]:0: an ephemeral port" (port name ≥ 49152)
  srv.close
  -- Clients bound in IPv6, before connecting and once connected.
  let srv ← serverOn b (some (any6 82))
  for (bindTo, before) in [(any6 0, "[::]:0"), (mapped a4 0, "[::ffff:10.0.0.1]:0"),
      (mapped (addr 0 0 0 0) 0, "[::ffff:0.0.0.0]:0")] do
    let c ← Client.mk a
    c.bind bindTo
    checkEq s!"bound to {before}: sock name" (showSA (← c.getSockName)) before
    c.close
    expectNames s!"bound to {before}: to [::ffff:10.0.0.2]"
      (← namesVia a srv (mapped b4 82) (some bindTo)) mappedBoth
  expectNames "bound to [::]: to [fd00::2]" (← namesVia a srv (sa6 b6 82) (some (any6 0))) v6Names
  srv.close
  -- An IPv4-mapped address the stack lacks.
  let c ← Client.mk a
  expectErr "bind [::ffff:10.9.9.9]" (← (c.bind (mapped (addr 10 9 9 9) 0)).toBaseIO)
    "unsupportedOperation" eaddrnotavail
  let s ← Server.mk b
  expectErr "server bind [::ffff:10.9.9.9]" (← (s.bind (mapped (addr 10 9 9 9) 0)).toBaseIO)
    "unsupportedOperation" eaddrnotavail
  s.close
  -- Unspecified destinations reach nobody, as 0.0.0.0 does.
  for target in [any4 80, any6 80, mapped (addr 0 0 0 0) 80] do
    expectErr s!"connect to {showSA target}" (← await (c.connect target)) "noSuchThing" enetunreach
  c.close
  -- A socket keeps the family of its first connection: refused over IPv6,
  -- it may connect again over IPv6, but not over IPv4.
  let srv ← serverOn b (some (any6 83))
  let c ← Client.mk a
  expectErr "refused over IPv6" (← await (c.connect (sa6 b6 84))) "noSuchThing" econnrefused
  expectErr "then over IPv4" (← await (c.connect (sa b4 83))) "unsupportedOperation" eafnosupport
  let some () ← expectOk "then over IPv6" (← await (c.connect (sa6 b6 83))) | return
  c.close
  let c ← Client.mk a
  expectErr "refused over IPv4" (← await (c.connect (sa b4 84))) "noSuchThing" econnrefused
  expectErr "then over IPv6" (← await (c.connect (sa6 b6 83))) "unsupportedOperation" eafnosupport
  c.close
  srv.close

/-- `echo` between two stacks with both families, over IPv6. -/
def echo6 (name : String) (aToB bToA : Link.Impairment) (n : Nat) (ms : UInt32) : TestM Unit :=
  withDual (aToB := aToB) (bToA := bToA) fun a b => do
    let srv ← Server.mk b
    srv.bind (any6 80)
    srv.listen 4
    let c ← Client.mk a
    let accepted ← IO.asTask (await srv.accept)
    let some () ← expectOk s!"{name}: connect" (← await (c.connect (sa6 b6 80))) | return
    let some s ← expectOk s!"{name}: accept" (← IO.ofExcept accepted.get) | return
    let data := pattern n
    let received ← IO.asTask (await (recvAll s) ms)
    let some () ← expectOk s!"{name}: send" (← await (c.send data) ms) | return
    c.close
    let some got ← expectOk s!"{name}: receive" (← IO.ofExcept received.get) | return
    checkEq s!"{name}: bytes received" got.size data.size
    check s!"{name}: bytes intact" (got.data == data.data)
    s.close
    srv.close

def suite : TestM Unit := do
  codes
  loopback
  echo "echo" {} {} 200_000 10_000
  echo "lossy echo" { loss := 20_000, duplicate := 10_000, reorder := 20_000, seed := 3 }
    { loss := 20_000, duplicate := 10_000, reorder := 20_000, seed := 4 } 200_000 60_000
  echo6 "echo over ipv6" {} {} 200_000 10_000
  echo6 "lossy echo over ipv6" { loss := 20_000, duplicate := 10_000, reorder := 20_000, seed := 7 }
    { loss := 20_000, duplicate := 10_000, reorder := 20_000, seed := 8 } 200_000 60_000
  failures
  reset
  unaccepted
  timeout
  unreachable
  boundLoopback
  selectors
  servers
  crossFamily
  portConflicts
  settled
  shutdownMidHandshake

end Smollet.Tests.Socket
