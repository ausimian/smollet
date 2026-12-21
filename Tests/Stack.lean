import Smollet
import Tests.Harness

/-!
# The stack and its links

The shell around the interface, driven through `Stack.step` and
`Stack.waitUntil` with the interface's own calls, ahead of the socket API:
a stack talking to itself over loopback, two stacks over a lossy pair, over
IPv4 and over IPv6, a lost SYN that only the timer task can recover, and
stopping. Every wait is
bounded, so a missed wake-up fails the test instead of hanging it.
-/

namespace Smollet.Tests.Stack

open Smollet Smollet.TCP
open Std.Async (Async)
open Std.Net (IPAddr IPv4Addr IPv6Addr)

def addr (a b c d : UInt8) : IPv4Addr := ⟨#v[a, b, c, d]⟩

/-- `fd00::n`, a unique local address. -/
def ula (n : UInt16) : IPv6Addr := IPv6Addr.ofParts 0xfd00 0 0 0 0 0 0 n

/-- Run `x`, giving up after `ms` milliseconds. -/
def within {α : Type} (ms : UInt32) (x : Async α) : IO (Except String α) := do
  let t ← x.toIO
  let done : Task (Except String α) := Task.map (sync := true) (fun
    | .ok a => .ok a
    | .error e => .error (toString e)) t
  -- A libuv timer, stopped afterwards: a sleeping thread would hold up the
  -- process's exit.
  let sleep ← (Std.Async.Sleep.mk (.ofNat ms.toNat)).block
  let timeout ← sleep.wait.toIO
  let timedOut : Task (Except String α) :=
    Task.map (sync := true) (fun _ => .error s!"timed out after {ms} ms") timeout
  let r ← IO.waitAny [done, timedOut]
  sleep.stop
  return r

/-- A socket listening on `port`, accepting up to `backlog` connections. -/
def listen (s : Stack) (port : UInt16) (backlog : Nat := 4) (buf : Nat := 65536) :
    IO (Except Smollet.Error ListenerHandle) :=
  s.step fun _ i =>
    match (Socket.new buf buf).listen { port } with
    | .error _ => (i, .error .invalidState)
    | .ok t => match i.listen t backlog with
      | .ok (i, h) => (i, .ok h)
      | .error e => (i, .error e)

/-- Open a connection to `remote`. -/
def connect (s : Stack) (remote : Endpoint) (buf : Nat := 65536) :
    IO (Except Smollet.Error SocketHandle) :=
  s.step fun now i =>
    match i.connect now (Socket.new buf buf) remote with
    | .ok (i, h) => (i, .ok h)
    | .error e => (i, .error e)

/-- Wait for a connection on a listener. -/
def accept (s : Stack) (l : ListenerHandle) : Async SocketHandle :=
  s.waitUntil (.listener l) fun _ i => i.accept l

/-- Wait until a connection leaves SYN-SENT, giving its state. -/
def established (s : Stack) (h : SocketHandle) : Async (Option State) :=
  s.waitUntil (.socket h) fun _ i =>
    match i.socket? h with
    | some sock => (i, if sock.state == .synSent then none else some (some sock.state))
    | none => (i, some none)

/-- Queue as much of `data` from `off` as fits, waiting for room, and give
how much was queued: 0 when the connection cannot send. -/
def sendSome (s : Stack) (h : SocketHandle) (data : ByteArray) (off : Nat) : Async Nat :=
  s.waitUntil (.socket h) fun _ i =>
    let (i, r) := i.withSlot h.idx (some 0) fun slot =>
      let sock := slot.socket
      if !sock.maySend then (some slot, some 0)
      else if sock.txBuffer.isFull then (some slot, none)
      else match sock.sendSlice (data.extract off data.size) with
        | .ok (sock, n) => (some { slot with socket := sock }, some n)
        | .error _ => (some { slot with socket := sock }, some 0)
    (if r == some 0 || r.isNone then i else i.markSocket h.idx, r)

/-- Queue all of `data`, waiting for room. -/
partial def sendAll (s : Stack) (h : SocketHandle) (data : ByteArray) (off : Nat := 0) : Async Bool := do
  if off ≥ data.size then return true
  let n ← sendSome s h data off
  if n == 0 then return false
  sendAll s h data (off + n)

/-- Wait for data, giving at most `n` bytes, or none at the end of the
stream. -/
def recvSome (s : Stack) (h : SocketHandle) (n : Nat) : Async (Option ByteArray) :=
  s.waitUntil (.socket h) fun _ i =>
    let (i, r) := i.withSlot h.idx (some none) fun slot =>
      let sock := slot.socket
      if !sock.canRecv then
        (some slot, if sock.mayRecv then none else some none)
      else match sock.recvSlice n with
        | .ok (sock, b) => (some { slot with socket := sock }, some (some b))
        | .error _ => (some slot, some none)
    (match r with
      | some (some _) => i.markSocket h.idx
      | _ => i, r)

/-- Read until the end of the stream. -/
partial def recvAll (s : Stack) (h : SocketHandle) (acc : ByteArray := .empty) : Async ByteArray := do
  match ← recvSome s h 65536 with
  | some b => recvAll s h (acc ++ b)
  | none => return acc

/-- Close a connection's sending half. -/
def close (s : Stack) (h : SocketHandle) : IO Unit :=
  s.step fun _ i => (i.modifySocket h Socket.close, ())

/-- `n` bytes of a pattern that does not repeat every 256. -/
def pattern (n : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity n
  for k in [0:n] do b := b.push (k * 7 + k / 251).toUInt8
  return b

def expectOk {α : Type} (name : String) (r : Except String α) : TestM (Option α) :=
  match r with
  | .ok a => return some a
  | .error e => do check name false e; return none

/-- Connect `client` to `server`'s port 80 and send `data` across, closing
afterwards: what arrives must be `data`, intact. -/
def transfer (name : String) (client server : Stack) (serverAddr : IPAddr) (data : ByteArray)
    (ms : UInt32) : TestM Unit := do
  let .ok l ← listen server 80 | check s!"{name}: listen" false
  let .ok c ← connect client { addr := serverAddr, port := 80 } | check s!"{name}: connect" false
  let some st ← expectOk s!"{name}: established" (← within ms (established client c)) | return
  checkEq s!"{name}: established" (st.map reprStr) (some (reprStr State.established))
  let some a ← expectOk s!"{name}: accept" (← within ms (accept server l)) | return
  let received ← IO.asTask (within ms (recvAll server a))
  let some ok ← expectOk s!"{name}: send" (← within ms (sendAll client c data)) | return
  check s!"{name}: send all" ok
  close client c
  let some got ← expectOk s!"{name}: receive" (← IO.ofExcept received.get) | return
  checkEq s!"{name}: bytes received" got.size data.size
  check s!"{name}: bytes intact" (got.data == data.data)

/-- A stack talking to itself over 127.0.0.1 on a loopback link. On any
other link `Stack.new` refuses an address in 127/8, which RFC 1122
§3.2.1.3 (g) has "NOT appear outside a host" (#78). -/
def loopback : TestM Unit := do
  let port ← Link.loopback
  let s ← Stack.onPort port { addresses := [{ address := addr 127 0 0 1, prefixLen := 8 }] }
  transfer "loopback" s s (addr 127 0 0 1) (pattern 100_000) 5_000
  s.stop
  port.shutdown
  let (pa, _) ← Link.pair
  for (name, link) in [("a pair", pa.link), ("the discard link", Link.discard)] do
    for addresses in [[{ address := addr 127 0 0 1, prefixLen := 8 }],
        [{ address := addr 127 1 2 3, prefixLen := 32 }],
        [{ address := addr 10 0 0 1, prefixLen := 24 }, { address := addr 127 0 0 1, prefixLen := 8 }]] do
      let refused ← try
          let s ← Stack.new link { addresses }
          s.stop
          pure false
        catch _ => pure true
      check s!"127/8 on {name}, {addresses.map (·.address)}: refused" refused
  -- An address beside 127/8 is still taken.
  let s ← Stack.new Link.discard { addresses := [{ address := addr 10 0 0 1, prefixLen := 24 }] }
  check "10.0.0.1 on the discard link: taken" true
  s.stop
  pa.shutdown

/-- A stack talking to itself over `::1`, which it holds, on a loopback
link: the interface takes a packet to `::1` only then, and only from its
own addresses (#59, ADR 0015). On any other link, `Stack.new` refuses
`::1`. -/
def loopbackIpv6 : TestM Unit := do
  let port ← Link.loopback
  let s ← Stack.onPort port { addresses := [{ address := .v6 ipv6Loopback, prefixLen := 128 }] }
  transfer "loopback over ::1" s s (.v6 ipv6Loopback) (pattern 100_000) 5_000
  s.stop
  port.shutdown
  let lo : Cidr := { address := .v6 ipv6Loopback, prefixLen := 128 }
  let own : Cidr := { address := .v6 (ula 1), prefixLen := 64 }
  let (pa, pb) ← Link.pair
  for (name, link) in [("a pair", pa.link), ("the discard link", Link.discard)] do
    for addresses in [[lo], [own, lo]] do
      let refused ← try
          let s ← Stack.new link { addresses }
          s.stop
          pure false
        catch _ => pure true
      check s!"::1 on {name}, {addresses.length} address(es): refused" refused
  pa.shutdown

/-- Two stacks over a pair, with addresses `a` and `b` of one family. -/
def pairOf (name : String) (a b : Cidr) (aToB bToA : Link.Impairment) (n : Nat) (ms : UInt32) :
    TestM Unit := do
  let (pa, pb) ← Link.pair 1500 aToB bToA
  let sa ← Stack.onPort pa { addresses := [a] }
  let sb ← Stack.onPort pb { addresses := [b] }
  transfer name sa sb b.address (pattern n) ms
  sa.stop
  sb.stop
  pa.shutdown

def pair (name : String) (aToB bToA : Link.Impairment) (n : Nat) (ms : UInt32) : TestM Unit :=
  pairOf name { address := addr 10 0 0 1, prefixLen := 24 } { address := addr 10 0 0 2, prefixLen := 24 }
    aToB bToA n ms

def pairIpv6 (name : String) (aToB bToA : Link.Impairment) (n : Nat) (ms : UInt32) : TestM Unit :=
  pairOf name { address := .v6 (ula 1), prefixLen := 64 } { address := .v6 (ula 2), prefixLen := 64 }
    aToB bToA n ms

/-- The first SYN is lost, so the connection needs the timer task to
retransmit it. -/
def lostSyn : TestM Unit := do
  let (pa, pb) ← Link.pair
  let first ← IO.mkRef true
  let link : Link := { pa.link with send := fun p => do
    if ← first.modifyGet (fun f => (f, false)) then pure () else pa.link.send p }
  let a ← Stack.new link { addresses := [{ address := addr 10 0 0 1, prefixLen := 24 }] }
  pa.attach fun f => a.ingress f
  let b ← Stack.onPort pb { addresses := [{ address := addr 10 0 0 2, prefixLen := 24 }] }
  let .ok _ ← listen b 80 | check "lost syn: listen" false
  let .ok c ← connect a { addr := addr 10 0 0 2, port := 80 } | check "lost syn: connect" false
  let some st ← expectOk "lost syn: established" (← within 10_000 (established a c)) | return
  checkEq "lost syn: established" (st.map reprStr) (some (reprStr State.established))
  a.stop
  b.stop
  pa.shutdown

/-- Calls posted before the peer acts wait in the owner and finish when it
does: an accept before the SYN, a receive before the data. -/
def waiting : TestM Unit := do
  let (pa, pb) ← Link.pair
  let a ← Stack.onPort pa { addresses := [{ address := addr 10 0 0 1, prefixLen := 24 }] }
  let b ← Stack.onPort pb { addresses := [{ address := addr 10 0 0 2, prefixLen := 24 }] }
  let .ok l ← listen b 80 | check "waiting: listen" false
  let accepted ← IO.asTask (within 5_000 (accept b l))
  IO.sleep 50
  check "waiting: accept waits" !(← IO.hasFinished accepted)
  let .ok c ← connect a { addr := addr 10 0 0 2, port := 80 } | check "waiting: connect" false
  let some srv ← expectOk "waiting: accept" (← IO.ofExcept accepted.get) | return
  let received ← IO.asTask (within 5_000 (recvSome b srv 100))
  IO.sleep 50
  check "waiting: receive waits" !(← IO.hasFinished received)
  let some _ ← expectOk "waiting: send" (← within 5_000 (sendAll a c (pattern 10))) | return
  let some got ← expectOk "waiting: receive" (← IO.ofExcept received.get) | return
  checkEq "waiting: received" (got.map (·.data)) (some (pattern 10).data)
  a.stop
  b.stop
  pa.shutdown

/-- Stopping fails waiting calls and later ones. -/
def stopping : TestM Unit := do
  let s ← Stack.new (Link.discard) { addresses := [{ address := addr 10 0 0 1, prefixLen := 24 }] }
  let .ok l ← listen s 80 | check "stop: listen" false
  let waiting ← IO.asTask (within 5_000 (accept s l))
  s.stop
  match waiting.get with
  | .ok (.error e) => check "stop: waiting call fails" (!(e.startsWith "timed out")) e
  | _ => check "stop: waiting call fails" false
  match ← (listen s 81).toBaseIO with
  | .error _ => check "stop: later call fails" true
  | .ok _ => check "stop: later call fails" false

/-- Buffers are limited to 1 GiB, checked before anything is allocated. -/
def capacityLimits : TestM Unit := do
  let addresses := [{ address := addr 10 0 0 1, prefixLen := 24 }]
  for (name, cfg) in [("receive", { addresses, rxCapacity := (1 <<< 30) + 1 : Stack.Config }),
      ("send", { addresses, txCapacity := (1 <<< 30) + 1 })] do
    match ← (Stack.new Link.discard cfg).toBaseIO with
    | .error _ => check s!"limits: a {name} buffer over 1 GiB is refused" true
    | .ok s =>
      s.stop
      check s!"limits: a {name} buffer over 1 GiB is refused" false

/-- A stack takes addresses of both families (ADR 0012). -/
def ipv6Accepted : TestM Unit := do
  let cfg : Stack.Config :=
    { addresses := [{ address := addr 10 0 0 1, prefixLen := 24 },
                    { address := .v6 (IPv6Addr.ofParts 0xfe80 0 0 0 0 0 0 1), prefixLen := 64 }] }
  match ← (Stack.new Link.discard cfg).toBaseIO with
  | .error e => check "an IPv6 address is accepted" false (toString e)
  | .ok s =>
    s.stop
    check "an IPv6 address is accepted" true

def suite : TestM Unit := do
  loopback
  loopbackIpv6
  pair "pair" {} {} 200_000 5_000
  pair "lossy pair" { loss := 20_000, duplicate := 10_000, reorder := 20_000, seed := 1 }
    { loss := 20_000, duplicate := 10_000, reorder := 20_000, seed := 2 } 200_000 60_000
  pairIpv6 "pair over ipv6" {} {} 200_000 5_000
  pairIpv6 "lossy pair over ipv6" { loss := 20_000, duplicate := 10_000, reorder := 20_000, seed := 5 }
    { loss := 20_000, duplicate := 10_000, reorder := 20_000, seed := 6 } 200_000 60_000
  lostSyn
  waiting
  stopping
  capacityLimits
  ipv6Accepted

end Smollet.Tests.Stack
