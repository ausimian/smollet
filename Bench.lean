import Smollet

/-!
# The throughput benchmark

ADR 0005 has a throughput benchmark over the in-memory link pair run in
CI from M2 onwards, reporting without failing the build. This is it: two
stacks on `Link.pair` at an MTU of 1500, one connection made with the
socket API, and a client sending a fixed number of bytes to a server. It
runs over IPv4, then over IPv6 (ADR 0012), each with its own table: the
IPv6 header is 20 bytes longer, so each segment carries 1440 bytes
rather than 1460.

It sweeps the connections' buffer capacity. The stack updates its buffers
in place (ADR 0008), so throughput should not depend on their size: a
copy of the interface's buffers shows only as throughput falling as they
grow. ADR 0008 measured a stack that copied them at 348 Mb/s with 64 KiB
buffers and 148 Mb/s with 4 MiB.

Each transfer is timed from the end of the handshake until the receiver
has counted every byte: `send` finishes once its bytes are in the send
buffer, so timing the sender would flatter large buffers. The client
sends in blocks of 64 KiB whatever the capacity, so the cost of each call
is the same across the sweep, and the receiver asks for up to a buffer's
worth at a time and only counts what arrives.

Run it with `lake exe bench [--bytes N] [--runs N]`. It prints a Markdown
table per family, the median and best of `--runs` transfers per capacity
after one warm-up transfer, and exits with 1 if a transfer fails or takes
longer than `timeoutMs`.
-/

namespace Smollet.Bench

open Smollet Smollet.TCP
open Smollet.TCP.Socket (Server Client)
open Std.Async (Async)
open Std.Net (IPv4Addr IPv6Addr SocketAddress)

/-- The capacities swept, in bytes. -/
def capacities : List Nat := [64 <<< 10, 256 <<< 10, 1 <<< 20, 4 <<< 20]

/-- The size of each `send`. -/
def blockSize : Nat := 64 <<< 10

/-- The longest any one wait may take, in milliseconds. -/
def timeoutMs : Nat := 120_000

def addr (a b c d : UInt8) : IPv4Addr := ⟨#v[a, b, c, d]⟩

def cidr (a : IPv4Addr) : Cidr := { address := a, prefixLen := 24 }

/-- `fd00::n`, a unique local address. -/
def ula (n : UInt16) : Cidr := { address := .v6 (IPv6Addr.ofParts 0xfd00 0 0 0 0 0 0 n), prefixLen := 64 }

/-- A family to measure: the client's and the server's stack addresses,
where the server binds, and where the client connects. -/
structure Family where
  name : String
  client : Cidr
  server : Cidr
  bindTo : SocketAddress
  target : SocketAddress

def ipv4 : Family :=
  { name := "IPv4", client := cidr (addr 10 0 0 1), server := cidr (addr 10 0 0 2),
    bindTo := .v4 { addr := addr 0 0 0 0, port := 80 }, target := .v4 { addr := addr 10 0 0 2, port := 80 } }

def ipv6 : Family :=
  { name := "IPv6", client := ula 1, server := ula 2,
    bindTo := .v6 { addr := IPv6Addr.ofParts 0 0 0 0 0 0 0 0, port := 80 },
    target := .v6 { addr := IPv6Addr.ofParts 0xfd00 0 0 0 0 0 0 2, port := 80 } }

/-- Run `x`, failing if it takes longer than `timeoutMs`. -/
def await {α : Type} (what : String) (x : Async α) : IO α := do
  let t ← x.toIO
  -- A libuv timer, stopped afterwards: a sleeping thread would hold up the
  -- process's exit.
  let sleep ← (Std.Async.Sleep.mk (.ofNat timeoutMs)).block
  let timeout ← sleep.wait.toIO
  let timedOut : Task (Except IO.Error α) :=
    Task.map (sync := true) (fun _ => .error (.userError s!"{what} timed out after {timeoutMs} ms"))
      timeout
  let r ← IO.waitAny [t, timedOut]
  sleep.stop
  IO.ofExcept r

/-- Send `block` until `total` bytes have gone. -/
partial def sendAll (c : Client) (block : ByteArray) (total : Nat) : Async Unit := do
  if total == 0 then return
  if total < block.size then c.send (block.extract 0 total)
  else
    c.send block
    sendAll c block (total - block.size)

/-- Receive until `total` bytes have arrived, counting them. -/
partial def recvCount (s : Client) (size : UInt64) (total : Nat) (got : Nat := 0) : Async Nat := do
  if got ≥ total then return got
  match ← s.recv? size with
  | some b => recvCount s size total (got + b.size)
  | none => return got

/-- Move `total` bytes over `f` on a fresh pair of stacks whose
connections have buffers of `cap` bytes, giving the time taken in
nanoseconds. -/
def transfer (f : Family) (cap total : Nat) (block : ByteArray) : IO Nat := do
  let (pa, pb) ← Link.pair 1500
  let cfg : Stack.Config := { addresses := [], rxCapacity := cap, txCapacity := cap }
  let a ← Stack.onPort pa { cfg with addresses := [f.client] }
  let b ← Stack.onPort pb { cfg with addresses := [f.server] }
  try
    let srv ← Server.mk b
    srv.bind f.bindTo
    srv.listen 1
    let c ← Client.mk a
    let accepted ← IO.asTask (await "accept" srv.accept)
    await "connect" (c.connect f.target)
    let s ← IO.ofExcept accepted.get
    let start ← IO.monoNanosNow
    let received ← IO.asTask (await "receive" (recvCount s cap.toUInt64 total))
    await "send" (sendAll c block total)
    let got ← IO.ofExcept received.get
    let stop ← IO.monoNanosNow
    if got != total then throw (.userError s!"received {got} bytes of {total}")
    c.close
    s.close
    srv.close
    return stop - start
  finally
    a.stop
    b.stop
    pa.shutdown

/-- Megabits per second. -/
def mbps (bytes ns : Nat) : Nat := bytes * 8000 / max ns 1

def median (xs : Array Nat) : Nat :=
  let s := xs.qsort (· < ·)
  s[s.size / 2]!

def showCapacity (cap : Nat) : String :=
  if cap ≥ 1 <<< 20 then s!"{cap >>> 20} MiB" else s!"{cap >>> 10} KiB"

structure Options where
  bytes : Nat := 16_000_000
  runs : Nat := 3

def parseArgs : List String → Options → Except String Options
  | [], o => .ok o
  | "--bytes" :: n :: rest, o => match n.toNat? with
    | some n => if n > 0 then parseArgs rest { o with bytes := n } else .error "--bytes must be positive"
    | none => .error s!"--bytes: not a number: {n}"
  | "--runs" :: n :: rest, o => match n.toNat? with
    | some n => if n > 0 then parseArgs rest { o with runs := n } else .error "--runs must be positive"
    | none => .error s!"--runs: not a number: {n}"
  | a :: _, _ => .error s!"unknown argument {a}; usage: bench [--bytes N] [--runs N]"

/-- Sweep the capacities over `f`, printing its table: whether every
transfer succeeded. -/
def sweep (o : Options) (f : Family) (block : ByteArray) : IO Bool := do
  IO.println s!"### Throughput over the in-memory link pair, {f.name}\n"
  IO.println s!"{o.bytes} bytes per transfer at an MTU of 1500, median and best of {o.runs} \
    transfers, on {System.Platform.target}.\n"
  IO.println "| Buffers | Median Mb/s | Best Mb/s | Median against the smallest |"
  IO.println "|---|---:|---:|---:|"
  let mut ok := true
  let mut base : Option Nat := none
  try
    -- Warm up: the first transfer of a process is slower.
    let _ ← transfer f capacities.head! o.bytes block
  catch e =>
    IO.println s!"| warm-up | failed: {e} | | |"
    ok := false
  for cap in capacities do
    try
      let mut times := #[]
      for _ in [0:o.runs] do
        times := times.push (← transfer f cap o.bytes block)
      let med := mbps o.bytes (median times)
      let best := mbps o.bytes (times.foldl min times[0]!)
      let b := base.getD med
      base := some b
      IO.println s!"| {showCapacity cap} | {med} | {best} | {med * 100 / max b 1}% |"
    catch e =>
      IO.println s!"| {showCapacity cap} | failed: {e} | | |"
      ok := false
  IO.println ""
  return ok

def run (args : List String) : IO UInt32 := do
  let o ← match parseArgs args {} with
    | .ok o => pure o
    | .error e => IO.eprintln e; return 2
  let block := ByteArray.mk (Array.replicate blockSize 0x5a)
  let mut failed := false
  for f in [ipv4, ipv6] do
    if !(← sweep o f block) then failed := true
  return if failed then 1 else 0

end Smollet.Bench

def main (args : List String) : IO UInt32 := Smollet.Bench.run args
