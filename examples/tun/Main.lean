import Tun

/-!
# smollet over a TUN device

Puts a smollet stack on a TUN device so that it talks TCP with the
kernel's own stack (ADR 0001), over IPv4 and IPv6 (ADR 0012). The
kernel's end of the device has the addresses `--host` (10.200.0.1) and
`--host6` (`fd00:200::1`), and smollet's end `--addr` (10.200.0.2) and
`--addr6` (`fd00:200::2`).

- `tun serve [PORT]` runs an echo server on `[::]`, port 7 by default,
  which takes both families, until interrupted or until `--count`
  connections have finished. Try `ping 10.200.0.2`, `ping6 fd00:200::2`,
  `nc 10.200.0.2 7` and `nc fd00:200::2 7`.
- `tun connect PORT [BYTES]` connects from smollet to the kernel's IPv4
  address, or with `--ipv6` its IPv6 one, on `PORT`, where an echo server
  must be listening, sends `BYTES` bytes (1 MiB by default), and checks
  that the same bytes come back.

Opening a TUN device needs root (`sudo`). The program configures the
device with `ifconfig` on macOS and `ip` on Linux unless `--no-configure`
is given, as it must be for a persistent Linux device set up beforehand.
-/

open Smollet Smollet.TCP
open Smollet.TCP.Socket (Server Client)
open Std.Async (Async)
open Std.Net (IPv4Addr IPv6Addr SocketAddress)

namespace Tun.Main

def usage : String := "\
usage: tun [OPTIONS] serve [PORT]
       tun [OPTIONS] connect PORT [BYTES]

  serve [PORT]           echo server on [::], both families (port 7)
  connect PORT [BYTES]   send BYTES (1048576) to an echo server on the
                         kernel's address and check they come back

options:
  --device NAME          the device to open (default: the next free one;
                         on macOS utun<N>)
  --host A.B.C.D         the kernel's IPv4 address (10.200.0.1)
  --addr A.B.C.D         smollet's IPv4 address (10.200.0.2)
  --host6 ADDR           the kernel's IPv6 address (fd00:200::1)
  --addr6 ADDR           smollet's IPv6 address (fd00:200::2)
  --ipv6                 connect: to the kernel's IPv6 address
  --mtu N                the device's MTU (1500)
  --buffer N             each connection's send and receive buffers, in
                         bytes (262144)
  --count N              serve: stop after N connections
  --no-configure         leave the device's addresses and MTU alone"

inductive Command where
  | serve (port : UInt16)
  | connect (port : UInt16) (bytes : Nat)

structure Options where
  device : String := ""
  host : IPv4Addr := ⟨#v[10, 200, 0, 1]⟩
  addr : IPv4Addr := ⟨#v[10, 200, 0, 2]⟩
  host6 : IPv6Addr := IPv6Addr.ofParts 0xfd00 0x200 0 0 0 0 0 1
  addr6 : IPv6Addr := IPv6Addr.ofParts 0xfd00 0x200 0 0 0 0 0 2
  ipv6 : Bool := false
  mtu : Nat := 1500
  buffer : Nat := 256 <<< 10
  count : Option Nat := none
  configure : Bool := true

/-- Print a line and flush it, so that a script reading a log sees it. -/
def say (line : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn line
  out.flush

/-! ## Arguments -/

def parseAddr (s : String) : Except String IPv4Addr := do
  let parts := s.splitOn "."
  let octets ← parts.mapM fun p => match p.toNat? with
    | some n => if n < 256 then pure n.toUInt8 else throw s!"not an IPv4 address: {s}"
    | none => throw s!"not an IPv4 address: {s}"
  match octets with
  | [a, b, c, d] => return ⟨#v[a, b, c, d]⟩
  | _ => throw s!"not an IPv4 address: {s}"

def parseAddr6 (s : String) : Except String IPv6Addr :=
  match IPv6Addr.ofString s with
  | some a => .ok a
  | none => .error s!"not an IPv6 address: {s}"

def parseNat (what s : String) : Except String Nat :=
  match s.toNat? with
  | some n => .ok n
  | none => .error s!"{what}: not a number: {s}"

def parsePort (s : String) : Except String UInt16 := do
  let n ← parseNat "port" s
  if n == 0 || n > 65535 then throw s!"port out of range: {s}"
  return n.toUInt16

def parseCommand : List String → Except String Command
  | ["serve"] => .ok (.serve 7)
  | ["serve", p] => return .serve (← parsePort p)
  | ["connect", p] => return .connect (← parsePort p) (1 <<< 20)
  | ["connect", p, n] => return .connect (← parsePort p) (← parseNat "bytes" n)
  | [] => .error "no command"
  | c :: _ => .error s!"unknown command or wrong arguments: {c}"

def parseArgs : List String → Options → Except String (Options × Command)
  | "--device" :: v :: rest, o => parseArgs rest { o with device := v }
  | "--host" :: v :: rest, o => do parseArgs rest { o with host := ← parseAddr v }
  | "--addr" :: v :: rest, o => do parseArgs rest { o with addr := ← parseAddr v }
  | "--host6" :: v :: rest, o => do parseArgs rest { o with host6 := ← parseAddr6 v }
  | "--addr6" :: v :: rest, o => do parseArgs rest { o with addr6 := ← parseAddr6 v }
  | "--ipv6" :: rest, o => parseArgs rest { o with ipv6 := true }
  | "--mtu" :: v :: rest, o => do
    let n ← parseNat "--mtu" v
    if n < 576 || n > 65535 then throw "--mtu must be between 576 and 65535"
    parseArgs rest { o with mtu := n }
  | "--buffer" :: v :: rest, o => do
    let n ← parseNat "--buffer" v
    if n == 0 || n > 1 <<< 30 then throw "--buffer must be between 1 and 1073741824"
    parseArgs rest { o with buffer := n }
  | "--count" :: v :: rest, o => do parseArgs rest { o with count := some (← parseNat "--count" v) }
  | "--no-configure" :: rest, o => parseArgs rest { o with configure := false }
  | rest, o => return (o, ← parseCommand rest)

/-! ## The device -/

def runCmd (cmd : String) (args : Array String) : IO Unit := do
  let out ← IO.Process.output { cmd, args }
  if out.exitCode != 0 then
    throw (.userError s!"{cmd} {" ".intercalate args.toList} failed: {out.stderr.trimAscii}")

/-- Give the kernel's end of the device `o.host` and `o.host6`, with
`o.addr` and `o.addr6` as their peers, set its MTU and bring it up. On
Linux the IPv6 address is added once the device is up, since Linux makes
the route to an IPv6 peer only then, and it skips duplicate address
detection, which would hold it back for a second or more: smollet has no
neighbour discovery to answer it with, and needs none on an IP link
(ADR 0012). -/
def configure (d : Device) (o : Options) : IO Unit := do
  if System.Platform.isOSX then
    runCmd "ifconfig" #[d.name, "inet", toString o.host, toString o.addr,
      "mtu", toString o.mtu, "up"]
    runCmd "ifconfig" #[d.name, "inet6", toString o.host6, toString o.addr6, "prefixlen", "128"]
  else
    runCmd "ip" #["addr", "add", toString o.host, "peer", toString o.addr, "dev", d.name]
    runCmd "ip" #["link", "set", "dev", d.name, "mtu", toString o.mtu, "up"]
    runCmd "ip" #["-6", "addr", "add", toString o.host6, "peer", toString o.addr6, "dev", d.name,
      "nodad"]

/-- Whether every connection has finished, but for those in TIME-WAIT,
which only wait out their timer. -/
def settled (i : Interface) : Bool :=
  i.sockets.all fun
    | none => true
    | some slot => slot.socket.state == .timeWait || slot.socket.state == .closed

/-- Wait up to `ms` milliseconds for every connection to finish, so that
the last FINs and ACKs reach the kernel before the device goes. -/
partial def drain (s : Stack) (ms : Nat) : IO Unit := do
  if ms == 0 || (← s.inspect settled) then return
  IO.sleep 50
  drain s (ms - min ms 50)

/-! ## Echo server -/

partial def echoLoop (c : Client) (n : Nat) : Async Nat := do
  match ← c.recv? 65536 with
  | some b =>
    c.send b
    echoLoop c (n + b.size)
  | none => return n

/-- Echo one connection until the peer closes it, then close it too. -/
def echo (c : Client) (finished : IO.Ref Nat) : Async Unit := do
  let peer ← c.getPeerName
  try
    let n ← echoLoop c 0
    c.shutdown
    say s!"{peer}: echoed {n} bytes"
  catch e =>
    IO.eprintln s!"{peer}: {e}"
  c.close
  finished.modify (· + 1)

partial def acceptLoop (srv : Server) (finished : IO.Ref Nat) (accepted : Nat)
    (count : Option Nat) : IO Unit := do
  if let some n := count then
    if accepted ≥ n then return
  let c ← (srv.accept).block
  say s!"{← c.getPeerName}: connected"
  discard <| (echo c finished).toIO
  acceptLoop srv finished (accepted + 1) count

partial def waitFinished (finished : IO.Ref Nat) (n : Nat) : IO Unit := do
  if (← finished.get) ≥ n then return
  IO.sleep 50
  waitFinished finished n

def serve (s : Stack) (o : Options) (port : UInt16) : IO UInt32 := do
  let srv ← Server.mk s
  -- `[::]` takes both families; IPv4 peers are named IPv4-mapped.
  srv.bind (.v6 { addr := IPv6Addr.ofParts 0 0 0 0 0 0 0 0, port })
  srv.listen 16
  say s!"echo server listening on [::]:{port}, at {o.addr} and {o.addr6}"
  let finished ← IO.mkRef 0
  acceptLoop srv finished 0 o.count
  if let some n := o.count then waitFinished finished n
  srv.close
  return 0

/-! ## Client -/

/-- `n` bytes from a seeded generator, so a lost or reordered byte shows. -/
def pattern (n : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity n
  let mut x : UInt32 := 0x12345678
  for _ in [0:n] do
    x := x ^^^ (x <<< 13)
    x := x ^^^ (x >>> 17)
    x := x ^^^ (x <<< 5)
    out := out.push x.toUInt8
  return out

/-- Receive until the peer closes, keeping the pieces: appending to one
array would copy it each time, since it crosses threads (ADR 0008). -/
partial def recvAll (c : Client) (acc : Array ByteArray) : Async (Array ByteArray) := do
  match ← c.recv? 65536 with
  | some b => recvAll c (acc.push b)
  | none => return acc

def concat (pieces : Array ByteArray) : ByteArray :=
  pieces.foldl (· ++ ·) (.emptyWithCapacity (pieces.foldl (· + ·.size) 0))

def connect (s : Stack) (o : Options) (port : UInt16) (bytes : Nat) : IO UInt32 := do
  let data := pattern bytes
  let c ← Client.mk s
  let remote : SocketAddress :=
    if o.ipv6 then .v6 { addr := o.host6, port } else .v4 { addr := o.host, port }
  (c.connect remote).block
  say s!"connected to {remote} from {← c.getSockName}"
  let start ← IO.monoNanosNow
  let received ← (recvAll c #[]).toIO
  (do c.send data; c.shutdown).block
  let back := concat (← IO.ofExcept (← IO.wait received))
  let ns := (← IO.monoNanosNow) - start
  c.close
  say s!"sent {bytes} bytes, received {back.size} in {ns / 1_000_000} ms \
    ({bytes * 8000 / max ns 1} Mb/s each way)"
  if back.data == data.data then
    say "echo matches"
    return 0
  else
    IO.eprintln "echo differs from what was sent"
    return 1

/-! ## Main -/

def run (args : List String) : IO UInt32 := do
  let (o, cmd) ← match parseArgs args {} with
    | .ok r => pure r
    | .error e => IO.eprintln s!"{e}\n{usage}"; return 2
  let d ← Device.open o.device o.mtu
  say s!"opened {d.name}: kernel {o.host} and {o.host6}, smollet {o.addr} and {o.addr6}, \
    MTU {o.mtu}"
  try
    if o.configure then configure d o
    let cfg : Stack.Config :=
      { addresses := [{ address := o.addr, prefixLen := 32 }, { address := .v6 o.addr6, prefixLen := 128 }],
        rxCapacity := o.buffer, txCapacity := o.buffer }
    let (s, a) ← d.attach cfg
    try
      let code ← match cmd with
        | .serve port => serve s o port
        | .connect port bytes => connect s o port bytes
      drain s 2000
      return code
    finally
      s.stop
      a.stopReader
      say s!"packets: {← a.counters.received.get} received, \
        {← a.counters.sent.get} sent, {← a.counters.dropped.get} dropped"
  finally
    d.close

end Tun.Main

def main (args : List String) : IO UInt32 := do
  try Tun.Main.run args
  catch e =>
    IO.eprintln s!"tun: {e}"
    return 1
