import Smollet

/-!
# A TUN device as a smollet link

A TUN device carries raw IP packets between the kernel and a program, which
is the link smollet expects (ADR 0001). `Device.open` opens one through the
C shim in `c/tun.c`: a utun control socket on macOS, `/dev/net/tun` on
Linux. `Device.link` sends the stack's packets to the kernel, and
`Device.attach` starts a task that reads the kernel's packets and hands
them to the stack's `ingress`.

The device is non-blocking. `Link.send` runs in the stack's owner task and
must not wait (ADR 0008), so a packet the device cannot take at once is
dropped and TCP retransmits it. The reader waits in `poll(2)` for at most
`pollMs` between checks that it has been asked to stop.
-/

namespace Tun

@[extern "smollet_tun_open"]
private opaque openRaw (name : @& String) : IO (UInt32 × String)

@[extern "smollet_tun_read"]
private opaque readRaw (fd : UInt32) (max : UInt32) (timeoutMs : UInt32) : IO ByteArray

@[extern "smollet_tun_write"]
private opaque writeRaw (fd : UInt32) (packet : @& ByteArray) : IO Bool

@[extern "smollet_tun_close"]
private opaque closeRaw (fd : UInt32) : IO Unit

/-- How long the reader waits for a packet before checking whether it
should stop, in milliseconds. -/
def pollMs : UInt32 := 100

/-- An open TUN device. -/
structure Device where
  fd : UInt32
  /-- The device's name, such as `utun4` or `tun0`. -/
  name : String
  /-- The largest IP packet it carries. -/
  mtu : Nat

/-- Packets moved, for reporting. -/
structure Counters where
  received : IO.Ref Nat
  sent : IO.Ref Nat
  dropped : IO.Ref Nat

/-- A device's link and the task reading from it. -/
structure Attached where
  counters : Counters
  stop : IO.Ref Bool
  reader : Task (Except IO.Error Unit)

namespace Device

/-- Open the device `name`, or the next free one when `name` is empty. On
macOS a name is `utun<N>`. Needs root, or on Linux a persistent device
made for this user (`ip tuntap add mode tun user $USER`). -/
def «open» (name : String := "") (mtu : Nat := 1500) : IO Device := do
  let (fd, name) ← openRaw name
  return { fd, name, mtu }

/-- Close the device, which removes it unless it is persistent. -/
def close (d : Device) : IO Unit := closeRaw d.fd

/-- The link the stack sends through, counting what it sends and drops. -/
def link (d : Device) (c : Counters) : Smollet.Link where
  mtu := d.mtu
  send p := do
    if ← writeRaw d.fd p then c.sent.modify (· + 1) else c.dropped.modify (· + 1)

/-- Read packets from the device and hand each to `deliver`, until `stop`
is set. -/
partial def readLoop (d : Device) (stop : IO.Ref Bool) (received : IO.Ref Nat)
    (deliver : ByteArray → BaseIO Unit) : IO Unit := do
  if ← stop.get then return
  let p ← readRaw d.fd d.mtu.toUInt32 pollMs
  if p.size > 0 then
    received.modify (· + 1)
    deliver p
  readLoop d stop received deliver

/-- Make a stack on the device, with a task that delivers the device's
packets to it. -/
def attach (d : Device) (cfg : Smollet.Stack.Config) : IO (Smollet.Stack × Attached) := do
  let counters : Counters :=
    { received := ← IO.mkRef 0, sent := ← IO.mkRef 0, dropped := ← IO.mkRef 0 }
  let stack ← Smollet.Stack.new (d.link counters) cfg
  let stop ← IO.mkRef false
  let reader ← IO.asTask (prio := .dedicated) (d.readLoop stop counters.received stack.ingress)
  return (stack, { counters, stop, reader })

end Device

namespace Attached

/-- Stop the reader and wait for it, raising the error that ended it, if
one did. -/
def stopReader (a : Attached) : IO Unit := do
  a.stop.set true
  IO.ofExcept (← IO.wait a.reader)

end Attached

end Tun
