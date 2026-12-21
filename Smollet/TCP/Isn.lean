import Smollet.TCP.Socket

/-!
# Initial sequence numbers

RFC 6528's generator, `ISN = M + F(localip, localport, remoteip, remoteport,
secretkey)`, which smoltcp leaves to its caller: its tests stub the ISN as
10000, and `Interface` draws it at random. `M` is a clock ticking every 4
microseconds, and `F` is SipHash-2-4 keyed with the secret, as Linux uses.
Both the secret and the time are inputs, so the engine stays deterministic
(ADR 0001).
-/

namespace Smollet.TCP

/-- SipHash's four words of state. -/
private structure SipState where
  v0 : UInt64
  v1 : UInt64
  v2 : UInt64
  v3 : UInt64

/-- One SipRound. -/
private def SipState.round (s : SipState) : SipState :=
  let rotl (x : UInt64) (b : UInt64) : UInt64 := (x <<< b) ||| (x >>> (64 - b))
  let v0 := s.v0 + s.v1
  let v1 := rotl s.v1 13 ^^^ v0
  let v0 := rotl v0 32
  let v2 := s.v2 + s.v3
  let v3 := rotl s.v3 16 ^^^ v2
  let v0 := v0 + v3
  let v3 := rotl v3 21 ^^^ v0
  let v2 := v2 + v1
  let v1 := rotl v1 17 ^^^ v2
  let v2 := rotl v2 32
  { v0, v1, v2, v3 }

/-- Two SipRounds, after taking in the word `m`. -/
private def SipState.compress (s : SipState) (m : UInt64) : SipState :=
  let s := { s with v3 := s.v3 ^^^ m }.round.round
  { s with v0 := s.v0 ^^^ m }

/-- SipHash-2-4 of `msg` under the key `(k0, k1)`, the key's two halves read
little-endian. -/
def sipHash24 (k0 k1 : UInt64) (msg : ByteArray) : UInt64 := Id.run do
  let full := msg.size / 8
  -- The 0 to 7 bytes after the last full word, read little-endian.
  let tail : UInt64 := Id.run do
    let mut w : UInt64 := 0
    for j in [0:msg.size % 8] do
      w := w ||| ((msg.get! (8 * full + j)).toUInt64 <<< (8 * j).toUInt64)
    return w
  let mut s : SipState :=
    { v0 := k0 ^^^ 0x736f6d6570736575, v1 := k1 ^^^ 0x646f72616e646f6d,
      v2 := k0 ^^^ 0x6c7967656e657261, v3 := k1 ^^^ 0x7465646279746573 }
  for k in [0:full] do
    s := s.compress (msg.extract (8 * k) (8 * k + 8)).toUInt64LE!
  s := s.compress (tail ||| (msg.size.toUInt64 <<< 56))
  s := { s with v2 := s.v2 ^^^ 0xff }.round.round.round.round
  return s.v0 ^^^ s.v1 ^^^ s.v2 ^^^ s.v3

/-- The secret RFC 6528 mixes in: a SipHash key. -/
structure IsnSecret where
  k0 : UInt64
  k1 : UInt64
  deriving DecidableEq, Inhabited

/-- The initial sequence number for a connection between `localEp` and
`remoteEp` opened at `now`. -/
def isnFor (secret : IsnSecret) (now : Instant) (localEp remoteEp : Endpoint) : SeqNum :=
  -- The four-tuple, addresses and ports in network order: 12 bytes over
  -- IPv4, 36 over IPv6.
  let msg := ByteArray.mk ((ipBytes localEp.addr).toArray ++
    #[(localEp.port >>> 8).toUInt8, localEp.port.toUInt8] ++ (ipBytes remoteEp.addr).toArray ++
    #[(remoteEp.port >>> 8).toUInt8, remoteEp.port.toUInt8])
  let f := (sipHash24 secret.k0 secret.k1 msg).toUInt32
  let m := (now.micros / 4).toUInt32
  ⟨m + f⟩

end Smollet.TCP
