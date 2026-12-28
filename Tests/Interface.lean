import Smollet
import Tests.Harness

/-!
# The interface

smoltcp 0.14.0's IPv4 interface tests that apply to smollet's feature set
(`medium-ip`, `proto-ipv4`, `proto-ipv6`, `socket-tcp`,
`auto-icmp-echo-reply`), ported from `iface/interface/tests`, then
smollet's own: TCP demultiplexing and RSTs, listeners and their backlog,
connecting, sending, and two interfaces talking to each other. The IPv6
tests are in `Tests/InterfaceIPv6.lean`.

Enabling `proto-ipv6` changes nothing in smoltcp's IPv4 path but the
addresses its tests' `setup` gives the interface; these run on the same
five, and pass as they did on the two IPv4 addresses alone.
-/

namespace Smollet.Tests.Interface

open Smollet Smollet.Wire Smollet.TCP
open Std.Net (IPAddr IPv4Addr)

instance : Repr IPv4Addr := ⟨fun a _ => toString a⟩
instance : Repr IPAddr := ⟨fun a _ => toString a⟩

def addr (a b c d : UInt8) : IPv4Addr := ⟨#v[a, b, c, d]⟩

def ba (l : List UInt8) : ByteArray := ofBytes l

/-- smoltcp's test `setup` with `proto-ipv4` and `proto-ipv6`: 192.168.1.1/24,
127.0.0.1/8, fe80::1/64, ::1/128 and fdbe::1/64. smoltcp's IPv4 tests run on
the same five addresses with both features on, so they run on these here.
Its link is not a loopback link, so it takes nothing from or to `::1` or
127/8 (ADR 0015, #78): tests of those run on a copy with `loopbackLink`. -/
def setup : Interface :=
  { addresses := [{ address := addr 192 168 1 1, prefixLen := 24 },
                  { address := addr 127 0 0 1, prefixLen := 8 },
                  { address := .v6 (Std.Net.IPv6Addr.ofParts 0xfe80 0 0 0 0 0 0 1), prefixLen := 64 },
                  { address := .v6 ipv6Loopback, prefixLen := 128 },
                  { address := .v6 (Std.Net.IPv6Addr.ofParts 0xfdbe 0 0 0 0 0 0 1), prefixLen := 64 }],
    isnSecret := { k0 := 0x0706050403020100, k1 := 0x0f0e0d0c0b0a0908 } }

def t0 : Instant := ⟨0⟩

/-- An IPv4 packet's bytes. -/
def frame (src dst : IPv4Addr) (proto : IpProtocol) (payload : ByteArray) : ByteArray :=
  Ipv4Repr.emit { src, dst, protocol := proto, payloadLen := payload.size, hopLimit := 64 } payload

/-- A bare segment. -/
def seg (srcPort dstPort : UInt16) (control : Control) (seq : UInt32) (ack : Option UInt32 := none)
    (payload : ByteArray := .empty) : TcpRepr :=
  { srcPort, dstPort, control, seqNumber := ⟨seq⟩, ackNumber := ack.map (⟨·⟩), windowLen := 1024,
    windowScale := none, maxSegSize := none, sackPermitted := false, sackRanges := [],
    timestamp := none, payload }

/-- Refill an IPv4 header's checksum after editing it. -/
def refill (b : ByteArray) : ByteArray :=
  let z := (b.set! 10 0).set! 11 0
  let c := ~~~ Checksum.data z 20
  (z.set! 10 (hi8 c)).set! 11 (lo8 c)

def tcpFrame (src dst : IPv4Addr) (r : TcpRepr) : ByteArray :=
  frame src dst .tcp (r.emit src dst)

def replyTcp : Option IpPacket → Option TcpRepr
  | some (.ipv4 _ (.tcp r)) | some (.ipv6 _ (.tcp r)) => some r
  | _ => none

def isNone {α : Type} : Option α → Bool
  | none => true
  | some _ => false

/-! ## smoltcp's interface tests -/

def ported : TestM Unit := do
  -- The tests that send from or to 127/8 run on a loopback link, the only
  -- link that carries 127/8 (#78); smoltcp's `setup` takes them on any.
  let loop : Interface := { setup with loopbackLink := true }
  -- test_no_icmp_no_unicast: an unknown protocol sent to the broadcast address
  -- draws no protocol unreachable (RFC 1122 §3.2.2). smoltcp pads the frame to 54 bytes.
  let unknown : Ipv4Repr :=
    { src := addr 127 0 0 1, dst := addr 255 255 255 255, protocol := ⟨0x0c⟩, payloadLen := 0,
      hopLimit := 0x40 }
  let padded := unknown.emit .empty ++ ByteArray.mk (Array.replicate 34 0)
  check "no icmp no unicast" (isNone (loop.ingress t0 padded).2)
  -- test_icmp_error_no_payload
  let fromPeer : Ipv4Repr :=
    { src := addr 127 0 0 2, dst := addr 127 0 0 1, protocol := ⟨0x0c⟩, payloadLen := 0,
      hopLimit := 0x40 }
  let icmp : Icmpv4Repr := .dstUnreachable DstUnreachable.protoUnreachable fromPeer .empty
  let expected := IpPacket.icmpv4 (addr 127 0 0 1) (addr 127 0 0 2) icmp
  check "icmp error no payload" ((loop.ingress t0 (fromPeer.emit .empty)).2 == some expected)
  -- test_local_subnet_broadcasts
  let at24 := { setup with addresses := [{ address := addr 192 168 1 23, prefixLen := 24 }] }
  checkEq "/24 broadcasts"
    ([addr 255 255 255 255, addr 255 255 255 254, addr 192 168 1 255, addr 192 168 1 254].map
      at24.isBroadcastV4) [true, false, true, false]
  let at16 := { setup with addresses := [{ address := addr 192 168 23 24, prefixLen := 16 }] }
  checkEq "/16 broadcasts"
    ([addr 255 255 255 255, addr 255 255 255 254, addr 192 168 23 255, addr 192 168 23 254,
      addr 192 168 255 254, addr 192 168 255 255].map at16.isBroadcastV4)
    [true, false, false, false, false, true]
  let at8 := { setup with addresses := [{ address := addr 192 168 23 24, prefixLen := 8 }] }
  checkEq "/8 broadcasts"
    ([addr 255 255 255 255, addr 255 255 255 254, addr 192 23 1 255, addr 192 23 1 254,
      addr 192 255 255 254, addr 192 255 255 255].map at8.isBroadcastV4)
    [true, false, false, false, false, true]
  -- test_handle_ipv4_broadcast: an echo request to the broadcast address is
  -- answered from the interface's first address
  let echo : Icmpv4Repr := .echoRequest 0x1234 0xabcd (ba [0xaa, 0x00, 0x00, 0xff])
  let expected := IpPacket.icmpv4 (addr 192 168 1 1) (addr 127 0 0 2)
    (.echoReply 0x1234 0xabcd (ba [0xaa, 0x00, 0x00, 0xff]))
  check "ipv4 broadcast echo"
    ((loop.ingress t0 (frame (addr 127 0 0 2) (addr 255 255 255 255) .icmp echo.emit)).2 ==
      some expected)
  -- get_source_address
  let two := { setup with addresses := [{ address := addr 172 18 1 2, prefixLen := 24 },
                                        { address := addr 172 24 24 14, prefixLen := 24 }] }
  checkEq "source address"
    ([addr 172 18 1 254, addr 172 24 24 12, addr 172 24 23 254].map
      fun a => (two.context t0).sourceAddress (.v4 a))
    [some (.v4 (addr 172 18 1 2)), some (.v4 (addr 172 24 24 14)), some (.v4 (addr 172 18 1 2))]
  -- get_source_address_empty_interface
  let none_ := { setup with addresses := [] }
  checkEq "source address, no addresses"
    ([addr 172 18 1 254, addr 172 24 24 12].map fun a => (none_.context t0).sourceAddress (.v4 a))
    [none, none]
  -- tcp_listen_drops_unspecified_src
  let .ok tmpl := (Socket.new 64 64).listen { port := 1234 } | check "listen" false
  let .ok (i, l) := loop.listen tmpl 1 | check "listen" false
  let syn := { seg 65000 1234 .syn 0 with maxSegSize := some 1460 }
  let (i, reply) := i.ingress t0 (tcpFrame (addr 0 0 0 0) (addr 127 0 0 1) syn)
  check "unspecified source: no reply" (isNone reply)
  checkEq "unspecified source: no connection" ((i.listener? l).map (·.queue.size)) (some 0)

/-! ## IP and ICMP -/

def ip : TestM Unit := do
  let peer := addr 192 168 1 2
  let me := addr 192 168 1 1
  -- An echo request to our address is answered.
  let echo : Icmpv4Repr := .echoRequest 7 9 (ba [1, 2, 3])
  check "echo" ((setup.ingress t0 (frame peer me .icmp echo.emit)).2 ==
    some (IpPacket.icmpv4 me peer (.echoReply 7 9 (ba [1, 2, 3]))))
  -- An echo reply, or a request to someone else, or to 224.0.0.1, is not.
  check "echo reply ignored"
    (isNone (setup.ingress t0 (frame peer me .icmp (Icmpv4Repr.echoReply 7 9 .empty).emit)).2)
  check "not for us" (isNone (setup.ingress t0 (frame peer (addr 192 168 1 3) .icmp echo.emit)).2)
  check "all systems" (isNone (setup.ingress t0 (frame peer allSystems .icmp echo.emit)).2)
  -- A broadcast or multicast source is dropped.
  check "broadcast source"
    (isNone (setup.ingress t0 (frame (addr 192 168 1 255) me .icmp echo.emit)).2)
  -- A corrupted header or a fragment is dropped.
  let good := frame peer me .icmp echo.emit
  check "bad header checksum" (isNone (setup.ingress t0 (good.set! 10 0)).2)
  -- More-fragments set, with the header checksum refilled.
  let frag := refill (good.set! 6 0x20)
  check "fragment parses as one" (match Ipv4Repr.parse frag with
    | .error .unsupported => true
    | _ => false)
  check "fragment" (isNone (setup.ingress t0 frag).2)
  check "empty frame" (isNone (setup.ingress t0 .empty).2)
  -- UDP draws a protocol unreachable quoting at most 528 bytes.
  let big := ByteArray.mk (Array.replicate 600 7)
  match (setup.ingress t0 (frame peer me .udp big)).2 with
  | some (.ipv4 header (.icmpv4 (.dstUnreachable code h d))) =>
    checkEq "udp: code" code DstUnreachable.protoUnreachable
    checkEq "udp: quote" d.size 528
    checkEq "udp: quoted length" h.payloadLen 600
    checkEq "udp: reply length" header.payloadLen (8 + 20 + 528)
  | _ => check "udp: protocol unreachable" false
  -- A reply longer than the MTU is dropped.
  let small := { setup with ipMtu := 40 }
  check "reply over mtu" (isNone (small.ingress t0 (frame peer me .icmp
    (Icmpv4Repr.echoRequest 1 1 (ByteArray.mk (Array.replicate 20 0))).emit)).2)

/-! ## TCP -/

def peer : IPv4Addr := addr 192 168 1 2
def me : IPv4Addr := addr 192 168 1 1

def listening (backlog : Nat) : Interface × ListenerHandle := Id.run do
  let .ok tmpl := (Socket.new 1024 1024).listen { port := 80 } | return (setup, ⟨0⟩)
  let .ok r := setup.listen tmpl backlog | return (setup, ⟨0⟩)
  return r

def queued (i : Interface) (l : ListenerHandle) : Nat := ((i.listener? l).map (·.queue.size)).getD 0

def live (i : Interface) : Nat := (i.sockets.filter Option.isSome).size

def tcp : TestM Unit := do
  -- A SYN to a closed port draws RST|ACK; an RST draws nothing.
  let syn := seg 4000 81 .syn 100
  match replyTcp (setup.ingress t0 (tcpFrame peer me syn)).2 with
  | some r =>
    checkEq "rst to syn" (r.control, r.ackNumber, r.srcPort, r.dstPort)
      (.rst, some ⟨101⟩, 81, 4000)
  | none => check "rst to syn" false
  check "no rst to rst" (isNone (setup.ingress t0 (tcpFrame peer me (seg 4000 81 .rst 100))).2)
  -- A SYN to a listener makes a queued connection and no immediate reply.
  let (i, l) := listening 1
  let (i, reply) := i.ingress t0 (tcpFrame peer me (seg 4000 80 .syn 100))
  check "listen: no immediate reply" (isNone reply)
  checkEq "listen: queued" (queued i l, live i) (1, 1)
  let isn := isnFor setup.isnSecret t0 { addr := me, port := 80 } { addr := peer, port := 4000 }
  -- The SYN-ACK goes on egress, with the RFC 6528 ISN.
  let (i, out) := i.egress t0
  match out.toList.map (replyTcp ∘ some) with
  | [some r] => checkEq "syn-ack" (r.control, r.seqNumber, r.ackNumber) (.syn, isn, some ⟨101⟩)
  | _ => check "syn-ack" false
  -- A retransmitted SYN reaches the existing connection.
  let (i, _) := i.ingress t0 (tcpFrame peer me (seg 4000 80 .syn 100))
  checkEq "retransmitted syn" (queued i l, live i) (1, 1)
  -- Not yet established: nothing to accept.
  let (i, c) := i.accept l
  check "accept before ack" (isNone c)
  -- A full backlog drops another SYN silently.
  let (i, reply) := i.ingress t0 (tcpFrame peer me (seg 4001 80 .syn 500))
  check "backlog: no reply" (isNone reply)
  checkEq "backlog: not queued" (queued i l, live i) (1, 1)
  -- The handshake's ACK makes it acceptable.
  let (i, _) := i.ingress t0 (tcpFrame peer me (seg 4000 80 .none 101 (some (isn.val + 1))))
  let (i, c) := i.accept l
  match c with
  | some h =>
    checkEq "accepted" ((i.socket? h).map (·.state)) (some .established)
    checkEq "accepted: dequeued" (queued i l) 0
  | none => check "accepted" false
  -- An RST in SYN-RECEIVED returns smoltcp's socket to LISTEN; the copy is dropped.
  let (i, l) := listening 4
  let (i, _) := i.ingress t0 (tcpFrame peer me (seg 4000 80 .syn 100))
  let (i, _) := i.egress t0
  let (i, _) := i.ingress t0 (tcpFrame peer me (seg 4000 80 .rst 101))
  checkEq "rst in syn-received" (queued i l, live i) (0, 0)
  check "rst in syn-received: index" (i.indexWellFormed && i.untupled.isEmpty)
  -- So does a SYN in the window, and the peer's next SYN is queued (#152).
  let (i, l) := listening 4
  let (i, _) := i.ingress t0 (tcpFrame peer me (seg 4000 80 .syn 100))
  let (i, _) := i.egress t0
  let (i, _) := i.ingress t0 (tcpFrame peer me (seg 4000 80 .syn 105))
  checkEq "syn in syn-received" (queued i l, live i) (0, 0)
  check "syn in syn-received: index" (i.indexWellFormed && i.untupled.isEmpty)
  let (i, _) := i.ingress t0 (tcpFrame peer me (seg 4000 80 .syn 105))
  checkEq "syn in syn-received: the next is queued" (queued i l, live i) (1, 1)
  -- Stopping a listener aborts what it queued: an RST goes out, then the slot is freed.
  let (i, l) := listening 4
  let (i, _) := i.ingress t0 (tcpFrame peer me (seg 4000 80 .syn 100))
  let (i, _) := i.egress t0
  let i := i.unlisten l
  let (i, out) := i.egress t0
  match out.toList.map (replyTcp ∘ some) with
  | [some r] => checkEq "unlisten: rst" r.control .rst
  | _ => check "unlisten: rst" false
  checkEq "unlisten: freed" (live i) 0
  check "unlisten: no listener" (isNone (i.listener? l))
  -- A second listener on the same port is refused, on any address.
  let (i, _) := listening 1
  let .ok tmpl := (Socket.new 64 64).listen { addr := some me, port := 80 } | check "listen" false
  checkEq "listen: in use" (match i.listen tmpl 1 with
    | .error e => some e
    | .ok _ => none) (some .addressInUse)

/-! ## What a step changed -/

/-- The socket and listener indices a step recorded as changed. -/
def changed (i : Interface) : List Nat × List Nat :=
  let (_, ch) := i.takeChanges
  (ch.sockets.toList.map (·.idx), ch.listeners.toList.map (·.idx))

/-- The record the shell wakes waiting calls from: a missing entry would
leave a call waiting forever. -/
def changes : TestM Unit := do
  let isn := isnFor setup.isnSecret t0 { addr := me, port := 80 } { addr := peer, port := 4000 }
  -- A SYN to a listener reports the listener and its new connection.
  let (i, l) := listening 4
  let (i, _) := i.takeChanges
  let (i, _) := i.ingress t0 (tcpFrame peer me (seg 4000 80 .syn 100))
  checkEq "changes: syn" (changed i) ([0], [l.idx])
  -- Sending the SYN-ACK reports the connection, and the listener queuing it.
  let (i, _) := i.takeChanges
  let (i, _) := i.egress t0
  checkEq "changes: syn-ack" (changed i) ([0], [l.idx])
  -- An egress with nothing to send reports nothing.
  let (i, _) := i.takeChanges
  let (i, _) := i.egress t0
  checkEq "changes: idle egress" (changed i) ([], [])
  -- The handshake's final ACK reaches the connection, not the listener, and
  -- reports the listener through it: `accept` now has a connection.
  let (i, _) := i.ingress t0 (tcpFrame peer me (seg 4000 80 .none 101 (some (isn.val + 1))))
  checkEq "changes: final ack" (changed i) ([0], [l.idx])
  -- An RST in SYN-RECEIVED drops the connection, reporting both.
  let (i, l) := listening 4
  let (i, _) := i.ingress t0 (tcpFrame peer me (seg 4000 80 .syn 100))
  let (i, _) := i.egress t0
  let (i, _) := i.takeChanges
  let (i, _) := i.ingress t0 (tcpFrame peer me (seg 4000 80 .rst 101))
  checkEq "changes: rst in syn-received" (changed i) ([0], [l.idx])
  -- A user call through `modifySocket` reports its socket.
  let .ok (i, h) := setup.connect t0 ((Socket.new 64 64).setTimeout (some (.ofMillis 1000)))
      { addr := peer, port := 80 } | check "changes: connect" false
  let (i, _) := i.egress t0
  let (i, _) := i.takeChanges
  let i := i.modifySocket h (Socket.setNagleEnabled · false)
  checkEq "changes: user call" (changed i) ([h.idx], [])
  -- A connection that times out in egress is reported.
  let (i, _) := i.takeChanges
  let (i, _) := i.egress (Instant.ofMillis 2000)
  checkEq "changes: timed out" (changed i) ([h.idx], [])
  checkEq "changes: timed out state" ((i.socket? h).map (·.state)) (some .closed)

/-! ## Connecting and sending -/

def connecting : TestM Unit := do
  let remote : Endpoint := { addr := peer, port := 80 }
  -- Ephemeral ports go up from `nextPort`, skipping those in use.
  let .ok (i, h1) := setup.connect t0 (Socket.new 64 64) remote | check "connect" false
  let .ok (i, h2) := i.connect t0 (Socket.new 64 64) remote | check "connect" false
  checkEq "ephemeral ports"
    ([h1, h2].map fun h => (i.socket? h).bind (·.localEndpoint) |>.map (·.port))
    [some 49152, some 49153]
  checkEq "source address" ((i.socket? h1).bind (·.localEndpoint) |>.map (·.addr)) (some (.v4 me))
  -- The same four-tuple again is refused.
  checkEq "tuple in use"
    (match i.connect t0 (Socket.new 64 64) remote { port := 49152 } with
      | .error e => some e
      | .ok _ => none) (some .addressInUse)
  -- The last port wraps around to the first free one.
  let wrap := { setup with nextPort := 65535 }
  let .ok (wrap, h) := wrap.connect t0 (Socket.new 64 64) remote | check "connect" false
  let .ok (wrap, h') := wrap.connect t0 (Socket.new 64 64) remote | check "connect" false
  checkEq "wrap"
    ([h, h'].map fun h => (wrap.socket? h).bind (·.localEndpoint) |>.map (·.port))
    [some 65535, some 49152]
  -- Nothing to connect from, or to.
  checkEq "no address"
    (match ({ setup with addresses := [] } : Interface).connect t0 (Socket.new 64 64) remote with
      | .error e => some e
      | .ok _ => none) (some .unaddressable)
  -- An IPv6 remote from an interface with no IPv6 address: there is no
  -- source address, so the connection is refused, and the socket API raises
  -- ENETUNREACH (#72). smoltcp chooses ::1, which is not the interface's, so
  -- `prepare` forgot the connection without sending its SYN. With an IPv6
  -- address the SYN goes (`Tests/InterfaceIPv6.lean`).
  let v4only := { setup with addresses := setup.addresses.take 2 }
  let v6peer : Endpoint := { addr := .v6 (Std.Net.IPv6Addr.ofParts 0xfe80 0 0 0 0 0 0 2), port := 80 }
  checkEq "IPv6 remote"
    (match v4only.connect t0 (Socket.new 64 64) v6peer with
      | .error e => some e
      | .ok _ => none) (some .unaddressable)
  checkEq "port 0"
    (match setup.connect t0 (Socket.new 64 64) { remote with port := 0 } with
      | .error e => some e
      | .ok _ => none) (some .unaddressable)
  -- A new connection has its SYN to send now.
  checkEq "poll at" i.pollAt (some ⟨0⟩)
  -- With no budget, nothing goes and the socket keeps `prepare`'s state.
  let .ok (one, h) := setup.connect t0 (Socket.new 64 64) remote | check "connect" false
  let (one', out) := one.egress t0 0
  checkEq "budget 0" out.size 0
  checkEq "budget 0: prepared" ((one'.socket? h).map (·.remoteLastTs)) (some (some t0))
  checkEq "budget 0: syn not sent" ((one'.socket? h).map (·.remoteLastSeq))
    ((one.socket? h).map (·.remoteLastSeq))
  let (_, out) := one'.egress t0 1
  checkEq "budget 1" out.size 1
  -- A segment over the MTU is dropped, but the socket counts it as sent.
  let small := { setup with ipMtu := 40 }
  let .ok (small, h) := small.connect t0 (Socket.new 64 64) remote | check "connect" false
  let (small, out) := small.egress t0
  checkEq "over mtu: dropped" out.size 0
  checkEq "over mtu: sent" ((small.socket? h).map fun s => s.remoteLastSeq == s.localSeqNo.add 1)
    (some true)
  -- A released socket is dropped once it has closed and sent its last segment:
  -- closing in SYN-SENT sends an RST, as does aborting.
  let (i, _) := i.egress t0
  let i := (i.modifySocket h1 Socket.close).release h1
  let i := (i.modifySocket h2 Socket.abort).release h2
  checkEq "released, rst pending" (isNone (i.socket? h1), isNone (i.socket? h2)) (false, false)
  let (i, out) := i.egress t0
  checkEq "released: rsts sent" (out.toList.map fun p => (replyTcp (some p)).map (·.control))
    [some .rst, some .rst]
  checkEq "released: freed" (isNone (i.socket? h1), isNone (i.socket? h2)) (true, true)
  -- A socket released already closed, with no tuple, is dropped at once:
  -- egress would never visit it again (#62).
  let (i, h3) := i.addSocket (Socket.new 64 64)
  let i := i.release h3
  checkEq "released closed: freed at once" (isNone (i.socket? h3)) true
  checkEq "released closed: nothing prunable"
    (i.sockets.toList.zipIdx.any fun | (some slot, k) => i.prunable k slot | _ => false) false

/-! ## Two interfaces -/

/-- Whether `connectionFor` finds the socket for `p`, a packet arriving at
`i`, that a walk of the socket set finds (#64). -/
def lookupAgrees (i : Interface) : IpPacket → Bool
  | .ipv4 h (.tcp r) => i.connectionFor (.v4 h.src) (.v4 h.dst) r == i.connectionScan (.v4 h.src) (.v4 h.dst) r
  | .ipv6 h (.tcp r) => i.connectionFor (.v6 h.src) (.v6 h.dst) r == i.connectionScan (.v6 h.src) (.v6 h.dst) r
  | _ => true

/-- Deliver every packet in `pkts` to `dst`, collecting its replies, and
whether the index found each one's socket as the walk would. -/
def deliver (dst : Interface) (now : Instant) (pkts : Array IpPacket) :
    Interface × Array IpPacket × Bool :=
  pkts.foldl (init := (dst, #[], true)) fun (i, out, ok) p =>
    let ok := ok && lookupAgrees i p
    let (i, r) := i.ingress now p.emit
    (i, (match r with | some r => out.push r | none => out), ok)

/-- The step invariants every socket of `i` breaks, named by slot, and the
connection index if it disagrees with the socket set. -/
def broken (i : Interface) : List String :=
  (if i.indexWellFormed then [] else ["index or ready set"]) ++
  i.sockets.toList.zipIdx.flatMap fun
    | (some slot, idx) => slot.socket.broken.map (s!"slot {idx}: " ++ ·) ++
      (if i.prunable idx slot then [s!"slot {idx}: left unpruned"] else [])
    | (none, _) => []

/-- What the ready set got wrong just after an egress at `now` (#62): a
socket a full pass finds something to do for, or a `pollAt` other than
the socket set's. -/
def unready (i : Interface) (now : Instant) : List String :=
  let (x, _) := i.takeChanges
  let { iface := x, out, sent, .. } := x.egressPass now (1 <<< 30) #[]
  (if out.isEmpty && sent.isEmpty && x.changedSockets.isEmpty then [] else ["left for a full pass"]) ++
  (if i.pollAt == i.pollAtScan then [] else ["pollAt"])

/-- Exchange packets between `a` and `b` until both are quiet, a round every
millisecond from `now`, checking the step invariants of every socket after
each round. Returns the time the exchange ended and the invariants broken. -/
def exchange (a b : Interface) (now : Instant) (rounds : Nat := 100) :
    Interface × Interface × Instant × List String := Id.run do
  let mut a := a
  let mut b := b
  let mut now := now
  let mut toA : Array IpPacket := #[]
  let mut toB : Array IpPacket := #[]
  let mut bad : List String := []
  for _ in [0:rounds] do
    let (a1, rA, okA) := deliver a now toA
    let (a2, outA) := a1.egress now
    let (b1, rB, okB) := deliver b now toB
    let (b2, outB) := b1.egress now
    a := a2
    b := b2
    bad := bad ++ broken a1 ++ broken a ++ broken b1 ++ broken b ++
      (if okA && okB then [] else ["connection lookup"]) ++ unready a now ++ unready b now
    toB := rA ++ outA
    toA := rB ++ outB
    if toA.isEmpty && toB.isEmpty && a.pollAt.isNone && b.pollAt.isNone then break
    now := now + Duration.ofMillis 1
  return (a, b, now, bad)

def twoInterfaces : TestM Unit := do
  let client : Interface :=
    { setup with addresses := [{ address := addr 10 0 0 1, prefixLen := 24 }], nextPort := 50000 }
  let server : Interface :=
    { setup with addresses := [{ address := addr 10 0 0 2, prefixLen := 24 }],
                 isnSecret := { k0 := 1, k1 := 2 } }
  let .ok tmpl := (Socket.new 4096 4096).listen { port := 7 } | check "listen" false
  let .ok (server, l) := server.listen tmpl 8 | check "listen" false
  let .ok (client, c) := client.connect t0 (Socket.new 4096 4096) { addr := addr 10 0 0 2, port := 7 }
    | check "connect" false
  let (client, server, now, bad) := exchange client server t0
  checkEq "invariants" bad []
  checkEq "client established" ((client.socket? c).map (·.state)) (some .established)
  let (server, s?) := server.accept l
  let some s := s? | check "accept" false
  checkEq "server established" ((server.socket? s).map (·.state)) (some .established)
  -- Data both ways.
  let msg := ba (List.range 3000 |>.map (·.toUInt8))
  let client := client.modifySocket c fun sock => match sock.sendSlice msg with
    | .ok (sock, _) => sock
    | .error _ => sock
  let (client, server, now, bad) := exchange client server now
  checkEq "invariants" bad []
  let got := (server.socket? s).map fun sock => match sock.recvSlice 4096 with
    | .ok (_, d) => d.data
    | .error _ => #[]
  checkEq "data arrives" got (some msg.data)
  -- Close from the client: FIN, ACK, then the server closes too.
  let client := client.modifySocket c Socket.close
  let (client, server, now, bad) := exchange client server now 30
  checkEq "invariants" bad []
  checkEq "server close-wait" ((server.socket? s).map (·.state)) (some .closeWait)
  let server := server.modifySocket s Socket.close
  let (client, server, now, bad) := exchange client server now 30
  checkEq "invariants" bad []
  checkEq "client time-wait" ((client.socket? c).map (·.state)) (some .timeWait)
  checkEq "server closed" ((server.socket? s).map (·.state)) (some .closed)
  -- TIME-WAIT ends 2×MSL later (`closeDelay`, #89), sending nothing but
  -- reporting the change.
  let (client, _) := client.takeChanges
  let (client, out) := client.egress (now + closeDelay)
  checkEq "time-wait over" ((client.socket? c).map (·.state)) (some .closed)
  checkEq "time-wait over: nothing sent" out.size 0
  checkEq "time-wait over: reported" (changed client) ([c.idx], [])

/-! ## Egress revisits only the sockets that sent

`egress` visits every slot once, then only the slots that sent in the pass
before (#62). These run the same connections twice, once with it and once
with `egressFull`, smoltcp's full passes, and ask for the same packets in
the same order, every round. -/

/-- `egress` as smoltcp's `poll` does it: full passes over the socket set
until one sends nothing or the budget runs out. -/
def egressFull (i : Interface) (now : Instant) (budget : Nat) : Interface × Array IpPacket := Id.run do
  let mut r := i.egressPass now budget #[]
  for _ in [0:budget] do
    if r.sent.isEmpty || r.exhausted then break
    r := r.iface.egressPass now r.budget r.out
  return (r.iface, r.out)

/-- Exchange packets between `a` and `b` as `exchange` does, egressing with
`eg`, and give every round's packets from each side. Also gives whether
some full pass after an egress found a segment to send or a socket to
change, which `Socket.prepare_idle` rules out unless the budget ran out,
or the connection index went wrong. -/
def exchangeWith (eg : Interface → Instant → Interface × Array IpPacket) (a b : Interface)
    (now : Instant) (rounds : Nat) : Interface × Interface × Array (Array ByteArray) × Bool := Id.run do
  let mut a := a
  let mut b := b
  let mut now := now
  let mut toA : Array IpPacket := #[]
  let mut toB : Array IpPacket := #[]
  let mut trace := #[]
  let mut leftover := false
  for _ in [0:rounds] do
    let (a1, rA, okA) := deliver a now toA
    let (a2, outA) := eg a1 now
    let (b1, rB, okB) := deliver b now toB
    let (b2, outB) := eg b1 now
    if !(okA && okB && a2.indexWellFormed && b2.indexWellFormed) then leftover := true
    if a2.pollAt != a2.pollAtScan || b2.pollAt != b2.pollAtScan then leftover := true
    for x in [a2, b2] do
      let (x, _) := x.takeChanges
      let { iface := x, out, sent, .. } := x.egressPass now (1 <<< 30) #[]
      if !out.isEmpty || !sent.isEmpty || !x.changedSockets.isEmpty then leftover := true
    a := a2
    b := b2
    trace := trace.push ((outA ++ outB).map (·.emit))
    toB := rA ++ outA
    toA := rB ++ outB
    if toA.isEmpty && toB.isEmpty && a.pollAt.isNone && b.pollAt.isNone then break
    now := now + Duration.ofMillis 1
  return (a, b, trace, leftover)

/-- A client with `n` connections to a server, every one established and
accepted, the even ones with `bytes` queued to send from each end and the
odd ones idle, and the first connection aborted. -/
def busyPair (n bytes : Nat) : Interface × Interface := Id.run do
  let client0 : Interface :=
    { setup with addresses := [{ address := addr 10 0 0 1, prefixLen := 24 }], nextPort := 50000 }
  let server : Interface :=
    { setup with addresses := [{ address := addr 10 0 0 2, prefixLen := 24 }],
                 isnSecret := { k0 := 1, k1 := 2 } }
  let .ok tmpl := (Socket.new 16384 16384).listen { port := 7 } | return (client0, server)
  let .ok (server, l) := server.listen tmpl n | return (client0, server)
  let mut opening := client0
  for _ in [0:n] do
    let .ok (c, _) := opening.connect t0 (Socket.new 16384 16384) { addr := addr 10 0 0 2, port := 7 }
      | return (opening, server)
    opening := c
  let (open_, server, _, _) := exchange opening server t0
  let mut client := open_
  let mut server := server
  let mut accepted := #[]
  for _ in [0:n] do
    let (s, h?) := server.accept l
    server := s
    if let some h := h? then accepted := accepted.push h
  let msg := ByteArray.mk (Array.replicate bytes 0x61)
  let send (sock : Socket) := match sock.sendSlice msg with
    | .ok (sock, _) => sock
    | .error _ => sock
  for k in [0:n] do
    if k % 2 == 0 then
      client := client.modifySocket ⟨k⟩ send
      if let some h := accepted[k]? then server := server.modifySocket h send
  return (client.modifySocket ⟨1⟩ Socket.abort, server)

/-- 127/8 stays inside the host: RFC 1122 §3.2.1.3 (g) has it "NOT appear
outside a host" (#78). On `setup`, whose link is not a loopback link, the
interface takes no packet from or to 127/8, answers none and sends none,
where smoltcp took one to 127.0.0.1 from any host and answered one from
127.0.0.2 onto the link. On a loopback link it takes them as smoltcp
does. -/
def offLoopback : TestM Unit := do
  let loop : Interface := { setup with loopbackLink := true }
  let lan := addr 192 168 1 2
  let echo : Icmpv4Repr := .echoRequest 0x1234 0xabcd (ba [0xaa, 0x00, 0x00, 0xff])
  for (src, dst, offLink) in [(addr 127 0 0 2, addr 127 0 0 1, false),
      (addr 127 0 0 2, addr 192 168 1 1, false), (lan, addr 127 0 0 1, false),
      (addr 127 0 0 2, addr 255 255 255 255, false), (lan, addr 192 168 1 1, true)] do
    let answered (i : Interface) := !isNone (i.ingress t0 (frame src dst .icmp echo.emit)).2
    checkEq s!"127/8: echo {src} to {dst}: answered off and on a loopback link"
      (answered setup, answered loop) (offLink, true)
  let unknown : Ipv4Repr :=
    { src := addr 127 0 0 2, dst := addr 127 0 0 1, protocol := ⟨0x0c⟩, payloadLen := 0,
      hopLimit := 0x40 }
  check "127/8: no protocol unreachable" (isNone (setup.ingress t0 (unknown.emit .empty)).2)
  -- A SYN from or to 127/8 makes no connection off a loopback link.
  let .ok tmpl := (Socket.new 64 64).listen { port := 1234 } | check "127/8: listen" false
  let syn := { seg 65000 1234 .syn 0 with maxSegSize := some 1460 }
  for (src, dst) in [(addr 127 0 0 2, addr 192 168 1 1), (lan, addr 127 0 0 1)] do
    let queued (i : Interface) : Option Nat :=
      match i.listen tmpl 1 with
      | .ok (i, l) => ((i.ingress t0 (tcpFrame src dst syn)).1.listener? l).map (·.queue.size)
      | .error _ => none
    checkEq s!"127/8: syn {src} to {dst}: queued off and on a loopback link"
      (queued setup, queued loop) (some 0, some 1)
  -- Nor does a connection to or from 127/8 send its SYN off a loopback link.
  let syns (i : Interface) (remote : IPv4Addr) (local_ : Option IPv4Addr) : Option Nat :=
    match i.connect t0 (Socket.new 64 64) { addr := .v4 remote, port := 80 }
        { addr := local_.map .v4 } with
    | .ok (i, _) => some (i.egress t0).2.size
    | .error _ => none
  for (remote, local_, offLink) in [(addr 127 0 0 1, none, 0),
      (addr 127 0 0 1, some (addr 192 168 1 1), 0), (lan, some (addr 127 0 0 1), 0),
      (lan, none, 1)] do
    checkEq s!"127/8: connect from {local_} to {remote}: syns off and on a loopback link"
      (syns setup remote local_, syns loop remote local_) (some offLink, some 1)

def egressPasses : TestM Unit := do
  for (n, bytes) in [(1, 40_000), (6, 40_000), (9, 3000)] do
    let (client, server) := busyPair n bytes
    checkEq s!"{n} connections: all open" (live client, live server) (n, n)
    for budget in [1 <<< 30, 3, 1] do
      let (_, _, fast, leftover) := exchangeWith (·.egress · budget) client server t0 400
      let (_, _, full, _) := exchangeWith (egressFull · · budget) client server t0 400
      checkEq s!"{n} connections, budget {budget}: same packets" (fast.map (·.map (·.data))) (full.map (·.map (·.data)))
      check s!"{n} connections, budget {budget}: sent" (fast.any (!·.isEmpty))
      if budget == 1 <<< 30 then
        checkEq s!"{n} connections: nothing left for a full pass" leftover false

/-- Egress `i` at each of `times`, delivering nothing, with `egress` and
with `egressFull`. Gives whether both sent the same packets every time and
the ready set held after each egress (`unready`, `indexWellFormed`), how
many packets went, and the interface at the end. -/
def sweep (i : Interface) (times : List Instant) : Bool × Nat × Interface := Id.run do
  let mut fast := i
  let mut full := i
  let mut ok := true
  let mut sent := 0
  for t in times do
    let (f1, o1) := fast.egress t
    let (f2, o2) := egressFull full t (1 <<< 30)
    if o1.map (·.emit.data) != o2.map (·.emit.data) then ok := false
    if !(unready f1 t).isEmpty || !f1.indexWellFormed then ok := false
    sent := sent + o1.size
    fast := f1
    full := f2
  return (ok, sent, fast)

/-- `n` instants `step` milliseconds apart, from `start` milliseconds. -/
def instants (start step n : Nat) : List Instant :=
  (List.range n).map fun k => Instant.ofMillis (start + k * step)

/-- How many slots of `i` hold a socket in `st`. -/
def inState (i : Interface) (st : State) : Nat :=
  (i.sockets.filter fun | some slot => slot.socket.state == st | none => false).size

/-- Timers egress must not miss: whatever comes due when nothing arrives
is sent at the same instant with the ready set as with full passes. -/
def readyTimers : TestM Unit := do
  let (client, server) := busyPair 4 40_000
  -- Data that never arrives: retransmissions backing off, then the user
  -- timeout's RST on the sockets that have one.
  let timed := [0, 2].foldl (fun i k => i.modifySocket ⟨k⟩ (·.setTimeout (some (Duration.ofMillis 20_000)))) client
  let (ok, sent, after) := sweep timed (instants 100 250 240)
  check "retransmissions and timeouts: as full passes" ok
  check "retransmissions and timeouts: sent" (sent > 8) s!"sent {sent}"
  checkEq "retransmissions and timeouts: timed out" ((after.socket? ⟨0⟩).map (·.state)) (some .closed)
  -- Keep-alives on the idle connections.
  let kept := [1, 3].foldl (fun i k => i.modifySocket ⟨k⟩ (·.setKeepAlive (some (Duration.ofMillis 1000)))) server
  let (ok, sent, _) := sweep kept (instants 100 100 100)
  check "keep-alives: as full passes" ok
  check "keep-alives: sent" (sent > 4) s!"sent {sent}"
  -- A delayed ACK, after one batch of the client's data arrives.
  let (_, out) := client.egress (Instant.ofMillis 100)
  let (acking, _, _) := deliver server (Instant.ofMillis 100) out
  let (ok, sent, _) := sweep acking (instants 100 1 50)
  check "delayed ack: as full passes" ok
  check "delayed ack: sent" (sent > 0)
  -- TIME-WAIT's end, which sends nothing but closes the socket.
  let (c2, s2) := busyPair 2 0
  let c2 := (c2.modifySocket ⟨0⟩ Socket.close).modifySocket ⟨1⟩ Socket.close
  let s2 := [0, 1].foldl (fun i k => i.modifySocket ⟨k⟩ Socket.close) s2
  let (c2, _, now, bad) := exchange c2 s2 (Instant.ofMillis 100) 50
  checkEq "time-wait: invariants" bad []
  -- The server's slots need not be the accepted sockets in order, so ask
  -- only that some connection got there.
  check "time-wait: reached" (inState c2 .timeWait > 0) s!"{inState c2 .timeWait} in time-wait"
  -- 30 instants 10 s apart pass the end of TIME-WAIT, 240 s on (#89).
  let (ok, _, after) := sweep c2 (instants (now.micros.toNat / 1000) 10000 30)
  check "time-wait: as full passes" ok
  checkEq "time-wait: over" (inState after .timeWait) 0

/-! ## Finding a segment's socket

The interface finds the socket for an arriving segment by its four-tuple
(#64), and must find the one smoltcp's walk of the socket set finds. -/

/-- A segment from `peer:4000` to `me:80`. -/
def fromPeer (r : TcpRepr) : IpPacket :=
  .ipv4 { src := peer, dst := me, protocol := .tcp, payloadLen := 20, hopLimit := 64 } (.tcp r)

def ackFromPeer : IpPacket := fromPeer (seg 4000 80 .none 101 (some 1))

def synFromPeer : IpPacket := fromPeer (seg 4000 80 .syn 100)

def connectionIndex : TestM Unit := do
  let tuple : Tuple := { localEp := { addr := me, port := 80 }, remoteEp := { addr := peer, port := 4000 } }
  let slots (i : Interface) : List Nat := (i.connections.getD tuple #[]).toList
  -- A connection a listener makes is indexed by its tuple.
  let (i, _) := listening 4
  let (i, _) := i.ingress t0 (tcpFrame peer me (seg 4000 80 .syn 100))
  check "syn: index" i.indexWellFormed
  checkEq "syn: indexed" (slots i) [0]
  checkEq "syn: found" (i.connectionFor peer me (seg 4000 80 .none 101 (some 1))) (some 0)
  check "syn: as the walk" (lookupAgrees i ackFromPeer)
  -- Aborted, it keeps its tuple until its RST goes, but takes nothing: a new
  -- SYN on the same tuple reaches the listener, which makes a second slot
  -- with the same tuple.
  let i := i.modifySocket ⟨0⟩ Socket.abort
  check "abort: as the walk" (lookupAgrees i ackFromPeer)
  checkEq "abort: found none" (i.connectionFor peer me (seg 4000 80 .none 101 (some 1))) none
  let (i, _) := i.ingress t0 (tcpFrame peer me (seg 4000 80 .syn 300))
  check "same tuple: index" i.indexWellFormed
  checkEq "same tuple: both indexed" (slots i) [0, 1]
  checkEq "same tuple: found the new one" (i.connectionFor peer me (seg 4000 80 .syn 300)) (some 1)
  check "same tuple: as the walk" (lookupAgrees i ackFromPeer)
  -- The RST clears the old slot's tuple, and only the new slot stays indexed.
  let (i, out) := i.egress t0
  checkEq "rst and syn-ack" (out.toList.map fun p => (replyTcp (some p)).map (·.control))
    [some .rst, some .syn]
  check "after rst: index" i.indexWellFormed
  checkEq "after rst: new one indexed" (slots i) [1]
  check "after rst: as the walk" (lookupAgrees i ackFromPeer)
  -- Dropping a slot drops its entry.
  let i := (i.modifySocket ⟨1⟩ Socket.abort).release ⟨1⟩
  let (i, _) := i.egress t0
  check "released: index" i.indexWellFormed
  checkEq "released: gone" (slots i, live i) ([], 0)
  -- Sockets listening in the socket set take SYNs for any tuple, the first
  -- of them before a later connection.
  let .ok lst := (Socket.new 1024 1024).listen { port := 80 } | check "listen" false
  let (i, a) := setup.addSocket lst
  let (i, b) := i.addSocket lst
  checkEq "listening: untupled" (i.untupled.toList, i.connections.size) ([a.idx, b.idx], 0)
  check "listening: as the walk" (lookupAgrees i synFromPeer)
  let (i, _) := i.ingress t0 (tcpFrame peer me (seg 4000 80 .syn 100))
  check "listening: index" i.indexWellFormed
  checkEq "listening: the first took it" (slots i, i.untupled.toList) ([a.idx], [b.idx])
  let (i, _) := i.ingress t0 (tcpFrame peer me (seg 4001 80 .syn 100))
  check "listening: index after the second" i.indexWellFormed
  checkEq "listening: the second took the next" (i.untupled.toList, i.connections.size) ([], 2)
  -- Connecting refuses a tuple in use, by the index.
  let r := i.connect t0 (Socket.new 64 64) { addr := peer, port := 4000 } { addr := some me, port := 80 }
  checkEq "connect: in use" (match r with | .error e => some e | .ok _ => none) (some .addressInUse)

/-! ## Why connections close -/

def closedBy (i : Interface) (h : SocketHandle) : Option (Option CloseReason) :=
  (i.sockets[h.idx]?.join).map (·.closedBy)

def closeReasons : TestM Unit := do
  let client : Interface :=
    { setup with addresses := [{ address := addr 10 0 0 1, prefixLen := 24 }], nextPort := 50000 }
  let server : Interface :=
    { setup with addresses := [{ address := addr 10 0 0 2, prefixLen := 24 }],
                 isnSecret := { k0 := 1, k1 := 2 } }
  let remote : Endpoint := { addr := addr 10 0 0 2, port := 7 }
  -- No listener: the RST that answers the SYN refuses the connection.
  let .ok (c1, h) := client.connect t0 (Socket.new 64 64) remote | check "connect" false
  let (c1, _, _, _) := exchange c1 server t0
  checkEq "refused: closed" ((c1.socket? h).map (·.state)) (some .closed)
  checkEq "refused" (closedBy c1 h) (some (some .refused))
  -- An RST on an established connection resets it; the side that aborted
  -- closed it itself.
  let .ok tmpl := (Socket.new 64 64).listen { port := 7 } | check "listen" false
  let .ok (srv, l) := server.listen tmpl 1 | check "listen" false
  let .ok (c2, h) := client.connect t0 (Socket.new 64 64) remote | check "connect" false
  let (c2, srv, now, _) := exchange c2 srv t0
  let (srv, some s) := srv.accept l | check "accept" false
  checkEq "reset: established" ((c2.socket? h).map (·.state)) (some .established)
  checkEq "established: no reason" (closedBy c2 h) (some none)
  let srv := srv.modifySocket s Socket.abort
  let (c2, srv, _, _) := exchange c2 srv now
  checkEq "reset" (closedBy c2 h) (some (some .reset))
  checkEq "aborted: no reason" (closedBy srv s) (some none)
  -- The user timeout closes a connection whose peer never answers, with an RST.
  let quiet := (Socket.new 64 64).setTimeout (some (Duration.ofMillis 1000))
  let .ok (c3, h) := client.connect t0 quiet remote | check "connect" false
  let (c3, _) := c3.egress t0
  let (c3, out) := c3.egress (t0 + Duration.ofMillis 2000)
  checkEq "timed out: rst" (out.toList.map fun p => (replyTcp (some p)).map (·.control)) [some .rst]
  checkEq "timed out" (closedBy c3 h) (some (some .timedOut))
  -- An orderly close in both directions records nothing.
  let .ok (srv, l) := server.listen tmpl 1 | check "listen" false
  let .ok (c4, h) := client.connect t0 (Socket.new 64 64) remote | check "connect" false
  let (c4, srv, now, _) := exchange c4 srv t0
  let (srv, some s) := srv.accept l | check "accept" false
  let (c4, srv, now, _) := exchange (c4.modifySocket h Socket.close) srv now 30
  let (c4, srv, now, _) := exchange c4 (srv.modifySocket s Socket.close) now 30
  let (c4, _) := c4.egress (now + closeDelay)
  checkEq "orderly: closed" ((c4.socket? h).map (·.state), (srv.socket? s).map (·.state))
    (some .closed, some .closed)
  checkEq "orderly: no reason" (closedBy c4 h, closedBy srv s) (some none, some none)

/-! ## Slot ids and reserved listeners -/

def ids : TestM Unit := do
  let remote : Endpoint := { addr := addr 192 168 1 2, port := 80 }
  let .ok (i, h1) := setup.connect t0 (Socket.new 64 64) remote | check "connect" false
  let .ok (i, h2) := i.connect t0 (Socket.new 64 64) remote | check "connect" false
  let some id1 := i.slotId? h1 | check "id" false
  let some id2 := i.slotId? h2 | check "id" false
  check "distinct ids" (id1 != id2)
  -- Dropping a slot and filling it again gives the same index a new id.
  let i := (i.modifySocket h1 Socket.abort).release h1
  let (i, _) := i.egress t0
  let .ok (i, h3) := i.connect t0 (Socket.new 64 64) remote | check "connect" false
  checkEq "index reused" h3.idx h1.idx
  check "new id" (i.slotId? h3 != some id1)
  check "stale id finds nothing" (isNone (i.slot? h1 id1))
  check "current id finds the slot" !(isNone (i.slot? h2 id2))
  -- A reserved listener accepts nothing until it listens.
  let me := addr 192 168 1 1
  let peer := addr 192 168 1 2
  let bound := { (Socket.new 64 64) with listenEndpoint := { port := 7 } }
  let (j, l) := setup.reserveListener bound
  let syn := { seg 4000 7 .syn 100 with maxSegSize := some 1460 }
  let (j, reply) := j.ingress t0 (tcpFrame peer me syn)
  checkEq "reserved: rst" ((replyTcp reply).map (·.control)) (some .rst)
  -- Reserving the same endpoint twice succeeds; listening on it twice does not.
  let (j, l2) := j.reserveListener bound
  let .ok j := j.startListening l 1 | check "start listening" false
  checkEq "second listen in use"
    (match j.startListening l2 1 with | .error e => some e | .ok _ => none) (some .addressInUse)
  checkEq "plain listen in use"
    (match (Socket.new 64 64).listen { port := 7 } with
      | .ok t => (match j.listen t 1 with | .error e => some e | .ok _ => none)
      | .error _ => none) (some .addressInUse)
  let (j, _) := j.ingress t0 (tcpFrame peer me syn)
  checkEq "listening: queued" ((j.listener? l).map (·.queue.size)) (some 1)
  let (_, out) := j.egress t0
  checkEq "listening: syn-ack" (out.toList.map fun p => (replyTcp (some p)).map (·.control))
    [some .syn]
  -- Without a port, it cannot listen.
  let (k, l3) := setup.reserveListener (Socket.new 64 64)
  checkEq "no port"
    (match k.startListening l3 1 with | .error e => some e | .ok _ => none) (some .unaddressable)

/-! ## Initial sequence numbers -/

def isn : TestM Unit := do
  -- SipHash-2-4's reference vectors: key 00..0f, messages 00..(n-1).
  let msg (n : Nat) := ByteArray.mk ((List.range n).map (·.toUInt8)).toArray
  checkEq "siphash vectors"
    ([0, 1, 7, 8, 12, 15].map fun n => sipHash24 0x0706050403020100 0x0f0e0d0c0b0a0908 (msg n))
    [0x726fdb47dd0e0e31, 0x74f839c593dc67fd, 0xab0200f58b01d137, 0x93f5f5799a932462,
     0x751e8fbc860ee5fb, 0xa129ca6149be45e5]
  -- RFC 6528: the clock ticks every 4 µs, and the hash differs per four-tuple and secret.
  let a : Endpoint := { addr := me, port := 80 }
  let b : Endpoint := { addr := peer, port := 4000 }
  let k := setup.isnSecret
  checkEq "clock" ((isnFor k ⟨400⟩ a b).diff (isnFor k t0 a b)) 100
  check "per tuple" (isnFor k t0 a b != isnFor k t0 a { b with port := 4001 })
  check "per direction" (isnFor k t0 a b != isnFor k t0 b a)
  check "per secret" (isnFor k t0 a b != isnFor { k with k0 := 0 } t0 a b)

def suite : TestM Unit := do
  ported
  isn
  ip
  tcp
  changes
  connecting
  twoInterfaces
  offLoopback
  egressPasses
  readyTimers
  connectionIndex
  closeReasons
  ids

end Smollet.Tests.Interface
