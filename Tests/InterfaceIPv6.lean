import Smollet
import Tests.Harness
import Tests.Interface

/-!
# The interface over IPv6

smoltcp 0.14.0's IPv6 interface tests that run on `medium-ip`, ported from
`iface/interface/tests/ipv6.rs`, with `tcp_not_accepted` from
`iface/interface/tests/mod.rs`. Then smollet's own checks: the
solicited-node groups it takes, where it departs from smoltcp (#48); the
ICMPv6 errors it sends, where it departs from smoltcp to follow RFC 4443
and RFC 8200 (#50), which changes some of the ported tests' expectations;
smoltcp's quirks (`Interface.processIpv6` and the functions it calls);
the error replies' size; `::1`, which only a loopback link carries,
where smollet departs from smoltcp to follow RFC 4291 (#59, #60, #71; ADR
0015), with an interface that has no IPv6 address; and TCP over IPv6.

Each ported test runs on `Interface.setup`, smoltcp's `setup` for an IP
medium with both families: 192.168.1.1/24, 127.0.0.1/8, fe80::1/64, ::1/128
and fdbe::1/64. The byte fixtures are smoltcp's, checksums included.

## Left out

- `any_ip`, all but its first half: smollet has no routing table and no
  `any_ip` (ADR 0001). Its packet's parse, and its drop with no route, are
  ported.
- `ndisc_neighbor_advertisement_ethernet`,
  `ndisc_neighbor_advertisement_ethernet_multicast_addr`,
  `ndisc_neighbor_advertisement_ieee802154` and
  `test_handle_valid_ndisc_request`: Ethernet or 802.15.4 only. On an IP
  medium smoltcp ignores neighbour discovery, which the checks below pin.
- `test_router_advertisement`: `proto-ipv6-slaac`, and Ethernet.
- `test_icmp_reply_size`: `socket-udp`. The cap it checks, an error that
  fits IPv6's minimum MTU, is checked below with an unknown next header in
  place of UDP to a closed port.
- `test_join_ipv6_multicast_group`: joining groups, which smollet does not
  do: without `multicast` smoltcp joins none, and has only `ff02::1` and
  `has_solicited_node`.
- `test_handle_valid_multicast_query` and
  `test_solicited_node_multicast_autojoin`: `multicast`, and Ethernet.
- `get_source_address`, `get_source_address_only_link_local` and
  `get_source_address_empty_interface`: ported in `Tests/Addr.lean`.
- From `tests/mod.rs`: `test_new_panic` (Ethernet and a hardware address)
  and `test_handle_udp_broadcast` (`socket-udp`). `tcp_listen_drops_unspecified_src`
  is in `Tests/Interface.lean`.
-/

namespace Smollet.Tests.InterfaceIPv6

open Smollet Smollet.Wire Smollet.TCP
open Smollet.Tests.Interface (setup t0 ba seg replyTcp isNone exchange)
open Std.Net (IPAddr IPv6Addr)

instance : Repr IPv6Addr := ⟨fun a _ => toString (IPAddr.v6 a)⟩

def v6 (a b c d e f g h : UInt16) : IPv6Addr := IPv6Addr.ofParts a b c d e f g h

def me : IPv6Addr := v6 0xfdbe 0 0 0 0 0 0 1
def peer : IPv6Addr := v6 0xfdbe 0 0 0 0 0 0 2
def ll1 : IPv6Addr := v6 0xfe80 0 0 0 0 0 0 1
def ll2 : IPv6Addr := v6 0xfe80 0 0 0 0 0 0 2
def unspecified : IPv6Addr := v6 0 0 0 0 0 0 0 0

/-- An IPv6 packet's bytes. -/
def frame (src dst : IPv6Addr) (nextHeader : IpProtocol) (payload : ByteArray) : ByteArray :=
  Ipv6Repr.emit { src, dst, nextHeader, payloadLen := payload.size, hopLimit := 64 } payload

/-- Whether `e` is `.ok a`. -/
def okIs {ε α : Type} [BEq α] (e : Except ε α) (a : α) : Bool :=
  match e with
  | .ok x => x == a
  | .error _ => false

/-- What the five-address interface answers. -/
def answer (b : ByteArray) : Option IpPacket := (setup.ingress t0 b).2

/-- An ICMPv6 message's bytes from `src` to `dst`, with a fresh checksum:
for messages smollet does not build, such as neighbour discovery. -/
def icmpRaw (src dst : IPv6Addr) (l : List UInt8) : ByteArray :=
  let z := (l.set 2 0).set 3 0
  let c := ~~~ Checksum.combine [pseudoHeader (.v6 src) (.v6 dst) .icmpv6 z.length,
    Checksum.data (ba z)]
  ba ((z.set 2 (hi8 c)).set 3 (lo8 c))

/-- An echo request from `src` to `dst`, in an IPv6 packet. -/
def echo (src dst : IPv6Addr) (data : List UInt8 := [1, 2, 3]) : ByteArray :=
  frame src dst .icmpv6 ((Icmpv6Repr.echoRequest 7 9 (ba data)).emit src dst)

/-- The reply from `src` to `dst` that `echo dst src` draws. -/
def echoReply (src dst : IPv6Addr) (data : List UInt8 := [1, 2, 3]) : Option IpPacket :=
  some (IpPacket.icmpv6 src dst (.echoReply 7 9 (ba data)))

/-- The parameter problem in a reply, as its header, reason, pointer, quoted
header and quote. -/
def paramProblem? : Option IpPacket → Option (Ipv6Repr × UInt8 × UInt32 × Ipv6Repr × List UInt8)
  | some (.ipv6 h (.icmpv6 (.paramProblem reason pointer q d))) => some (h, reason, pointer, q, d.bytes)
  | _ => none

/-! ## smoltcp's interface tests -/

/-- "Lorem Ipsum" in an echo request from fdbe::2 to fdbe::1, after a
hop-by-hop header: smoltcp's fixture. -/
def loremEcho : List UInt8 :=
  [0x80, 0x0, 0x2c, 0x88, 0x0, 0x2a, 0x1, 0xa4, 0x4c, 0x6f, 0x72, 0x65, 0x6d, 0x20, 0x49, 0x70,
   0x73, 0x75, 0x6d]

def header (len : UInt8) (nh : UInt8) (dst : List UInt8) : List UInt8 :=
  [0x60, 0x0, 0x0, 0x0, 0x0, len, nh, 0x40, 0xfd, 0xbe, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
   0x0, 0x0, 0x0, 0x0, 0x0, 0x2] ++ dst

def dstMe : List UInt8 := [0xfd, 0xbe, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1]
def dstAllNodes : List UInt8 := [0xff, 0x02, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1]

/-- smoltcp's hop-by-hop fixtures: a PadN, an option of type `t`, a PadN,
then `loremEcho`. -/
def hbhFixture (t : UInt8) (dst : List UInt8) : List UInt8 :=
  header 0x1b 0x0 dst ++ [0x3a, 0x0, 0x1, 0x0, t, 0x0, 0x1, 0x0] ++ loremEcho

def lorem : List UInt8 := [0x4c, 0x6f, 0x72, 0x65, 0x6d, 0x20, 0x49, 0x70, 0x73, 0x75, 0x6d]

def ported : TestM Unit := do
  -- any_ip, first half: an empty echo request to fdbe::3, not the interface's
  let anyIp := header 0x8 0x3a [0xfd, 0xbe, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x3] ++ [0x80, 0x0, 0x84, 0x3a, 0x0, 0x0, 0x0, 0x0]
  let fdbe3 := v6 0xfdbe 0 0 0 0 0 0 3
  check "any_ip: parse" (match Ipv6Repr.parse (ba anyIp) with
    | .ok (h, p) => h == { src := peer, dst := fdbe3, hopLimit := 64, nextHeader := .icmpv6, payloadLen := 8 }
        && okIs (Icmpv6Repr.parse h.src h.dst p) (.echoRequest 0 0 .empty)
    | .error _ => false)
  check "any_ip: not for us, no route" (isNone (answer (ba anyIp)))
  -- multicast_source_address
  check "multicast source address" (isNone (answer (ba ([0x60, 0x0, 0x0, 0x0, 0x0, 0x0, 0xc, 0x40, 0xff,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1] ++ dstMe))))
  -- hop_by_hop_skip_with_icmp: a PadN and an option of type 0x0f, skipped
  check "hop-by-hop skip with icmp" (answer (ba (hbhFixture 0x0f dstMe)) ==
    some (IpPacket.icmpv6 me peer (.echoReply 42 420 (ba lorem))))
  checkEq "hop-by-hop skip with icmp: payload length"
    ((answer (ba (hbhFixture 0x0f dstMe))).map IpPacket.bufferLen) (some (40 + 19))
  -- hop_by_hop_discard_with_icmp: type 0x40, discarded
  check "hop-by-hop discard with icmp" (isNone (answer (ba (hbhFixture 0x40 dstMe))))
  -- hop_by_hop_discard_param_problem: type 0xc0, then 0x40 and a PadN; the
  -- first decides, discarding with a parameter problem. It points at the
  -- option's type, byte 42, where smoltcp points at 40 (#50).
  let quoted (t : UInt8) := [0x3a, 0x0, t, 0x0, 0x40, 0x0, 0x1, 0x0] ++ loremEcho
  let pp (t : UInt8) (dst : IPv6Addr) : Option IpPacket :=
    some (IpPacket.icmpv6 me peer (.paramProblem Icmpv6ParamProblem.unrecognizedOption 42
      { src := peer, dst, nextHeader := .hopByHop, payloadLen := 27, hopLimit := 64 } (ba (quoted t))))
  let got := answer (ba (header 0x1b 0x0 dstMe ++ quoted 0xC0))
  check "hop-by-hop discard param problem" (got == pp 0xC0 me)
  checkEq "hop-by-hop discard param problem: payload length"
    ((paramProblem? got).map (·.1.payloadLen)) (some 75)
  -- hop_by_hop_discard_with_multicast: type 0x80 answers even a multicast destination
  let got := answer (ba (header 0x1b 0x0 dstAllNodes ++ quoted 0x80))
  check "hop-by-hop discard with multicast" (got == pp 0x80 (v6 0xff02 0 0 0 0 0 0 1))
  -- imcp_empty_echo_request
  let empty := header 0x8 0x3a dstMe ++ [0x80, 0x0, 0x84, 0x3c, 0x0, 0x0, 0x0, 0x0]
  check "empty echo request: parse" (match Ipv6Repr.parse (ba empty) with
    | .ok (h, p) => okIs (Icmpv6Repr.parse h.src h.dst p) (.echoRequest 0 0 .empty)
    | .error _ => false)
  check "empty echo request" (answer (ba empty) == some (IpPacket.icmpv6 me peer (.echoReply 0 0 .empty)))
  -- icmp_echo_request
  let req := header 0x13 0x3a dstMe ++ loremEcho
  check "echo request" (answer (ba req) == some (IpPacket.icmpv6 me peer (.echoReply 42 420 (ba lorem))))
  -- icmp_echo_reply_as_input
  let rep := header 0x13 0x3a dstMe ++ [0x81, 0x0, 0x2d, 0x56, 0x0, 0x0, 0x0, 0x0] ++ lorem
  check "echo reply as input: parse" (match Ipv6Repr.parse (ba rep) with
    | .ok (h, p) => okIs (Icmpv6Repr.parse h.src h.dst p) (.echoReply 0 0 (ba lorem))
    | .error _ => false)
  check "echo reply as input" (isNone (answer (ba rep)))
  -- unknown_proto_with_multicast_dst_address and unknown_proto: next header
  -- 0x0c draws a parameter problem pointing at the IPv6 header's next header,
  -- byte 6, but none for a multicast destination. smoltcp answers both, and
  -- points at 40 (#50).
  let unknownPP (dst : IPv6Addr) : Option IpPacket :=
    some (IpPacket.icmpv6 me peer (.paramProblem Icmpv6ParamProblem.unrecognizedNxtHdr 6
      { src := peer, dst, nextHeader := ⟨0x0c⟩, payloadLen := 0, hopLimit := 64 } .empty))
  check "unknown proto with multicast dst" (isNone (answer (ba (header 0x0 0xc dstAllNodes))))
  let got := answer (ba (header 0x0 0xc dstMe))
  check "unknown proto" (got == unknownPP me)
  checkEq "unknown proto: payload length" ((paramProblem? got).map (·.1.payloadLen)) (some 48)
  -- test_solicited_node_addrs
  let more : Interface := { setup with addresses :=
    [{ address := .v6 (v6 0xfe80 0 0 0 1 2 0 2), prefixLen := 64 },
     { address := .v6 (v6 0xfe80 0 0 0 3 4 0 0xffff), prefixLen := 64 }] ++ setup.addresses }
  checkEq "solicited node addresses"
    ([v6 0xff02 0 0 0 0 1 0xff00 0x0002, v6 0xff02 0 0 0 0 1 0xff00 0xffff,
      v6 0xff02 0 0 0 0 1 0xff00 0x0003].map more.hasSolicitedNode)
    [true, true, false]
  -- tcp_not_accepted (tests/mod.rs): a SYN to a closed port from fe80::2 draws an RST
  let syn := { seg 4242 4243 .syn (0 - 10001) with windowLen := 256 }
  let rst : TcpRepr := { seg 4243 4242 .rst 0 (some (0 - 10000)) with windowLen := 0 }
  let expected := some (IpPacket.ipv6
    { src := ll1, dst := ll2, nextHeader := .tcp, payloadLen := 20, hopLimit := 64 } (.tcp rst))
  check "tcp not accepted" ((setup.processTcp t0 (.v6 ll2) (.v6 ll1) (syn.emit (.v6 ll2) (.v6 ll1))).2 ==
    expected)
  check "tcp not accepted, through ingress"
    (answer (frame ll2 ll1 .tcp (syn.emit (.v6 ll2) (.v6 ll1))) == expected)
  check "tcp not accepted: unspecified destination"
    (isNone (setup.processTcp t0 (.v6 ll2) (.v6 unspecified) (syn.emit (.v6 ll2) (.v6 unspecified))).2)

/-! ## Solicited-node groups

The interface takes a destination for one of its solicited-node groups
only if it is that group, as RFC 4291 §2.7.1 forms it from the address's
low-order 24 bits (#48). smoltcp 0.14.0 compares the last 16 bits alone,
so with `fe80::1` it takes every destination ending in `:1`, unicast
included, and answers from it. -/

def solicitedNodes : TestM Unit := do
  let foreign := v6 0x2001 0xdb8 0 0 0 0 0 1
  check "solicited node: echo to another host's unicast address" (isNone (answer (echo peer foreign)))
  let syn := { seg 4242 4243 .syn (0 - 10001) with windowLen := 256 }
  check "solicited node: SYN to another host's unicast address"
    (isNone (answer (frame peer foreign .tcp (syn.emit (.v6 peer) (.v6 foreign)))))
  check "solicited node: unknown next header to another host's unicast address"
    (isNone (answer (frame peer foreign ⟨0x0c⟩ .empty)))
  check "solicited node: wrong prefix" (!setup.hasSolicitedNode (v6 0xff02 0 0 0 0 2 0xff00 1))
  check "solicited node: wrong third-last byte"
    (!setup.hasSolicitedNode (v6 0xff02 0 0 0 0 1 0xffaa 1))
  check "solicited node: echo to a wrong third-last byte"
    (isNone (answer (echo peer (v6 0xff02 0 0 0 0 1 0xffaa 1))))
  -- All 24 bits count, and the high byte of the seventh segment does not.
  let wide : Interface := { setup with addresses :=
    [{ address := .v6 (v6 0x2001 0xdb8 0 0 0 0 0x12ab 0xcdef), prefixLen := 64 }] ++ setup.addresses }
  checkEq "solicited node: low 24 bits"
    ([v6 0xff02 0 0 0 0 1 0xffab 0xcdef, v6 0xff02 0 0 0 0 1 0xff12 0xcdef,
      v6 0xff02 0 0 0 0 1 0xffac 0xcdef].map wide.hasSolicitedNode)
    [true, false, false]
  check "solicited node: echo to a 24-bit group"
    ((wide.ingress t0 (echo peer (v6 0xff02 0 0 0 0 1 0xffab 0xcdef))).2 == echoReply me peer)
  -- `::1` has none, as in smoltcp.
  check "solicited node: not ::1" (!({ setup with addresses :=
    [{ address := .v6 ipv6Loopback, prefixLen := 128 }] } : Interface).hasSolicitedNode
      (v6 0xff02 0 0 0 0 1 0xff00 1))

/-! ## ICMPv6 errors

Where smollet's ICMPv6 errors depart from smoltcp's, to follow RFC 4443
and RFC 8200 (#50). smoltcp 0.14.0 points every parameter problem at byte
40, leaves a hop-by-hop header out of the quote when an unrecognised next
header follows it, answers an unrecognised next header sent to a multicast
group, and answers from the packet's destination whenever it is unicast,
another host's included. -/

def icmpv6Errors : TestM Unit := do
  let allNodes := v6 0xff02 0 0 0 0 0 0 1
  let fdbe3 := v6 0xfdbe 0 0 0 0 0 0 3
  let ll3 := v6 0xfe80 0 0 0 0 0 0 3
  let echoBytes (src dst : IPv6Addr) := ((Icmpv6Repr.echoRequest 7 9 (ba [1, 2, 3])).emit src dst).bytes
  let summary (p : Option IpPacket) := (paramProblem? p).map fun (h, reason, pointer, _, _) =>
    (h.src, h.dst, reason, pointer)
  -- RFC 8200 §4.2: a parameter problem points at the unrecognised option's
  -- type. Here it follows a PadN of 2, a router alert and a Pad1: byte
  -- 40 + 2 + 4 + 4 + 1.
  let opts := [1, 2, 0, 0, 5, 2, 0, 0, 0, 0x80, 1, 0xaa, 1, 0]
  let got := answer (frame peer me .hopByHop (ba ([0x3a, 1] ++ opts ++ echoBytes peer me)))
  checkEq "option pointer after padding and a router alert" (summary got)
    (some (me, peer, Icmpv6ParamProblem.unrecognizedOption, 51))
  checkEq "option pointer, first option" (summary (answer (frame peer me .hopByHop
    (ba ([0x3a, 0, 0xc0, 0, 1, 2, 0, 0] ++ echoBytes peer me)))))
    (some (me, peer, Icmpv6ParamProblem.unrecognizedOption, 42))
  -- RFC 8200 §4: an unrecognised next header's parameter problem points at
  -- the field that named it: byte 6 of the IPv6 header, or byte 40, the
  -- hop-by-hop header's next header.
  let udp := [0, 1, 0, 2, 0, 8, 0, 0]
  checkEq "next header pointer, IPv6 header" (summary (answer (frame peer me .udp (ba udp))))
    (some (me, peer, Icmpv6ParamProblem.unrecognizedNxtHdr, 6))
  -- RFC 4443 §3.4: it quotes the invoking packet from its start, the
  -- hop-by-hop header included, here one of 16 bytes.
  let hbh16 := [17, 1, 1, 12] ++ List.replicate 12 0
  match paramProblem? (answer (frame peer me .hopByHop (ba (hbh16 ++ udp)))) with
  | some (h, reason, pointer, q, d) =>
    checkEq "hop-by-hop then udp" (h.src, h.payloadLen, reason, pointer, q.nextHeader, q.payloadLen, d)
      (me, 8 + 40 + 24, Icmpv6ParamProblem.unrecognizedNxtHdr, 40, .hopByHop, 24, hbh16 ++ udp)
  | none => check "hop-by-hop then udp" false
  -- Next header 0 after a hop-by-hop header is unrecognised there too.
  checkEq "hop-by-hop then hop-by-hop" (summary (answer (frame peer me .hopByHop
    (ba ([0, 0, 1, 4, 0, 0, 0, 0] ++ udp)))))
    (some (me, peer, Icmpv6ParamProblem.unrecognizedNxtHdr, 40))
  -- A long quote is cut to fit 1280 bytes; the pointer still counts from
  -- the start of the packet.
  match paramProblem? (answer (frame peer me .hopByHop (ba (hbh16 ++ List.replicate 1300 7)))) with
  | some (h, _, pointer, q, d) =>
    checkEq "hop-by-hop then a long payload" (pointer, d.length, h.payloadLen, q.payloadLen, d.take 16)
      (40, 1192, 1240, 1316, hbh16)
  | none => check "hop-by-hop then a long payload" false
  -- RFC 4443 §2.4 (e.3): no error for a packet to a multicast group, but
  -- for an option whose type's high bits are 10.
  check "udp to all nodes" (isNone (answer (frame peer allNodes .udp (ba udp))))
  check "unknown next header to a solicited-node group"
    (isNone (answer (frame peer (v6 0xff02 0 0 0 0 1 0xff00 1) ⟨0x0c⟩ .empty)))
  check "hop-by-hop skipped, then udp to all nodes"
    (isNone (answer (frame peer allNodes .hopByHop (ba ([17, 0, 1, 4, 0, 0, 0, 0] ++ udp)))))
  checkEq "hop-by-hop 0x80 to all nodes" (summary (answer (frame peer allNodes .hopByHop
    (ba ([0x3a, 0, 0x80, 0, 1, 2, 0, 0] ++ echoBytes peer allNodes)))))
    (some (me, peer, Icmpv6ParamProblem.unrecognizedOption, 42))
  check "hop-by-hop 0xc0 to all nodes" (isNone (answer (frame peer allNodes .hopByHop
    (ba ([0x3a, 0, 0xc0, 0, 1, 2, 0, 0] ++ echoBytes peer allNodes)))))
  check "echo to all nodes still answered" (answer (echo peer allNodes) == echoReply me peer)
  -- RFC 4443 §2.2: an error for another host's packet comes from one of the
  -- interface's own addresses, chosen as for any packet to its source,
  -- never from that host's address.
  checkEq "hop-by-hop error for another host" (summary (answer (frame peer fdbe3 .hopByHop
    (ba ([0x3a, 0, 0xc0, 0, 1, 2, 0, 0] ++ echoBytes peer fdbe3)))))
    (some (me, peer, Icmpv6ParamProblem.unrecognizedOption, 42))
  checkEq "hop-by-hop error for another link-local host" (summary (answer (frame ll2 ll3 .hopByHop
    (ba ([0x3a, 0, 0x80, 0, 1, 2, 0, 0] ++ echoBytes ll2 ll3)))))
    (some (ll1, ll2, Icmpv6ParamProblem.unrecognizedOption, 42))
  -- Replies to the interface's own addresses still come from them (for
  -- ::1, see `loopback`).
  checkEq "unknown next header to fe80::1" (summary (answer (frame ll2 ll1 ⟨0x0c⟩ .empty)))
    (some (ll1, ll2, Icmpv6ParamProblem.unrecognizedNxtHdr, 6))

/-! ## smoltcp's quirks -/

def quirks : TestM Unit := do
  let allNodes := v6 0xff02 0 0 0 0 0 0 1
  let fdbe3 := v6 0xfdbe 0 0 0 0 0 0 3
  -- Destinations: ours, ff02::1 and a solicited-node group are answered (::1
  -- only over a loopback link; see `loopback`); an echo to a multicast group
  -- comes from the address chosen for the source.
  check "echo to fe80::1" (answer (echo ll2 ll1) == echoReply ll1 ll2)
  check "echo to all nodes" (answer (echo peer allNodes) == echoReply me peer)
  check "echo to all nodes from fe80::2" (answer (echo ll2 allNodes) == echoReply ll1 ll2)
  check "echo to a solicited-node group"
    (answer (echo peer (v6 0xff02 0 0 0 0 1 0xff00 1)) == echoReply me peer)
  check "echo not for us" (isNone (answer (echo peer fdbe3)))
  check "echo to all routers" (isNone (answer (echo peer (v6 0xff02 0 0 0 0 0 0 2))))
  -- A source that is not unicast is dropped.
  check "unspecified source" (isNone (answer (echo unspecified me)))
  check "multicast source" (isNone (answer (echo allNodes me)))
  -- The hop-by-hop header is processed before the destination is checked:
  -- a packet for another host draws a parameter problem (from the
  -- interface's own address since #50; see `icmpv6Errors`).
  let hbh (opts : List UInt8) (rest : List UInt8) (nh : UInt8 := 0x3a) := ba ([nh, 0x0] ++ opts ++ rest)
  let echoBytes (dst : IPv6Addr) := ((Icmpv6Repr.echoRequest 7 9 (ba [1, 2, 3])).emit peer dst).bytes
  check "hop-by-hop before destination"
    ((paramProblem? (answer (frame peer fdbe3 .hopByHop (hbh [0xc0, 0, 1, 2, 0, 0] (echoBytes fdbe3))))).isSome)
  -- A type whose bits say unicast only draws nothing for a multicast destination.
  check "hop-by-hop 0xc0 to multicast"
    (isNone (answer (frame peer allNodes .hopByHop (hbh [0xc0, 0, 1, 2, 0, 0] (echoBytes allNodes)))))
  -- Only four options are looked at: an unknown fifth is never acted on.
  checkEq "hop-by-hop: a fourth option counts"
    ((paramProblem? (answer (frame peer me .hopByHop (hbh [0, 0, 0, 0x80, 0, 0] (echoBytes me))))).map
      (·.2.2.1)) (some 45)
  check "hop-by-hop: a fifth option does not"
    (answer (frame peer me .hopByHop (hbh [0, 0, 0, 0, 0x80, 0] (echoBytes me))) == echoReply me peer)
  -- A router alert is skipped; a malformed header or option drops the packet.
  check "hop-by-hop: router alert"
    (answer (frame peer me .hopByHop (hbh [5, 2, 0, 0, 1, 0] (echoBytes me))) == echoReply me peer)
  check "hop-by-hop: router alert of length 3"
    (isNone (answer (frame peer me .hopByHop (hbh [5, 3, 0, 0, 0, 0] (echoBytes me)))))
  check "hop-by-hop: shorter than 8 bytes" (isNone (answer (frame peer me .hopByHop (ba [0x3a, 0, 1, 0]))))
  check "hop-by-hop: longer than the packet"
    (isNone (answer (frame peer me .hopByHop (ba [0x3a, 1, 1, 4, 0, 0, 0, 0]))))
  check "hop-by-hop: an option past the header"
    (isNone (answer (frame peer me .hopByHop (hbh [1, 5, 0, 0, 0, 0] (echoBytes me)))))
  -- Without socket-udp, UDP draws a parameter problem, as do fragment, routing
  -- and other extension headers, ICMPv4 and no next header.
  let udp := [0, 1, 0, 2, 0, 8, 0, 0]
  checkEq "next headers answered"
    ([IpProtocol.udp, .ipv6Frag, .ipv6Route, .ipv6NoNxt, .icmp, ⟨60⟩, .hopByHop].map fun nh =>
      (paramProblem? (answer (frame peer me nh (ba udp)))).map (·.2.1))
    [some 1, some 1, some 1, some 1, some 1, some 1, none]
  -- An error quotes as much as fits IPv6's minimum MTU, 1280 bytes.
  let big := ba (List.replicate 1300 7)
  match answer (frame peer me ⟨0x0c⟩ big) with
  | some p@(.ipv6 h (.icmpv6 (.paramProblem _ _ q d))) =>
    checkEq "reply size" (d.size, h.payloadLen, p.bufferLen, q.payloadLen) (1192, 1240, 1280, 1300)
  | _ => check "reply size" false
  checkEq "reply over the mtu dropped"
    (isNone ({ setup with ipMtu := 1279 }.ingress t0 (frame peer me ⟨0x0c⟩ big)).2) true
  -- Neighbour discovery, MLD and other ICMPv6 messages are ignored.
  checkEq "icmpv6 ignored"
    ([[135, 0, 0, 0, 0, 0, 0, 0] ++ (ipv6Bytes me), [136, 0, 0, 0, 0x40, 0, 0, 0] ++ ipv6Bytes ll2,
      [133, 0, 0, 0, 0, 0, 0, 0], [134, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [130, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 16 0, [143, 0, 0, 0, 0, 0, 0, 0],
      [1, 4, 0, 0, 0, 0, 0, 0] ++ List.replicate 40 0, [200, 0, 0, 0, 0, 0, 0, 0]].map fun l =>
      isNone (answer (frame peer me .icmpv6 (icmpRaw peer me l))))
    (List.replicate 8 true)
  check "bad icmpv6 checksum" (isNone (answer ((echo peer me).set! 42 0)))
  -- The first four bits choose the family; IPv6 headers that fail to parse are dropped.
  let good := echo peer me
  check "version 5" (isNone (answer (good.set! 0 0x50)))
  check "truncated header" (isNone (answer (good.extract 0 39)))
  check "payload length past the packet" (isNone (answer (good.set! 5 0xff)))

/-! ## `::1`

RFC 4291 §2.5.3: "A packet received on an interface with a destination
address of loopback must be dropped", and `::1` "must not be used as the
source address in IPv6 packets that are sent outside of a single node".
An interface knows whether its link is a loopback link (ADR 0015). On any
other link it takes no packet from or to `::1` (#59, #71) and sends none
(#60), whatever its addresses. On a loopback link it takes a packet to
`::1` only if it holds `::1`, and then only from its own addresses. A
connection bound to `::1` reaches only `::1` and the interface's own
addresses (#80). smoltcp took a packet to `::1` whatever its source and the
interface's addresses, answered one from `::1`, to `::1`, and answered
from `::1` when it had no IPv6 address. -/

def loopback : TestM Unit := do
  let allNodes := v6 0xff02 0 0 0 0 0 0 1
  let fdbe3 := v6 0xfdbe 0 0 0 0 0 0 3
  let lo1 := ipv6Loopback
  let hbh80 (src dst : IPv6Addr) := frame src dst .hopByHop
    (ba ([0x3a, 0, 0x80, 0, 1, 2, 0, 0] ++ ((Icmpv6Repr.echoRequest 7 9 (ba [1, 2, 3])).emit src dst).bytes))
  let summary (p : Option IpPacket) := (paramProblem? p).map fun (h, reason, pointer, _, _) =>
    (h.src, h.dst, reason, pointer)
  let syn := seg 4000 80 .syn 100
  let synFrom (src dst : IPv6Addr) := frame src dst .tcp (syn.emit (.v6 src) (.v6 dst))
  let .ok tmpl := (Socket.new 1024 1024).listen { port := 80 } | check "listen" false
  -- `setup` holds ::1 but its link is not a loopback link, as smoltcp's test
  -- `setup` has it. A packet to ::1 is dropped, whatever its source and
  -- whatever follows the header (#59).
  for (name, src) in [("another host", peer), ("::1", lo1), ("fdbe::1", me)] do
    check s!"echo to ::1 from {name}" (isNone (answer (echo src lo1)))
    check s!"unknown next header to ::1 from {name}" (isNone (answer (frame src lo1 ⟨0x0c⟩ .empty)))
    check s!"hop-by-hop error to ::1 from {name}" (isNone (answer (hbh80 src lo1)))
    check s!"syn to ::1 from {name}, no listener: no rst" (isNone (answer (synFrom src lo1)))
  -- So is a packet from ::1, which smoltcp answered, to ::1 (#71).
  check "echo from ::1" (isNone (answer (echo lo1 me)))
  check "echo from ::1 to all nodes" (isNone (answer (echo lo1 allNodes)))
  check "unknown next header from ::1" (isNone (answer (frame lo1 me ⟨0x0c⟩ .empty)))
  check "hop-by-hop error from ::1 for another host" (isNone (answer (hbh80 lo1 fdbe3)))
  check "syn from ::1, no listener: no rst" (isNone (answer (synFrom lo1 me)))
  for (name, src, dst) in [("to ::1 from another host", peer, lo1), ("to ::1 from fdbe::1", me, lo1),
      ("from ::1", lo1, me), ("::1 to ::1", lo1, lo1)] do
    let .ok (i, l) := setup.listen tmpl 4 | check "listen" false
    let (i, reply) := i.ingress t0 (synFrom src dst)
    checkEq s!"syn {name}: not taken" (isNone reply, (i.listener? l).map (·.queue.size),
      (i.sockets.filter Option.isSome).size, (i.egress t0).2.size) (true, some 0, 0, 0)
  -- A connection to another host never chooses ::1 as its source (#72),
  -- even though `setup` holds it.
  let remote : Endpoint := { addr := .v6 (v6 0x2001 0xdb8 0 0 0 0 0 1), port := 80 }
  let .ok (i, h) := setup.connect t0 (Socket.new 64 64) remote | check "connect to another host" false
  checkEq "connect to another host: source" ((i.socket? h).bind (·.localEndpoint) |>.map (·.addr))
    (some (.v6 me))
  checkEq "connect to another host: syn" (i.egress t0).2.size 1
  -- A connection bound to ::1 reaches ::1 and the interface's own
  -- addresses alone (RFC 6724 §4, ADR 0016, #80); smoltcp sent from ::1 to
  -- any address. ::1 itself must be held, whatever the local address.
  let refused (i : Interface) (local_ remote : IPv6Addr) : Option Smollet.Error :=
    match i.connect t0 (Socket.new 64 64) { addr := .v6 remote, port := 80 }
        { addr := some (.v6 local_) } with
    | .error e => some e
    | .ok _ => none
  let noLo1 : Interface := { setup with addresses := setup.addresses.filter (·.address != .v6 lo1) }
  checkEq "bound to ::1"
    ([v6 0x2001 0xdb8 0 0 0 0 0 1, peer, ll2, lo1, me, ll1].map (refused setup lo1))
    [some .hostUnreachable, some .hostUnreachable, some .hostUnreachable, none, none, none]
  checkEq "bound to fdbe::1: to ::1" (refused setup me lo1, refused noLo1 me lo1)
    (none, some .unaddressable)
  let loop : Interface := { setup with loopbackLink := true }
  let .ok (i, _) := loop.connect t0 (Socket.new 64 64) { addr := .v6 me, port := 80 }
      { addr := some (.v6 lo1) } | check "loopback link: bound to ::1, connect to fdbe::1" false
  match (i.egress t0).2.toList with
  | [.ipv6 h (.tcp r)] =>
    checkEq "loopback link: bound to ::1: syn to fdbe::1" (h.src, h.dst, r.control) (lo1, me, .syn)
  | _ => check "loopback link: bound to ::1: syn to fdbe::1" false
  -- An unbound connection to ::1, which `setup` holds, starts, but its SYN
  -- does not leave a link that is not a loopback link.
  let .ok (i, _) := setup.connect t0 (Socket.new 64 64) { addr := .v6 lo1, port := 80 }
    | check "connect to ::1" false
  checkEq "connect to ::1: no syn" (i.egress t0).2.size 0
  -- On a loopback link, the same interface takes a packet to ::1 from its
  -- own addresses, and from no other.
  let loop : Interface := { setup with loopbackLink := true }
  let lans (b : ByteArray) := (loop.ingress t0 b).2
  check "loopback link: echo to ::1 from another host" (isNone (lans (echo peer lo1)))
  check "loopback link: unknown next header to ::1 from another host"
    (isNone (lans (frame peer lo1 ⟨0x0c⟩ .empty)))
  check "loopback link: hop-by-hop error to ::1 from another host" (isNone (lans (hbh80 peer lo1)))
  check "loopback link: echo ::1 to ::1" (lans (echo lo1 lo1) == echoReply lo1 lo1)
  check "loopback link: echo fdbe::1 to ::1" (lans (echo me lo1) == echoReply lo1 me)
  check "loopback link: echo ::1 to fdbe::1" (lans (echo lo1 me) == echoReply me lo1)
  checkEq "loopback link: unknown next header ::1 to ::1" (summary (lans (frame lo1 lo1 ⟨0x0c⟩ .empty)))
    (some (lo1, lo1, Icmpv6ParamProblem.unrecognizedNxtHdr, 6))
  checkEq "loopback link: hop-by-hop error ::1 to ::1" (summary (lans (hbh80 lo1 lo1)))
    (some (lo1, lo1, Icmpv6ParamProblem.unrecognizedOption, 42))
  for (name, i) in [("setup", setup), ("v4 only", { setup with addresses := setup.addresses.take 2 })] do
    let .ok (i, l) := ({ i with loopbackLink := true } : Interface).listen tmpl 4 | check "listen" false
    let (i, reply) := i.ingress t0 (synFrom peer lo1)
    checkEq s!"loopback link, {name}: syn to ::1 from another host" (isNone reply,
      (i.listener? l).map (·.queue.size), (i.sockets.filter Option.isSome).size) (true, some 0, 0)
  let .ok (i, l) := loop.listen tmpl 4 | check "listen" false
  let (i, reply) := i.ingress t0 (synFrom lo1 lo1)
  checkEq "loopback link: syn ::1 to ::1: queued" (isNone reply, (i.listener? l).map (·.queue.size))
    (true, some 1)
  let (_, out) := i.egress t0
  match out.toList with
  | [.ipv6 h (.tcp r)] =>
    checkEq "loopback link: syn ::1 to ::1: syn-ack" (h.src, h.dst, r.control) (lo1, lo1, .syn)
  | _ => check "loopback link: syn ::1 to ::1: syn-ack" false
  -- An interface that holds ::1 alone, a loopback stack's, answers itself on
  -- a loopback link, and nothing on any other.
  let lo : Interface := { setup with addresses := [{ address := .v6 lo1, prefixLen := 128 }] }
  let loLoop : Interface := { lo with loopbackLink := true }
  check "::1 alone: echo to ::1" ((loLoop.ingress t0 (echo lo1 lo1)).2 == echoReply lo1 lo1)
  check "::1 alone: echo to all nodes from ::1" ((loLoop.ingress t0 (echo lo1 allNodes)).2 ==
    echoReply lo1 lo1)
  check "::1 alone: echo to all nodes from another host" (isNone (loLoop.ingress t0 (echo peer allNodes)).2)
  check "::1 alone, not loopback: echo to ::1" (isNone (lo.ingress t0 (echo lo1 lo1)).2)
  check "::1 alone, not loopback: echo to all nodes from ::1" (isNone (lo.ingress t0 (echo lo1 allNodes)).2)
  -- An interface without ::1 drops a packet to ::1 even on a loopback link.
  let noLo : Interface := { setup with addresses := setup.addresses.filter (·.address != .v6 lo1),
                                       loopbackLink := true }
  check "without ::1: echo ::1 to ::1" (isNone (noLo.ingress t0 (echo lo1 lo1)).2)
  check "without ::1: echo fdbe::1 to ::1" (isNone (noLo.ingress t0 (echo me lo1)).2)
  check "without ::1: echo to fdbe::1 still answered" ((noLo.ingress t0 (echo peer me)).2 == echoReply me peer)
  -- An interface with IPv4 addresses alone: smoltcp with `proto-ipv6` and no
  -- IPv6 address. It takes packets for ff02::1 alone, and has no address to
  -- answer them from but ::1, so it answers none (#60), on either kind of
  -- link.
  for (kind, isLo) in [("", false), (", loopback link", true)] do
    let v4 : Interface := { setup with addresses := setup.addresses.take 2, loopbackLink := isLo }
    let ans (b : ByteArray) := (v4.ingress t0 b).2
    check s!"v4 only{kind}: echo to ::1" (isNone (ans (echo peer lo1)))
    check s!"v4 only{kind}: echo ::1 to ::1" (isNone (ans (echo lo1 lo1)))
    check s!"v4 only{kind}: echo to all nodes" (isNone (ans (echo peer allNodes)))
    check s!"v4 only{kind}: echo ::1 to all nodes" (isNone (ans (echo lo1 allNodes)))
    check s!"v4 only{kind}: echo to fdbe::1" (isNone (ans (echo peer me)))
    check s!"v4 only{kind}: no solicited-node group" (isNone (ans (echo peer (v6 0xff02 0 0 0 0 1 0xff00 1))))
    check s!"v4 only{kind}: unknown next header to ::1" (isNone (ans (frame peer lo1 ⟨0x0c⟩ .empty)))
    check s!"v4 only{kind}: unknown next header to all nodes" (isNone (ans (frame peer allNodes ⟨0x0c⟩ .empty)))
    check s!"v4 only{kind}: hop-by-hop error for all nodes" (isNone (ans (hbh80 peer allNodes)))
    check s!"v4 only{kind}: hop-by-hop error for another host" (isNone (ans (hbh80 peer fdbe3)))
    let .ok (i, l) := v4.listen tmpl 4 | check "listen" false
    let (i, reply) := i.ingress t0 (synFrom peer lo1)
    checkEq s!"v4 only{kind}: syn to ::1 from another host" (isNone reply,
      (i.listener? l).map (·.queue.size), (i.sockets.filter Option.isSome).size) (true, some 0, 0)

/-! ## TCP over IPv6 -/

def tcp : TestM Unit := do
  let syn := { seg 4000 80 .syn 100 with maxSegSize := some 1440 }
  -- A listener on any address accepts a SYN over IPv6; the SYN-ACK goes in an
  -- IPv6 packet with a hop limit of 64 and a flow label of 0.
  let .ok tmpl := (Socket.new 1024 1024).listen { port := 80 } | check "listen" false
  let .ok (i, l) := setup.listen tmpl 4 | check "listen" false
  let (i, reply) := i.ingress t0 (frame peer me .tcp (syn.emit (.v6 peer) (.v6 me)))
  check "syn: no immediate reply" (isNone reply)
  checkEq "syn: queued" ((i.listener? l).map (·.queue.size)) (some 1)
  let (i, out) := i.egress t0
  match out.toList with
  | [p@(.ipv6 h (.tcp r))] =>
    checkEq "syn-ack header" (h.src, h.dst, h.nextHeader, h.hopLimit, h.payloadLen)
      (me, peer, .tcp, 64, r.headerLen)
    checkEq "syn-ack" (r.control, r.ackNumber, r.maxSegSize) (.syn, some ⟨101⟩, some (1500 - 40 - 20))
    checkEq "syn-ack: version, traffic class and flow label" (p.emit.bytes.take 4) [0x60, 0, 0, 0]
    check "syn-ack parses" (match Ipv6Repr.parse p.emit with
      | .ok (h', payload) => h' == h && okIs (TcpRepr.parse (.v6 h.src) (.v6 h.dst) payload) r
      | .error _ => false)
  | _ => check "syn-ack" false
  -- The handshake completes over IPv6.
  let some r := out.toList.head? >>= (replyTcp ∘ some) | check "syn-ack" false
  let ack := seg 4000 80 .none 101 (some (r.seqNumber.val + 1))
  let (i, _) := i.ingress t0 (frame peer me .tcp (ack.emit (.v6 peer) (.v6 me)))
  let (i, c) := i.accept l
  match c with
  | some h =>
    checkEq "accepted" ((i.socket? h).map fun s => (s.state, s.remoteEndpoint.map (·.addr)))
      (some (State.established, some (IPAddr.v6 peer)))
  | none => check "accepted" false
  -- smoltcp checks neither address of a segment for being unicast: a listener
  -- on any address takes a SYN sent to ff02::1.
  let .ok (i, l) := setup.listen tmpl 4 | check "listen" false
  let allNodes := v6 0xff02 0 0 0 0 0 0 1
  let (i, _) := i.ingress t0 (frame peer allNodes .tcp (syn.emit (.v6 peer) (.v6 allNodes)))
  checkEq "syn to all nodes: queued" ((i.listener? l).map (·.queue.size)) (some 1)
  -- connect chooses an IPv6 source as smoltcp does, and the SYN goes out
  -- over IPv6; one too long for the MTU is dropped.
  let .ok (i, h) := setup.connect t0 (Socket.new 64 64) { addr := .v6 ll2, port := 80 }
    | check "connect" false
  checkEq "connect: source" ((i.socket? h).bind (·.localEndpoint) |>.map (·.addr)) (some (.v6 ll1))
  checkEq "connect: syn over IPv6" ((i.egress t0).2.toList.map fun
    | .ipv6 h _ => some (h.src, h.dst)
    | .ipv4 _ _ => none) [some (ll1, ll2)]
  let .ok (small, _) := ({ setup with ipMtu := 60 } : Interface).connect t0 (Socket.new 64 64)
    { addr := .v6 ll2, port := 80 } | check "connect" false
  checkEq "connect: over the mtu" (small.egress t0).2.size 0
  -- Two interfaces over IPv6: a connection, data, and a close.
  let client : Interface :=
    { setup with addresses := [{ address := .v6 (v6 0x2001 0xdb8 0 0 0 0 0 0x10), prefixLen := 64 }],
                 nextPort := 50000 }
  let server : Interface :=
    { setup with addresses := [{ address := .v6 (v6 0x2001 0xdb8 0 0 0 0 0 0x20), prefixLen := 64 }],
                 isnSecret := { k0 := 1, k1 := 2 } }
  let .ok tmpl := (Socket.new 4096 4096).listen { port := 7 } | check "listen" false
  let .ok (server, l) := server.listen tmpl 8 | check "listen" false
  let .ok (client, c) := client.connect t0 (Socket.new 4096 4096)
    { addr := .v6 (v6 0x2001 0xdb8 0 0 0 0 0 0x20), port := 7 } | check "connect" false
  let (client, server, now, bad) := exchange client server t0
  checkEq "two interfaces: invariants" bad []
  checkEq "two interfaces: client established" ((client.socket? c).map (·.state)) (some .established)
  let (server, s?) := server.accept l
  let some s := s? | check "two interfaces: accept" false
  let msg := ba (List.range 3000 |>.map (·.toUInt8))
  let client := client.modifySocket c fun sock => match sock.sendSlice msg with
    | .ok (sock, _) => sock
    | .error _ => sock
  let (client, server, now, bad) := exchange client server now
  checkEq "two interfaces: invariants after data" bad []
  checkEq "two interfaces: data arrives" ((server.socket? s).map fun sock => match sock.recvSlice 4096 with
    | .ok (_, d) => d.data
    | .error _ => #[]) (some msg.data)
  let client := client.modifySocket c Socket.close
  let (_, server, _, bad) := exchange client server now 30
  checkEq "two interfaces: invariants after close" bad []
  checkEq "two interfaces: server close-wait" ((server.socket? s).map (·.state)) (some .closeWait)

def suite : TestM Unit := do
  ported
  solicitedNodes
  icmpv6Errors
  quirks
  loopback
  tcp

end Smollet.Tests.InterfaceIPv6
