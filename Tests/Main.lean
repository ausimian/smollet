import Tests.Wire
import Tests.Addr
import Tests.Storage
import Tests.Congestion
import Tests.Replay
import Tests.RingVectors
import Tests.Engine
import Tests.Invariants
import Tests.Interface
import Tests.InterfaceIPv6
import Tests.Stack
import Tests.Socket
import Tests.Spec
import Tests.Refinement
import Tests.Random

open Smollet.Tests in
def main : IO UInt32 :=
  run [("ipv4", Wire.ipv4), ("ipv6", Wire.ipv6), ("icmpv4", Wire.icmpv4),
    ("icmpv6", Wire.icmpv6), ("ipv6 extension headers", Wire.ipv6Ext), ("ipv6 options", Wire.ipv6Option),
    ("ipv6 hop-by-hop", Wire.ipv6HopByHop), ("tcp", Wire.tcp), ("seq", Wire.seq),
    ("address families", Addr.suite),
    ("ring buffer", Storage.ringBuffer), ("assembler", Storage.assembler),
    ("ring buffer vs vectors", RingVectors.suite),
    ("rtt estimator", Congestion.rtt), ("timer", Congestion.timer), ("reno", Congestion.reno),
    ("vectors", Replay.suite), ("engine", Engine.suite),
    ("invariants", Invariants.suite), ("interface", Interface.suite),
    ("interface over ipv6", InterfaceIPv6.suite),
    ("stack", Stack.suite), ("socket api", Socket.suite), ("rfc 9293 spec", Spec.suite),
    ("refinement", Refinement.suite), ("random traces", Random.suite)]
