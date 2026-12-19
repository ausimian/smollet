import Tests.Wire
import Tests.Storage
import Tests.Congestion
import Tests.Replay

open Smollet.Tests in
def main : IO UInt32 :=
  run [("ipv4", Wire.ipv4), ("tcp", Wire.tcp), ("seq", Wire.seq),
    ("ring buffer", Storage.ringBuffer), ("assembler", Storage.assembler),
    ("rtt estimator", Congestion.rtt), ("timer", Congestion.timer), ("reno", Congestion.reno),
    ("vectors", Replay.suite)]
