import Tests.Wire

def main : IO UInt32 :=
  Smollet.Tests.run [("ipv4", Smollet.Tests.Wire.ipv4), ("tcp", Smollet.Tests.Wire.tcp),
    ("seq", Smollet.Tests.Wire.seq)]
