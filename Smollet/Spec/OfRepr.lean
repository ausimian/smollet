import Smollet.Spec.Rfc9293
import Smollet.Wire.TCP

/-!
# Segments from the wire

The spec (`Smollet.Spec.Rfc9293`) reads segments as RFC 9293 §3.10 does,
and imports nothing of the wire format. This bridge gives the spec's view
of a `TcpRepr`, for the labelled engine steps of M4's later slices
(ADR 0017).
-/

namespace Smollet.Spec

open Smollet.Wire
open Std.Net (IPAddr)

/-- The spec's view of a segment:

- `TcpRepr` carries at most one of SYN, FIN and RST, so a segment from it
  does too.
- PSH is dropped: the spec ignores it.
- The timestamp, SACK-permitted and SACK options are dropped: the spec
  checks none of them.
- `TcpRepr` has no URG and no urgent pointer (ADR 0018), and nor has the
  spec. -/
def Seg.ofRepr (r : TcpRepr) : Seg where
  seq := r.seqNumber
  ack := r.ackNumber
  syn := r.control == .syn
  fin := r.control == .fin
  rst := r.control == .rst
  wnd := r.windowLen
  mss := r.maxSegSize
  wscale := r.windowScale
  text := r.payload.toList

/-- A segment `r` from `src` to `dst`, the ports `r`'s. -/
def Packet.ofRepr (src dst : IPAddr) (r : TcpRepr) : Packet :=
  { src := { addr := src, port := r.srcPort }, dst := { addr := dst, port := r.dstPort },
    seg := .ofRepr r }

end Smollet.Spec
