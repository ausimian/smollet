import Tests.Harness
import Tests.Vectors

/-!
# The ring buffer against the vectors

Each successful `send_slice`, `recv`, `recv_slice` and `peek_slice` in the
vectors is one ring-buffer operation in smoltcp 0.14.0 (`send_impl` and
`recv_impl` wrap it with bookkeeping that does not touch the buffer). So
before the socket exists, the vectors can check `RingBuffer` against what
smoltcp's ring did: rebuild the buffer from the state recorded before the
call, apply the operation, and compare the result and the buffer's
`(capacity, read_at, data)` after it.

| Call | Operation |
| --- | --- |
| `send_slice` | `enqueueSlice` on `tx_buffer` |
| `recv` | `offered`, then `dequeueMany` of the bytes taken, on `rx_buffer` |
| `recv_slice` | `dequeueSlice` on `rx_buffer` |
| `peek_slice` | `readAllocated 0`, leaving `rx_buffer` as it was |

The calls of both feature sets' vectors are checked.
-/

namespace Smollet.Tests.RingVectors

open Lean (Json)
open Smollet.Storage
open Smollet.Tests.Vectors

def decodeRing (j : Json) : Except String RingBuffer := do
  pure (RingBuffer.ofParts (← natF j "capacity") (← natF j "read_at")
    (← decodeHex (← strF j "data")))

def encodeRing (b : RingBuffer) : Json :=
  Json.mkObj [("capacity", b.capacity), ("read_at", b.readAt), ("data", encodeHex b.contents)]

/-- Check one call: `none` if it is not one of the four or did not succeed. -/
def checkCall (name : String) (args result : Json) (before after : State) :
    Except String (Option Unit) := do
  let some ok := (result.getObjVal? "ok").toOption | pure none
  let ring (s : State) (field : String) : Except String RingBuffer := withField s field decodeRing
  let expect (what : String) (actual expected : Json) : Except String Unit :=
    unless actual == expected do
      throw s!"{what}: expected {expected.compress}, got {actual.compress}"
  match name with
  | "send_slice" =>
    let (b, n) := (← ring before "tx_buffer").enqueueSlice (← decodeHex (← strF args "data"))
    expect "count" n ok
    expect "tx_buffer" (encodeRing b) (← field after "tx_buffer")
  | "recv" =>
    let b ← ring before "rx_buffer"
    expect "offered" b.offered.size (← field ok "offered")
    let (b, d) := b.dequeueMany (← natF args "len")
    expect "data" (encodeHex d) (← field ok "data")
    expect "rx_buffer" (encodeRing b) (← field after "rx_buffer")
  | "recv_slice" =>
    let (b, d) := (← ring before "rx_buffer").dequeueSlice (← natF args "len")
    expect "data" (encodeHex d) ok
    expect "rx_buffer" (encodeRing b) (← field after "rx_buffer")
  | "peek_slice" =>
    let b ← ring before "rx_buffer"
    expect "data" (encodeHex (b.readAllocated 0 (← natF args "len"))) ok
    expect "rx_buffer" (encodeRing b) (← field after "rx_buffer")
  | _ => return none
  return some ()

/-- Check every such call in a socket, returning how many there were. -/
def checkSocket (s : Socket) : Except String Nat := do
  let mut state := s.initial
  let mut checked := 0
  for h : i in [0:s.steps.size] do
    let step := s.steps[i]
    let after := state.mergeObj step.state
    if let .call _ name args result := step.action then
      match checkCall name args result state after with
      | .ok (some ()) => checked := checked + 1
      | .ok none => pure ()
      | .error e => throw s!"step {i} ({name}): {e}"
    state := after
  return checked

/-- Check one feature set's vectors. -/
def checkSet (set : FeatureSet) : TestM Unit := do
  let mut total := 0
  for e in (← loadIndex set).tests.filter (·.vector) do
    let v ← loadVector set e.test
    for s in v.sockets do
      match checkSocket s with
      | .ok n => total := total + n
      | .error err =>
        check s!"{set.name}: {e.test}#{s.index}: ring buffer matches smoltcp's" false err
  check s!"{set.name}: ring buffer calls checked against the vectors" (total > 100)
    s!"only {total}"
  check s!"{set.name}: {total} ring buffer calls match smoltcp's" true

def suite : TestM Unit := do
  for set in featureSets do checkSet set

end Smollet.Tests.RingVectors
