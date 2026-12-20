import Lean.Data.Json
import Smollet

/-!
# smoltcp test vectors

Decodes the TCP test vectors, which `oracle/generate.py` records from smoltcp
0.14.0's own socket tests, once for each feature set (`featureSets`): over
IPv4 in `Tests/vectors/tcp` and over IPv6 in `Tests/vectors/tcp-ipv6`.
`oracle/README.md` documents the format; this module is its reader.

Segments decode to `Smollet.Wire.TcpRepr`. Socket state stays JSON here, keyed
by smoltcp's field names; `Tests/Engine.lean` decodes it into the engine's.

`Lean.Data.Json` is not part of core or Std, so only the `Tests` library may
import it, never `Smollet`.
-/

namespace Smollet.Tests.Vectors

open Lean (Json)
open Smollet.Wire
open Std.Net (IPAddr IPv4Addr IPv6Addr)

/-! ## JSON helpers -/

def field (j : Json) (k : String) : Except String Json :=
  (j.getObjVal? k).mapError fun e => s!"{k}: {e}"

def withField {α : Type} (j : Json) (k : String) (f : Json → Except String α) :
    Except String α := do
  (f (← field j k)).mapError fun e => s!"{k}: {e}"

/-- A field that may be `null`. -/
def optField {α : Type} (j : Json) (k : String) (f : Json → Except String α) :
    Except String (Option α) :=
  withField j k fun v => if v.isNull then pure none else some <$> f v

def bounded (bits : Nat) (j : Json) : Except String Nat := do
  let n ← j.getNat?
  if n < 2 ^ bits then pure n else throw s!"{n} does not fit in {bits} bits"

def u8 (j : Json) : Except String UInt8 := UInt8.ofNat <$> bounded 8 j
def u16 (j : Json) : Except String UInt16 := UInt16.ofNat <$> bounded 16 j
def u32 (j : Json) : Except String UInt32 := UInt32.ofNat <$> bounded 32 j
def u64 (j : Json) : Except String UInt64 := UInt64.ofNat <$> bounded 64 j

def natF (j : Json) (k : String) : Except String Nat := withField j k Json.getNat?
def strF (j : Json) (k : String) : Except String String := withField j k Json.getStr?
def boolF (j : Json) (k : String) : Except String Bool := withField j k Json.getBool?
def arrF (j : Json) (k : String) : Except String (Array Json) := withField j k Json.getArr?

def hexDigit (c : Char) : Except String Nat :=
  if '0' ≤ c ∧ c ≤ '9' then pure (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then pure (c.toNat - 'a'.toNat + 10)
  else throw s!"not a lowercase hex digit: {c}"

/-- Lowercase hex, two digits a byte, as the recorder writes it. -/
def decodeHex (s : String) : Except String ByteArray := do
  let rec go : List Char → ByteArray → Except String ByteArray
    | [], acc => pure acc
    | [_], _ => throw "odd number of hex digits"
    | h :: l :: rest, acc => do
      go rest (acc.push (UInt8.ofNat ((← hexDigit h) * 16 + (← hexDigit l))))
  go s.toList ByteArray.empty

def encodeHex (b : ByteArray) : String :=
  let digit (n : Nat) : Char := "0123456789abcdef".toList.getD n '0'
  String.ofList (b.toList.flatMap fun x => [digit (x.toNat / 16), digit (x.toNat % 16)])

/-! ## Addresses

The vectors hold addresses as smoltcp prints them, through Rust's `Display`
for `core::net`'s addresses: IPv4 as a dotted quad, IPv6 as RFC 5952 says.
An endpoint is `address:port`, with no brackets around an IPv6 address
(`fe80::1:80`, and `:::0` for `::` port 0), and a CIDR `address/prefix`. -/

def renderIPv4 (a : IPv4Addr) : String :=
  ".".intercalate (a.octets.toList.map fun o => toString o.toNat)

/-- The longest run of zero segments, the first of the longest on a tie, as
`(start, length)`: Rust's `Ipv6Addr` `Display` finds it so. -/
def longestZeros (segments : List UInt16) : Nat × Nat := Id.run do
  let mut best := (0, 0)
  let mut current := (0, 0)
  for (x, i) in segments.zipIdx do
    if x == 0 then
      current := if current.2 == 0 then (i, 1) else (current.1, current.2 + 1)
      if current.2 > best.2 then best := current
    else current := (0, 0)
  return best

/-- An IPv6 address as Rust's `Display` prints it. An IPv4-mapped address is
`::ffff:` and a dotted quad. Otherwise each segment is lowercase hex without
leading zeros, and the longest run of two or more zero segments is `::`.

Lean's `toString` (libuv's `inet_ntop`) agrees except on IPv4-compatible
addresses, the deprecated `::a.b.c.d`, which it prints dotted and Rust does
not: `::102:304` in Rust, `::1.2.3.4` in Lean. -/
def renderIPv6 (a : IPv6Addr) : String :=
  let segs := a.segments.toList
  let hex (l : List UInt16) : String :=
    ":".intercalate (l.map fun x => String.ofList (Nat.toDigits 16 x.toNat))
  if segs.take 6 == [0, 0, 0, 0, 0, 0xffff] then
    let quad := segs.drop 6 |>.flatMap fun (x : UInt16) => [(x >>> 8).toUInt8, x.toUInt8]
    "::ffff:" ++ ".".intercalate (quad.map fun o => toString o.toNat)
  else
    let (start, len) := longestZeros segs
    if len > 1 then hex (segs.take start) ++ "::" ++ hex (segs.drop (start + len))
    else hex segs

/-- The address as smoltcp prints it. -/
def renderAddr : IPAddr → String
  | .v4 a => renderIPv4 a
  | .v6 a => renderIPv6 a

/-- An address as smoltcp prints it, and only so: text that `renderAddr`
would print differently, such as `FE80::1` or `fe80:0::1`, is refused. An
IPv6 address has a colon; libuv parses it, and the check against
`renderAddr` keeps to smoltcp's form. -/
def parseAddr (s : String) : Except String IPAddr := do
  let a ← if s.contains ':' then
      match IPv6Addr.ofString s with
      | some a => pure (IPAddr.v6 a)
      | none => throw s!"not an IPv6 address: {s}"
    else match s.splitOn "." with
      | [a, b, c, d] =>
        let octet (p : String) : Except String UInt8 :=
          match p.toNat? with
          | some n => if n < 256 then pure (UInt8.ofNat n) else throw s!"bad octet in {s}"
          | none => throw s!"bad octet in {s}"
        pure (.v4 ⟨#v[← octet a, ← octet b, ← octet c, ← octet d]⟩)
      | _ => throw s!"not an IP address: {s}"
  unless renderAddr a == s do throw s!"not as smoltcp prints it: {s}, not {renderAddr a}"
  pure a

/-- An endpoint's address and port, as smoltcp prints them: split at the last
colon, since an IPv6 address has colons of its own and no brackets. -/
def splitEndpoint (s : String) : Except String (IPAddr × UInt16) := do
  match s.splitOn ":" |>.reverse with
  | p :: rest@(_ :: _) =>
    let some port := p.toNat? | throw s!"bad port in {s}"
    unless port < 65536 do throw s!"bad port in {s}"
    pure (← parseAddr (":".intercalate rest.reverse), port.toUInt16)
  | _ => throw s!"not an endpoint: {s}"

/-! ## Segments -/

def parseControl : String → Except String Control
  | "none" => pure .none
  | "psh" => pure .psh
  | "syn" => pure .syn
  | "fin" => pure .fin
  | "rst" => pure .rst
  | c => throw s!"unknown control {c}"

def Control.name : Control → String
  | .none => "none"
  | .psh => "psh"
  | .syn => "syn"
  | .fin => "fin"
  | .rst => "rst"

def decodeSegment (j : Json) : Except String TcpRepr := do
  let sackRanges ← (← arrF j "sack_ranges").toList.mapM fun r => do
    match ← r.getArr? with
    | #[l, r] => pure (← u32 l, ← u32 r)
    | _ => throw "a SACK range is not a pair"
  return {
    srcPort := ← withField j "src_port" u16
    dstPort := ← withField j "dst_port" u16
    control := ← parseControl (← strF j "control")
    seqNumber := ⟨← withField j "seq" u32⟩
    ackNumber := (← optField j "ack" u32).map (⟨·⟩)
    windowLen := ← withField j "window_len" u16
    windowScale := ← optField j "window_scale" u8
    maxSegSize := ← optField j "max_seg_size" u16
    sackPermitted := ← boolF j "sack_permitted"
    sackRanges
    timestamp := ← optField j "timestamp" fun t => do
      pure ⟨← withField t "tsval" u32, ← withField t "tsecr" u32⟩
    payload := ← decodeHex (← strF j "payload") }

/-- The inverse of `decodeSegment`, for messages and for perturbing vectors. -/
def encodeSegment (r : TcpRepr) : Json :=
  let opt {α : Type} (o : Option α) (f : α → Json) : Json := o.elim Json.null f
  Json.mkObj [
    ("src_port", r.srcPort.toNat), ("dst_port", r.dstPort.toNat),
    ("control", Control.name r.control), ("seq", r.seqNumber.val.toNat),
    ("ack", opt r.ackNumber fun a => a.val.toNat), ("window_len", r.windowLen.toNat),
    ("window_scale", opt r.windowScale fun v => v.toNat),
    ("max_seg_size", opt r.maxSegSize fun v => v.toNat),
    ("sack_permitted", r.sackPermitted),
    ("sack_ranges", Json.arr (r.sackRanges.toArray.map fun (l, h) =>
      Json.arr #[l.toNat, h.toNat])),
    ("timestamp", opt r.timestamp fun t =>
      Json.mkObj [("tsval", t.tsval.toNat), ("tsecr", t.tsecr.toNat)]),
    ("payload", encodeHex r.payload)]

def renderSegment (r : TcpRepr) : String := (encodeSegment r).compress

/-! ## Vectors -/

/-- How the test harness built the socket's surroundings. -/
structure Context where
  ipMtu : Nat
  assemblerCapacity : Nat
  /-- The initial sequence number `connect` and `listen` choose: the tests
  stub smoltcp's random one. -/
  initialSeqNo : SeqNum
  deriving Repr

/-- A socket's state, or the part of it a step changed: a JSON object from
smoltcp's field names to their values. -/
abbrev State := Json

/-- What a socket asked to send did. -/
inductive Dispatch where
  | nothing
  /-- It sent `segment` in an IP packet with hop limit `hopLimit`. -/
  | segment (segment : TcpRepr) (hopLimit : UInt8)
  | error
  deriving DecidableEq

def Dispatch.render : Dispatch → String
  | .nothing => "nothing"
  | .segment s h => s!"segment {renderSegment s} (hop limit {h})"
  | .error => "error"

/-- One recorded step. Times are microseconds. -/
inductive Action where
  /-- The test changed the socket outside the recorded operations. -/
  | set
  /-- A segment arrived from `src` for `dst`; the socket answered `reply` at once. -/
  | input (time : UInt64) (src dst : IPAddr) (segment : TcpRepr) (reply : Option TcpRepr)
  /-- The socket was asked for one segment to send. `pshCompared` is false
  when the test ignored the PSH flag of what was sent. -/
  | dispatch (time : UInt64) (result : Dispatch) (pshCompared : Bool)
  /-- A socket call, by smoltcp's name for it, with its arguments and result. -/
  | call (time : UInt64) (name : String) (args : Json) (result : Json)

def Action.op : Action → String
  | .set => "set"
  | .input .. => "input"
  | .dispatch .. => "dispatch"
  | .call _ name .. => s!"call {name}"

structure Step where
  action : Action
  /-- The fields of the socket's state the step changed, with their new values. -/
  state : State

structure Socket where
  index : Nat
  initial : State
  steps : Array Step

structure Vector where
  test : String
  context : Context
  /-- The test panicked, as `#[should_panic]` tests do. The vector ends before
  the call that panicked. -/
  panicked : Bool
  sockets : Array Socket

def decodeDispatch (j : Json) : Except String Action := do
  let time ← withField j "at" u64
  match ← strF j "result" with
  | "nothing" => pure (.dispatch time .nothing false)
  | "error" => pure (.dispatch time .error false)
  | "segment" =>
    let seg ← withField j "segment" decodeSegment
    pure (.dispatch time (.segment seg (← withField j "hop_limit" u8)) (← boolF j "psh_compared"))
  | r => throw s!"unknown dispatch result {r}"

def decodeStep (j : Json) : Except String Step := do
  let state ← field j "state"
  let action ← match ← strF j "op" with
    | "set" => pure .set
    | "input" =>
      pure (.input (← withField j "at" u64) (← parseAddr (← strF j "src_addr"))
        (← parseAddr (← strF j "dst_addr")) (← withField j "segment" decodeSegment)
        (← optField j "reply" decodeSegment))
    | "dispatch" => decodeDispatch j
    | "call" =>
      pure (.call (← withField j "at" u64) (← strF j "name") (← field j "args")
        (← field j "result"))
    | op => throw s!"unknown op {op}"
  pure { action, state }

def decodeSocket (j : Json) : Except String Socket := do
  let steps ← (← arrF j "steps").mapIdxM fun i s =>
    (decodeStep s).mapError fun e => s!"step {i}: {e}"
  pure { index := ← natF j "index", initial := ← field j "initial", steps }

def formatName := "smollet.tcp_vector"
def formatVersion := 1

def decodeVector (j : Json) : Except String Vector := do
  let format ← strF j "format"
  let version ← natF j "version"
  unless format == formatName && version == formatVersion do
    throw s!"unsupported format {format} version {version}"
  let unit ← strF j "time_unit"
  unless unit == "us" do throw s!"unsupported time unit {unit}"
  let cx ← field j "context"
  let context := {
    ipMtu := ← natF cx "ip_mtu"
    assemblerCapacity := ← natF cx "assembler_capacity"
    initialSeqNo := ⟨← withField cx "initial_seq_no" u32⟩ }
  let sockets ← (← arrF j "sockets").mapIdxM fun i s =>
    (decodeSocket s).mapError fun e => s!"socket {i}: {e}"
  pure { test := ← strF j "test", context, panicked := ← boolF j "panicked", sockets }

/-! ## The index -/

/-- One of smoltcp's socket tests, and whether it has a vector. -/
structure IndexEntry where
  test : String
  vector : Bool
  note : Option String
  panics : Bool

/-- A feature set's index: the smoltcp features it was recorded with, and
every test. -/
structure Index where
  features : Array String
  tests : Array IndexEntry

def decodeIndex (j : Json) : Except String Index := do
  unless (← strF j "format") == "smollet.tcp_vector_index" && (← natF j "version") == 1 do
    throw "unsupported index format"
  let features ← (← arrF j "features").mapM Json.getStr?
  let tests ← (← arrF j "tests").mapM fun e => do
    let note ← if (e.getObjVal? "note").isOk then some <$> strF e "note" else pure none
    let panics ← if (e.getObjVal? "panics").isOk then boolF e "panics" else pure false
    pure { test := ← strF e "test", vector := ← boolF e "vector", note, panics }
  pure { features, tests }

/-! ## Loading -/

/-- A feature set `oracle/generate.py` records smoltcp's tests under, and
where its vectors live, relative to the package root, which is where
`lake test` runs the tests. -/
structure FeatureSet where
  /-- The set's name, as `generate.py` takes it and messages give it. -/
  name : String
  directory : System.FilePath
  /-- The protocol feature the set enables, which its index lists. -/
  proto : String
  /-- The tests' addresses for the remote and the local end. -/
  remote : IPAddr
  localAddr : IPAddr

def ipv4 : FeatureSet :=
  { name := "ipv4", directory := "Tests" / "vectors" / "tcp", proto := "proto-ipv4",
    remote := .v4 ⟨#v[192, 168, 1, 2]⟩, localAddr := .v4 ⟨#v[192, 168, 1, 1]⟩ }

def ipv6 : FeatureSet :=
  { name := "ipv6", directory := "Tests" / "vectors" / "tcp-ipv6", proto := "proto-ipv6",
    remote := .v6 (IPv6Addr.ofParts 0xfe80 0 0 0 0 0 0 2),
    localAddr := .v6 (IPv6Addr.ofParts 0xfe80 0 0 0 0 0 0 1) }

/-- Every set the oracle records, each replayed alike. -/
def featureSets : List FeatureSet := [ipv4, ipv6]

def readJson (path : System.FilePath) : IO Json := do
  match Json.parse (← IO.FS.readFile path) with
  | .ok j => pure j
  | .error e => throw (IO.userError s!"{path}: {e}")

def loadIndex (set : FeatureSet) : IO Index := do
  let path := set.directory / "index.json"
  match decodeIndex (← readJson path) with
  | .ok i => pure i
  | .error e => throw (IO.userError s!"{path}: {e}")

def loadVector (set : FeatureSet) (test : String) : IO Vector := do
  let path := set.directory / s!"{test}.json"
  match decodeVector (← readJson path) with
  | .ok v => pure v
  | .error e => throw (IO.userError s!"{path}: {e}")

end Smollet.Tests.Vectors
