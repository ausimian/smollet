import Tests.Harness
import Smollet.Spec.OfRepr

/-!
# The RFC 9293 spec, on its own

Short traces through `Smollet.Spec.next`, to show that the relation says
what its clauses mean to: the handshakes, data each way, the closes, RFC
5961's checks, the windows, and each relaxation, enabled and not. The
refinement check against the engine is M4's second slice.
-/

namespace Smollet.Tests.Spec

open Smollet Smollet.Spec
open Std.Net (IPAddr IPv4Addr)

def la : IPAddr := .v4 (IPv4Addr.ofParts 10 0 0 1)
def ra : IPAddr := .v4 (IPv4Addr.ofParts 10 0 0 2)
def lep : Endpoint := { addr := la, port := 80 }
def rep : Endpoint := { addr := ra, port := 49500 }

def sq (n : Nat) : SeqNum := ⟨n.toUInt32⟩
def bytes (s : String) : List UInt8 := s.toUTF8.toList

def atMs (ms : Nat) (e : Event) : Label := { now := .ofMillis ms, event := e }
def l0 (e : Event) : Label := atMs 0 e
def arriving (seg : Seg) : Event := .arrive { src := rep, dst := lep, seg } (sq 0)
def sending (seg : Seg) : Event := .transmit { src := lep, dst := rep, seg }

/-- Follow `ls` from `t`, taking the first successor at each step. -/
def walk (rs : List Relaxation) (t : Tcb) : List Label → Option Tcb
  | [] => some t
  | l :: ls =>
    match next rs t l with
    | t' :: _ => walk rs t' ls
    | [] => none

def stateOf (o : Option Tcb) : Option State := o.map (·.state)

/-- A passive open on port 80, and a SYN from the peer with ISS 1000. Our
ISS is 5000. -/
def toSynReceived : List Label :=
  [l0 (.openPassive { port := 80 } (.ok ())),
   l0 (.arrive { src := rep, dst := lep, seg := { seq := sq 1000, syn := true, wnd := 64240,
                                                   mss := some 1460 } } (sq 5000))]

/-- Our SYN,ACK, advertising 1000 octets, and the peer's ACK of it. -/
def toEstablished : List Label :=
  toSynReceived ++
  [l0 (sending { seq := sq 5000, ack := some (sq 1001), syn := true, wnd := 1000 }),
   l0 (arriving { seq := sq 1001, ack := some (sq 5001), wnd := 2000 })]

def established : Tcb := (walk [] {} toEstablished).getD {}

def handshake : TestM Unit := do
  let synRcvd := walk [] {} toSynReceived
  checkEq "passive: SYN-RECEIVED" (stateOf synRcvd) (some .synReceived)
  check "passive: SND.WND unset after LISTEN" (synRcvd.any (·.sndWnd.isNone))
  check "passive: RCV.NXT, SND.UNA, SND.NXT"
    (synRcvd.any fun t => t.rcvNxt == sq 1001 && t.sndUna == sq 5000 && t.sndNxt == sq 5000)
  check "passive: our SYN,ACK advances SND.NXT"
    ((walk [] {} (toEstablished.take 3)).any (·.sndNxt == sq 5001))
  checkEq "passive: ESTABLISHED" established.state .established
  check "passive: the handshake's ACK sets SND.WND, SND.WL1 and SND.WL2"
    (established.sndWnd == some 2000 && established.sndWl1 == sq 1001 &&
      established.sndWl2 == sq 5001)
  check "passive: send MSS from the SYN" (established.sndMss == 1460)
  check "passive: an RST is ignored in LISTEN"
    ((walk [] {} [l0 (.openPassive { port := 80 } (.ok ())),
                    l0 (arriving { seq := sq 1, rst := true })]).any (·.state == .listen))
  check "passive: an ACK in LISTEN owes an RST at SEG.ACK"
    ((walk [] {} [l0 (.openPassive { port := 80 } (.ok ())),
                    l0 (arriving { seq := sq 1, ack := some (sq 77) })]).any fun t =>
      t.state == .listen && t.owed.map (·.seg) == [{ seq := sq 77, rst := true }])
  -- RFC 1122 §4.2.2.20 (c): a SYN,ACK in SYN-SENT sets the send window.
  let active := walk [] {}
    [l0 (.openActive lep (some rep) (sq 5000) (.ok ())),
     l0 (sending { seq := sq 5000, syn := true, wnd := 1000 }),
     l0 (arriving { seq := sq 1000, ack := some (sq 5001), syn := true, wnd := 3000 })]
  checkEq "active: ESTABLISHED" (stateOf active) (some .established)
  check "active: SYN,ACK sets SND.WND, SND.WL1 and SND.WL2"
    (active.any fun t => t.sndWnd == some 3000 && t.sndWl1 == sq 1000 && t.sndWl2 == sq 5001)
  check "active: send MSS defaults to 536 over IPv4" (active.any (·.sndMss == 536))
  check "active: needs a remote socket"
    ((next [] {} (l0 (.openActive lep none (sq 5000) (.ok ())))).isEmpty &&
      next [] {} (l0 (.openActive lep none (sq 5000) (.error .remoteSocketUnspecified))) == [{}])
  let simultaneous := walk [] {}
    [l0 (.openActive lep (some rep) (sq 5000) (.ok ())),
     l0 (sending { seq := sq 5000, syn := true, wnd := 1000 }),
     l0 (arriving { seq := sq 1000, syn := true, wnd := 3000 })]
  checkEq "simultaneous: SYN-RECEIVED" (stateOf simultaneous) (some .synReceived)
  check "simultaneous: SYN,ACK allowed"
    (simultaneous.any fun t =>
      !(next [] t (l0 (sending { seq := sq 5000, ack := some (sq 1001), syn := true,
                                 wnd := 1000 }))).isEmpty)
  check "SYN-SENT: an ACK of an unsent sequence owes an RST"
    ((walk [] {} [l0 (.openActive lep (some rep) (sq 5000) (.ok ())),
                    l0 (arriving { seq := sq 1, ack := some (sq 9000) })]).any fun t =>
      t.state == .synSent && t.owed.map (·.seg) == [{ seq := sq 9000, rst := true }])

def sendData : TestM Unit := do
  let t := (walk [] established [l0 (.send (bytes "hello") (.ok ()))]).getD {}
  check "send: queued" (t.sendQueue == bytes "hello")
  let seg : Seg := { seq := sq 5001, ack := some (sq 1001), wnd := 1000, text := bytes "hello" }
  check "send: the queued octets go" (!(next [] t (l0 (sending seg))).isEmpty)
  check "send: other octets do not"
    ((next [] t (l0 (sending { seg with text := bytes "hellp" }))).isEmpty)
  check "send: a stale ACK number does not"
    ((next [] t (l0 (sending { seg with ack := some (sq 1000) }))).isEmpty)
  let sent := (walk [] t [l0 (sending seg)]).getD {}
  check "send: SND.NXT advances" (sent.sndNxt == sq 5006)
  check "send: a retransmission is allowed"
    (!(next [] sent (l0 (sending { seg with text := bytes "llo", seq := sq 5003 }))).isEmpty)
  let acked := (walk [] sent [l0 (arriving { seq := sq 1001, ack := some (sq 5004), wnd := 2000 })]).getD {}
  check "send: an ACK removes what it acknowledges"
    (acked.sndUna == sq 5004 && acked.sendQueue == bytes "lo")
  check "send: an ACK beyond SND.NXT is dropped"
    (next [] sent (l0 (arriving { seq := sq 1001, ack := some (sq 6000), wnd := 2000 })) == [sent])
  -- The peer's window allows 4 octets past SND.UNA.
  let small := (walk [] established
    [l0 (arriving { seq := sq 1001, ack := some (sq 5001), wnd := 4 }),
     l0 (.send (bytes "hello") (.ok ()))]).getD {}
  check "window: octets within SND.WND go"
    (!(next [] small (l0 (sending { seg with text := bytes "hell" }))).isEmpty)
  check "window: octets past it do not" ((next [] small (l0 (sending seg))).isEmpty)
  let zero := (walk [] established
    [l0 (arriving { seq := sq 1001, ack := some (sq 5001), wnd := 0 }),
     l0 (.send (bytes "hello") (.ok ()))]).getD {}
  check "window: a one-octet probe of a zero window"
    (!(next [] zero (l0 (sending { seg with text := bytes "h" }))).isEmpty &&
      (next [] zero (l0 (sending { seg with text := bytes "he" }))).isEmpty)
  check "MSS: no more than the send MSS"
    (let big := (walk [] established [l0 (.send (List.replicate 1500 0) (.ok ()))]).getD {}
     (next [] big (l0 (sending { seg with text := List.replicate 1461 0 }))).isEmpty &&
       !(next [] big (l0 (sending { seg with text := List.replicate 1000 0 }))).isEmpty)
  -- Our FIN takes a sequence number, so the window holds for it (#130).
  let closed (wnd : Nat) (text : String) : Tcb :=
    let t := (walk [] { established with sndWnd := some wnd } [l0 (.send (bytes text) (.ok ())),
      l0 (.close (.ok ()))]).getD {}
    { t with sndWnd := some wnd }
  let fin (t : Tcb) (text : String) (seq := 5001) : List Tcb :=
    next [] t (l0 (sending { seq := sq seq, ack := some (sq 1001), wnd := 1000, fin := true,
                             text := bytes text }))
  check "FIN: inside the window with the text before it, and not past it"
    ((fin (closed 3 "ab") "ab").map (·.sndNxt) == [sq 5004] && (fin (closed 2 "ab") "ab").isEmpty)
  check "FIN: alone, it probes a zero window"
    ((fin (closed 0 "") "").map (·.sndNxt) == [sq 5002])
  check "FIN: a zero-window probe's octet carries none" (fin (closed 0 "a") "a").isEmpty
  let one := (walk [] (closed 1 "a") [l0 (sending { seg with text := bytes "a" })]).getD {}
  check "FIN: alone, not past a window its text fills"
    (one.sndNxt == sq 5002 && (fin one "" 5002).isEmpty)
  let sentFin := ((fin (closed 3 "ab") "ab").head?.getD {})
  check "FIN: sent once, it goes again whatever the window (MAY-7)"
    (!(fin { sentFin with sndWnd := some 0 } "ab").isEmpty &&
      !(fin { sentFin with sndWnd := some 1 } "" 5003).isEmpty)
  check "keep-alive: one garbage octet at SND.NXT - 1"
    (!(next [] established (l0 (sending { seq := sq 5000, ack := some (sq 1001), wnd := 1000,
                                          text := [7] }))).isEmpty)
  -- MUST-26, of both forms of keep-alive.
  let keepAlive (t : Tcb) (text : List UInt8) :=
    !(next [] t (l0 (sending { seq := t.sndNxt.sub 1, ack := some (sq 1001), wnd := 1000,
                               text }))).isEmpty
  let inFlight := (walk [] established [l0 (.send (bytes "ab") (.ok ())),
    l0 (sending { seg with text := bytes "a" })]).getD {}
  check "MUST-26: with nothing outstanding, a keep-alive with an octet or none"
    (keepAlive established [7] && keepAlive established [])
  check "MUST-26: with an octet outstanding, neither"
    (inFlight.sndNxt == sq 5002 && !keepAlive inFlight [7] && !keepAlive inFlight [])
  check "ACK: at SND.NXT, not before it"
    ((next [] sent (l0 (sending { seq := sq 5003, ack := some (sq 1001), wnd := 1000 }))).isEmpty &&
      !(next [] sent (l0 (sending { seq := sq 5006, ack := some (sq 1001), wnd := 1000 }))).isEmpty)
  check "SHLD-14: the window does not shrink"
    ((next [] established (l0 (sending { seq := sq 5001, ack := some (sq 1001), wnd := 999 }))).isEmpty &&
      !(next [] established (l0 (sending { seq := sq 5001, ack := some (sq 1001), wnd := 1000 }))).isEmpty)

def receiveData : TestM Unit := do
  let t := (walk [] established [l0 (arriving { seq := sq 1001, ack := some (sq 5001),
                                                   wnd := 2000, text := bytes "abc" })]).getD {}
  check "receive: in order" (t.received == bytes "abc" && t.rcvNxt == sq 1004 && t.rcvWnd == 997)
  check "receive: RECEIVE returns a prefix"
    ((next [] t (l0 (.receive (.ok (bytes "ab"))))).map (·.received) == [bytes "c"])
  check "receive: and nothing else" ((next [] t (l0 (.receive (.ok (bytes "x"))))).isEmpty)
  -- Two octets out of order: held, or dropped.
  let ooo := l0 (arriving { seq := sq 1006, ack := some (sq 5001), wnd := 2000, text := bytes "fg" })
  checkEq "out of order: held or dropped" (next [] t ooo).length 2
  let held := (walk [] t [ooo]).getD {}
  check "out of order: held past a gap"
    (held.held == [none, none, some 102, some 103] && held.rcvNxt == sq 1004)
  let after (seq : Nat) (text : String) := next [] held
    (l0 (arriving { seq := sq seq, ack := some (sq 5001), wnd := 2000, text := bytes text }))
  checkEq "out of order: the gap filled" ((after 1004 "defg").map (·.received)) [bytes "abcdefg"]
  let filled := after 1004 "deXY"
  checkEq "overlap: the gap filled, the octets held kept or replaced (#149)"
    (filled.map (·.received)) [bytes "abcdefg", bytes "abcdeXY"]
  check "out of order: RCV.NXT + RCV.WND stays" (filled.all fun t =>
    t.rcvNxt == sq 1008 && t.held.isEmpty && t.rcvNxt.add t.rcvWnd == sq 2001)
  -- Past the gap: "X" at 1005 and "Y" at 1006, where "f" is held.
  checkEq "overlap: still past the gap, kept, replaced or the text dropped (#149)"
    ((after 1005 "XY").map (·.held))
    [[none, some 88, some 102, some 103], [none, some 88, some 89, some 103],
     [none, none, some 102, some 103]]
  check "acceptability: past the window is dropped"
    (next [] t (l0 (arriving { seq := sq 3000, ack := some (sq 5001), wnd := 2000, text := [1] })) == [t])

/-- A passive open whose SYN offers `peer`, answered by a SYN,ACK offering
`ours` and advertising `synAckWnd`, then the peer's ACK with window 500. -/
def scaled (peer ours : Option UInt8) (synAckWnd : UInt16) : Option Tcb :=
  walk [] {}
    [l0 (.openPassive { port := 80 } (.ok ())),
     l0 (.arrive { src := rep, dst := lep, seg := { seq := sq 1000, syn := true, wnd := 1000,
                                                     wscale := peer } } (sq 5000)),
     l0 (sending { seq := sq 5000, ack := some (sq 1001), syn := true, wnd := synAckWnd,
                   wscale := ours }),
     l0 (arriving { seq := sq 1001, ack := some (sq 5001), wnd := 500 })]

def scaling : TestM Unit := do
  let t := scaled (some 2) (some 3) 1003
  check "scaling: both SYNs carried it" (t.any fun t => t.sndShift == 2 && t.rcvShift == 3)
  check "scaling: SND.WND scaled after the handshake" (t.any (·.sndWnd == some 2000))
  check "scaling: SND.WND unscaled from a SYN,ACK"
    ((walk [] {}
      [l0 (.openActive lep (some rep) (sq 5000) (.ok ())),
       l0 (sending { seq := sq 5000, syn := true, wnd := 1000, wscale := some 3 }),
       l0 (arriving { seq := sq 1000, ack := some (sq 5001), syn := true, wnd := 3000,
                      wscale := some 2 })]).any (·.sndWnd == some 3000))
  let ack (w : UInt16) : Label := l0 (sending { seq := sq 5001, ack := some (sq 1001), wnd := w })
  -- RCV.WND is 1003; one unit of the window field is 8 octets.
  check "scaling: a shrink by less than one unit is allowed, the edge kept"
    (t.any fun t => (next [] t (ack 125)).map (·.rcvWnd) == [1003])
  check "scaling: a shrink by a unit or more is not"
    (t.any fun t => (next [] t (ack 124)).isEmpty)
  check "scaling: none unless the peer's SYN offered it"
    ((scaled none none 1000).any fun t => t.sndShift == 0 && t.rcvShift == 0 && t.sndWnd == some 500)
  check "scaling: our SYN,ACK may not offer it unless the peer's SYN did"
    ((scaled none (some 3) 1000).isNone)
  -- RFC 7323 §2.1: the scale is fixed when the connection is opened.
  let offers (t : Option Tcb) (ack : Option SeqNum) (scales : List (Option UInt8)) :=
    (t.bind fun t => walk [] t (scales.map fun wscale =>
      l0 (sending { seq := sq 5000, ack, syn := true, wnd := 1000, wscale }))).isSome
  let synRcvd (peer : Option UInt8) := walk [] {}
    [l0 (.openPassive { port := 80 } (.ok ())),
     l0 (.arrive { src := rep, dst := lep, seg := { seq := sq 1000, syn := true, wnd := 1000,
                                                     wscale := peer } } (sq 5000))]
  let synSent := walk [] {} [l0 (.openActive lep (some rep) (sq 5000) (.ok ()))]
  for (name, t, ack) in [("SYN", synSent, none), ("SYN,ACK", synRcvd (some 2), some (sq 1001))] do
    checkEq s!"scaling: a {name} sent again offers the same scale, or none again"
      (offers t ack [some 7, some 7], offers t ack [none, none]) (true, true)
    checkEq s!"scaling: a {name} sent again changes neither the scale nor whether it is offered"
      (offers t ack [some 0, some 12], offers t ack [some 7, none], offers t ack [none, some 7])
      (false, false, false)
  -- A simultaneous open: our SYN offers `ours`, then the peer's SYN `peer`.
  let simultaneous (ours peer : Option UInt8) := synSent.bind fun t => walk [] t
    [l0 (sending { seq := sq 5000, syn := true, wnd := 1000, wscale := ours }),
     l0 (arriving { seq := sq 1000, syn := true, wnd := 1000, wscale := peer })]
  checkEq "scaling: in a simultaneous open, our SYN,ACK offers what our SYN did"
    (offers (simultaneous (some 7) (some 2)) (some (sq 1001)) [some 7],
      offers (simultaneous (some 7) (some 2)) (some (sq 1001)) [some 3],
      offers (simultaneous (some 7) (some 2)) (some (sq 1001)) [none]) (true, false, false)
  checkEq "scaling: but nothing if the peer's SYN offered none"
    (offers (simultaneous (some 7) none) (some (sq 1001)) [none, none],
      offers (simultaneous (some 7) none) (some (sq 1001)) [some 7]) (true, false)
  check "scaling: none unless our SYN,ACK offered it"
    ((scaled (some 2) none 1000).any fun t => t.sndShift == 0 && t.rcvShift == 0)

/-- The window field of a SYN,ACK is not scaled, so it holds at most 65,535.
One sent again may offer that much after an ACK with a scaled window offered
more (#150). -/
def synAckWindow : TestM Unit := do
  let synAck (wnd : UInt16) := l0 (sending
    { seq := sq 5000, ack := some (sq 1001), syn := true, wnd, wscale := some 2 })
  let ack (wnd : UInt16) := l0 (sending { seq := sq 5001, ack := some (sq 1001), wnd })
  -- In SYN-RECEIVED, after a passive open whose SYN offers window scaling.
  let after (sent : List Label) := walk [] {} ([l0 (.openPassive { port := 80 } (.ok ())),
    l0 (.arrive { src := rep, dst := lep, seg := { seq := sq 1000, syn := true, wnd := 1000,
                                                    wscale := some 0 } } (sq 5000))] ++ sent)
  let windows (sent : List Label) (l : Label) :=
    (after sent).map fun t => (next [] t l).map (·.rcvWnd)
  let scaled := [synAck 65535, ack 17500]
  checkEq "SYN,ACK window: an ACK offers 70,000" ((after scaled).map (·.rcvWnd)) (some 70000)
  checkEq "SYN,ACK window: 65,535 is allowed after it, the edge kept"
    (windows scaled (synAck 65535)) (some [70000])
  checkEq "SYN,ACK window: less than 65,535 is not" (windows scaled (synAck 65534)) (some [])
  checkEq "SYN,ACK window: an ACK may not offer so little" (windows scaled (ack 16383)) (some [])
  checkEq "SYN,ACK window: less than the SYN,ACK before it is not allowed"
    (windows [synAck 1000] (synAck 999)) (some [])

def closing : TestM Unit := do
  let fw1 := (walk [] established [l0 (.close (.ok ()))]).getD {}
  checkEq "close: FIN-WAIT-1" fw1.state .finWait1
  let fin : Seg := { seq := sq 5001, ack := some (sq 1001), wnd := 1000, fin := true }
  let finSent := (walk [] fw1 [l0 (sending fin)]).getD {}
  check "close: our FIN advances SND.NXT" (finSent.sndNxt == sq 5002)
  check "close: no FIN before CLOSE" ((next [] established (l0 (sending fin))).isEmpty)
  let fw2 := (walk [] finSent [l0 (arriving { seq := sq 1001, ack := some (sq 5002), wnd := 1000 })]).getD {}
  checkEq "close: FIN-WAIT-2" fw2.state .finWait2
  let finArrives : Seg := { seq := sq 1001, ack := some (sq 5002), wnd := 1000, fin := true }
  let tw := (walk [] fw2 [atMs 1000 (arriving finArrives)]).getD {}
  checkEq "close: TIME-WAIT" tw.state .timeWait
  check "close: RCV.NXT past the FIN" (tw.rcvNxt == sq 1002)
  check "MUST-13: TIME-WAIT lasts 2xMSL"
    ((next [] tw (atMs 240999 (.timeout .timeWait))).isEmpty &&
      (next [] tw (atMs 241000 (.timeout .timeWait))).map (·.state) == [.closed])
  -- The peer's FIN again, before RCV.NXT: the first step drops it.
  let restarted := (walk [] tw [atMs 5000 (arriving finArrives)]).getD {}
  check "TIME-WAIT: a retransmission of the peer's FIN restarts the timer"
    (restarted.state == .timeWait && (next [] restarted (atMs 241000 (.timeout .timeWait))).isEmpty &&
      !(next [] restarted (atMs 245000 (.timeout .timeWait))).isEmpty)
  check "TIME-WAIT: an RST out of the window does not"
    (next [] tw (atMs 5000 (arriving { seq := sq 1001, rst := true })) == [tw])
  let inWindow : Seg := { seq := sq 1002, ack := some (sq 5002), wnd := 7 }
  check "TIME-WAIT: a segment in the window leaves the timer and the window"
    (next [] tw (atMs 5000 (arriving inWindow)) == [tw])
  let closingT := (walk [] finSent [l0 (arriving { seq := sq 1001, ack := some (sq 5001), wnd := 1000,
                                                     fin := true })]).getD {}
  checkEq "simultaneous close: CLOSING" closingT.state .closing
  checkEq "simultaneous close: then TIME-WAIT"
    (stateOf (walk [] closingT [l0 (arriving { seq := sq 1002, ack := some (sq 5002), wnd := 1000 })]))
    (some .timeWait)
  let cw := (walk [] established [l0 (arriving { seq := sq 1001, ack := some (sq 5001), wnd := 1000,
                                                   fin := true })]).getD {}
  checkEq "passive close: CLOSE-WAIT" cw.state .closeWait
  checkEq "passive close: RECEIVE gets connection closing"
    (next [] cw (l0 (.receive (.error .connectionClosing)))).length 1
  checkEq "passive close: LAST-ACK" (stateOf (walk [] cw [l0 (.close (.ok ()))])) (some .lastAck)
  let aborted := (walk [] established [l0 (.abort (.ok ()))]).getD {}
  check "abort: CLOSED, owing <SEQ=SND.NXT><CTL=RST>"
    (aborted.state == .closed && aborted.owed ==
      [{ src := lep, dst := rep, seg := { seq := sq 5001, ack := some (sq 1001), rst := true } }])
  let goes (seg : Seg) := !(next [] aborted (l0 (sending seg))).isEmpty
  check "abort: the RST may carry an ACK of RCV.NXT and a window"
    (goes { seq := sq 5001, ack := some (sq 1001), rst := true, wnd := 7 } &&
      goes { seq := sq 5001, rst := true, wnd := 7 })
  check "abort: but no other SEQ, ACK, control or text"
    (!goes { seq := sq 5002, rst := true } && !goes { seq := sq 5001, ack := some (sq 1002), rst := true } &&
      !goes { seq := sq 5001 } && !goes { seq := sq 5001, rst := true, text := [1] })
  let answered := (walk [] {} [l0 (.openPassive { port := 80 } (.ok ())),
    l0 (arriving { seq := sq 1, ack := some (sq 77) })]).getD {}
  check "an RST answering a segment carries neither"
    ((next [] answered (l0 (sending { seq := sq 77, ack := some (sq 0), rst := true }))).isEmpty &&
      (next [] answered (l0 (sending { seq := sq 77, rst := true, wnd := 7 }))).isEmpty &&
      !(next [] answered (l0 (sending { seq := sq 77, rst := true }))).isEmpty)
  check "abort: the owed RST goes, once"
    ((walk [] aborted [l0 (sending { seq := sq 5001, rst := true })]).any (·.owed.isEmpty) &&
      (walk [] aborted [l0 (sending { seq := sq 5001, rst := true }),
                          l0 (sending { seq := sq 5001, rst := true })]).isNone)

def rfc5961 : TestM Unit := do
  check "RST at RCV.NXT resets"
    ((next [] established (l0 (arriving { seq := sq 1001, rst := true }))).map (·.state) == [.closed])
  check "RST elsewhere in the window: a challenge ACK (RFC 5961) or a reset (RFC 793)"
    ((next [] established (l0 (arriving { seq := sq 1005, rst := true }))).map (·.state) ==
      [.established, .closed] &&
     (next [] established (l0 (arriving { seq := sq 1005, rst := true }))).head? ==
      some established)
  check "SYN in a synchronized state: challenge ACK, no change"
    (next [] established (l0 (arriving { seq := sq 1001, syn := true })) == [established])
  check "RST in SYN-RECEIVED from LISTEN returns to LISTEN"
    ((walk [] {} (toSynReceived ++ [l0 (arriving { seq := sq 1001, rst := true })])).any
      (·.state == .listen))
  -- SYN-RECEIVED after our SYN,ACK: SND.UNA 5000, SND.NXT 5001, RCV.NXT 1001.
  let synAckSent := (walk [] {} (toSynReceived ++
    [l0 (sending { seq := sq 5000, ack := some (sq 1001), syn := true, wnd := 1000 })])).getD {}
  let states (seg : Seg) := (next [] synAckSent (l0 (arriving seg))).map (·.state)
  checkEq "SYN in the window in SYN-RECEIVED from LISTEN returns to LISTEN"
    (states { seq := sq 1005, syn := true }) [.listen]
  checkEq "SYN before the window in SYN-RECEIVED changes nothing"
    (states { seq := sq 1000, syn := true }) [.synReceived]
  check "nor does it with text that reaches into the window"
    ((states { seq := sq 1000, syn := true, text := bytes "abc" }).all (· == .synReceived))
  checkEq "with an ACK of our SYN too, the segment may be dropped, or taken without its SYN"
    ((next [] synAckSent (l0 (arriving
      { seq := sq 1000, ack := some (sq 5001), syn := true, text := bytes "abc" }))).map
        fun t => (t.state, t.received))
    [(.synReceived, []), (.established, bytes "abc")]
  let scaled := { synAckSent with peerScale := some 3, ourScale := some 0 }
  let resent : Seg :=
    { seq := sq 1000, ack := some (sq 5001), syn := true, wnd := 100, text := bytes "abc" }
  checkEq "and then its window is a SYN's, unscaled (RFC 7323 §2.2)"
    ((next [] scaled (l0 (arriving resent))).map (·.sndWnd)) [scaled.sndWnd, some 100]
  -- SND.UNA is 5001, and MAX.SND.WND 64240, the window of the peer's SYN.
  check "MAY-12: an ACK more than MAX.SND.WND below SND.UNA may discard the segment"
    (let old : Seg := { seq := sq 1001, ack := some ((sq 5001).sub 70000), wnd := 2000,
                        text := bytes "a" }
     (next [] established (l0 (arriving old))).length == 2)
  check "MAY-12: an ACK within MAX.SND.WND below SND.UNA is ignored, the text taken"
    (let old : Seg := { seq := sq 1001, ack := some (sq 3001), wnd := 2000, text := bytes "a" }
     (next [] established (l0 (arriving old))).map (·.received) == [bytes "a"])

/-- The kept relaxations, each with its witnesses: each label sequence is
allowed with `kept`, and not with the relaxation erased from it. -/
def relaxations : TestM Unit := do
  let closeThenStatus (s : State) := toSynReceived ++
    [l0 (sending { seq := sq 5000, ack := some (sq 1001), syn := true, wnd := 1000 }),
     l0 (.close (.ok ())), l0 (.status (.ok s))]
  check "close in SYN-RECEIVED, relaxed: STATUS reports SYN-RECEIVED"
    ((walk kept {} (closeThenStatus .synReceived)).isSome)
  check "close in SYN-RECEIVED, strict: it does not"
    ((walk (kept.erase .closeAfterSynAcked) {} (closeThenStatus .synReceived)).isNone)
  check "close in SYN-RECEIVED, strict: STATUS reports FIN-WAIT-1"
    ((walk (kept.erase .closeAfterSynAcked) {} (closeThenStatus .finWait1)).isSome)
  let finWithAck (s : State) := toSynReceived ++
    [l0 (sending { seq := sq 5000, ack := some (sq 1001), syn := true, wnd := 1000 }),
     l0 (.close (.ok ())),
     l0 (arriving { seq := sq 1001, ack := some (sq 5001), wnd := 2000, fin := true }),
     l0 (.status (.ok s))]
  check "FIN with the ACK of our SYN, relaxed: LAST-ACK"
    ((walk kept {} (finWithAck .lastAck)).isSome)
  check "FIN with the ACK of our SYN, strict: not LAST-ACK"
    ((walk (kept.erase .closeAfterSynAcked) {} (finWithAck .lastAck)).isNone)
  check "FIN with the ACK of our SYN, strict: CLOSING"
    ((walk (kept.erase .closeAfterSynAcked) {} (finWithAck .closing)).isSome)
  check "ACK of our SYN, relaxed: FIN-WAIT-1"
    ((walk kept {} (toSynReceived ++
      [l0 (sending { seq := sq 5000, ack := some (sq 1001), syn := true, wnd := 1000 }),
       l0 (.close (.ok ())),
       l0 (arriving { seq := sq 1001, ack := some (sq 5001), wnd := 2000 }),
       l0 (.status (.ok .finWait1))])).isSome)
  -- SYN-RECEIVED after our SYN,ACK: SND.UNA 5000, SND.NXT 5001, RCV.NXT 1001.
  let synAckSent := walk [] {} (toSynReceived ++
    [l0 (sending { seq := sq 5000, ack := some (sq 1001), syn := true, wnd := 1000 })])
  let badAck (seq : Nat) (syn := false) : Seg := { seq := sq seq, ack := some (sq 5), syn }
  let owesReset (rs : List Relaxation) (seg : Seg) :=
    synAckSent.any fun t => (next rs t (l0 (arriving seg))).any fun t' =>
      t'.state == .synReceived && t'.owed.any (·.seg.seq == sq 5)
  check "bad ACK out of the window in SYN-RECEIVED, relaxed: a reset is owed"
    (owesReset kept (badAck 900000))
  check "bad ACK out of the window in SYN-RECEIVED, strict: none is"
    (!owesReset (kept.erase .resetBadAckInSynReceived) (badAck 900000))
  check "bad ACK in the window in SYN-RECEIVED: a reset is owed, strict or relaxed"
    (owesReset (kept.erase .resetBadAckInSynReceived) (badAck 1001) && owesReset kept (badAck 1001))
  check "SYN with a bad ACK in SYN-RECEIVED, relaxed: a reset is owed, the state kept"
    (owesReset kept (badAck 1000 (syn := true)))
  -- Our SYN at ISS 5000, and the peer's SYN,ACK with text.
  let synSent := walk [] {} [l0 (.openActive lep (some rep) (sq 5000) (.ok ())),
    l0 (sending { seq := sq 5000, syn := true, wnd := 1000 })]
  let synAck : Seg := { seq := sq 1000, ack := some (sq 5001), syn := true, wnd := 1000,
                        text := bytes "abc" }
  let received (rs : List Relaxation) :=
    synSent.map fun t => (next rs t (l0 (arriving synAck))).map (·.received)
  checkEq "text on a SYN,ACK, strict: taken" (received (kept.erase .synAckTextDropped))
    (some [bytes "abc"])
  checkEq "text on a SYN,ACK, relaxed: dropped" (received kept) (some [[]])
  let mssOf (rs : List Relaxation) (m : Nat) :=
    let syn : Seg := { seq := sq 1000, syn := true, wnd := 1000, mss := some m.toUInt16 }
    let p : Packet := { src := rep, dst := lep, seg := syn }
    (next rs {} (l0 (.openPassive { port := 80 } (.ok ())))).flatMap fun t =>
      (next rs t (l0 (.arrive p (sq 5000)))).map (·.sndMss)
  let strictMss := kept.erase .peerMssFloor
  checkEq "MSS option of 10, strict: send MSS 10" (mssOf strictMss 10) [10]
  checkEq "MSS option of 10, relaxed: send MSS 48" (mssOf kept 10) [48]
  checkEq "MSS option of 0, strict: send MSS 0" (mssOf strictMss 0) [0]
  checkEq "MSS option of 0, relaxed: the IPv4 default, 536" (mssOf kept 0) [536]
  checkEq "MSS option of 1460, relaxed: 1460" (mssOf kept 1460) [1460]
  -- TIME-WAIT, with the peer's FIN at 1001 taken: RCV.NXT 1002.
  let tw := walk [] established
    [l0 (.close (.ok ())), l0 (sending { seq := sq 5001, ack := some (sq 1001), fin := true, wnd := 1000 }),
     l0 (arriving { seq := sq 1001, ack := some (sq 5002), fin := true, wnd := 2000 })]
  let restartsOn (seg : Seg) :=
    tw.map fun t => (next [] t (atMs 5000 (arriving seg))).map (·.timeWaitFrom == .ofMillis 5000)
  checkEq "TIME-WAIT: the peer's FIN again may restart the timer or not"
    (restartsOn { seq := sq 1001, ack := some (sq 5002), fin := true, wnd := 2000 })
    (some [true, false])
  checkEq "TIME-WAIT: old text dropped may restart the timer or not"
    (restartsOn { seq := sq 1000, ack := some (sq 5002), wnd := 2000, text := bytes "a" })
    (some [true, false])
  checkEq "RST before RCV.NXT, its text reaching into the window: dropped"
    ((next [] established (l0 (arriving { seq := sq 999, rst := true, text := bytes "abcd" }))).map
      (·.state)) [.established]
  -- With a zero window, and with SEG.SEQ outside one of 1000 octets.
  let zero := { established with rcvWnd := 0 }
  let rstAt (t : Tcb) (seq : Nat) (text : String) :=
    (next [] t (l0 (arriving { seq := sq seq, rst := true, text := bytes text }))).map (·.state)
  for text in ["", "a"] do
    let what := if text.isEmpty then "without text" else "with text"
    checkEq s!"MUST-66: with a zero window, an RST at RCV.NXT {what} must reset"
      (rstAt zero 1001 text) [.closed]
    checkEq s!"RST {what}, next to RCV.NXT with a zero window: dropped"
      (rstAt zero 1000 text, rstAt zero 1002 text, rstAt zero (1001 + 2 ^ 31) text)
      ([.established], [.established], [.established])
    checkEq s!"RST {what}, at the window's last octet and past it"
      (rstAt { established with rcvWnd := 1000 } 2000 text,
        rstAt { established with rcvWnd := 1000 } 2001 text)
      ([.established, .closed], [.established])
  checkEq "RST in the window, not at RCV.NXT: a challenge ACK or a reset"
    ((next [] established (l0 (arriving { seq := sq 1005, rst := true }))).map (·.state))
    [.established, .closed]
  check "Step is decidable"
    (decide (Step kept established (l0 (.status (.ok .established))) established))

/-- `ackBeforeProbe` (ADR 0026): an ACK at SND.UNA, with `out` outstanding at a
window of `wnd`. -/
def ackBeforeProbe : TestM Unit := do
  let ack (rs : List Relaxation) (t : Tcb) (seq : Nat) (fin := false) : Bool :=
    !(next rs t (l0 (sending { seq := sq seq, ack := some (sq 1001), wnd := 1000, fin }))).isEmpty
  let strict := kept.erase .ackBeforeProbe
  let sent (out : String) (wnd : Nat) : Tcb :=
    { (walk [] established [l0 (.send (bytes "abcd") (.ok ())),
        l0 (sending { seq := sq 5001, ack := some (sq 1001), wnd := 1000, text := bytes out })]).getD {}
      with sndWnd := some wnd }
  let probed := sent "a" 0
  check "ACK after a probe, relaxed: at SND.UNA or SND.NXT"
    (probed.sndNxt == sq 5002 && ack kept probed 5001 && ack kept probed 5002)
  check "ACK after a probe, strict: at SND.NXT alone"
    (!ack strict probed 5001 && ack strict probed 5002)
  check "ACK after a probe: nowhere else" (!ack kept probed 5000 && !ack kept probed 5003)
  check "ACK after a probe: SND.NXT does not move"
    ((next kept probed (l0 (sending { seq := sq 5001, ack := some (sq 1001), wnd := 1000 }))).map
      (·.sndNxt) == [sq 5002])
  check "ACK before what is outstanding: not with the window open" (!ack kept (sent "a" 1) 5001)
  check "ACK before what is outstanding: not with two octets" (!ack kept (sent "ab" 0) 5001)
  -- Our SYN is outstanding in SYN-RECEIVED, which is no probe.
  let synAckSent := (walk [] {} (toSynReceived ++
    [l0 (sending { seq := sq 5000, ack := some (sq 1001), syn := true, wnd := 1000 })])).getD {}
  check "ACK before what is outstanding: not before our SYN"
    (!ack kept { synAckSent with sndWnd := some 0 } 5000)

/-- `finPastWindow` (ADR 0027): a FIN just past a window of `wnd`, which starts
at 1001. -/
def finPastWindow : TestM Unit := do
  let strict := kept.erase .finPastWindow
  -- The state, RCV.NXT and RCV.WND after a FIN that follows `text` at `seq`.
  let fin (rs : List Relaxation) (wnd seq : Nat) (text : String) :=
    ((next rs { established with rcvWnd := wnd } (l0 (arriving
      { seq := sq seq, ack := some (sq 5001), wnd := 2000, fin := true, text := bytes text }))).map
        fun t => (t.state, t.rcvNxt, t.rcvWnd)).eraseDups
  let est (rcvNxt wnd : Nat) := (State.established, sq rcvNxt, wnd)
  let taken (rcvNxt : Nat) := (State.closeWait, sq rcvNxt, 0)
  checkEq "FIN past the window: after text that fills it, strict" (fin strict 2 1001 "ab") [est 1003 0]
  checkEq "FIN past the window: after text that fills it" (fin kept 2 1001 "ab") [taken 1004]
  checkEq "FIN past the window: after old text too, strict" (fin strict 2 999 "yzab") [est 1001 2]
  checkEq "FIN past the window: after old text too" (fin kept 2 999 "yzab") [est 1001 2, taken 1004]
  checkEq "FIN past the window: alone, the window 0, strict" (fin strict 0 1001 "") [est 1001 0]
  checkEq "FIN past the window: alone, the window 0" (fin kept 0 1001 "") [est 1001 0, taken 1002]
  -- What the relaxation leaves alone.
  checkEq "FIN past the window: after old text, the window 0" (fin kept 0 1000 "z") [est 1001 0]
  checkEq "FIN two past the window" (fin kept 2 1001 "abc") [est 1003 0]
  checkEq "FIN past the window: alone, before its text" (fin kept 2 1003 "") [est 1001 2]
  checkEq "FIN past the window: after a gap" (fin kept 2 1002 "b") [est 1001 2]

/-- The relaxations of the user calls (ADR 0022 to ADR 0025), each strict
and relaxed, and the reading that lets an RST keep the unread octets. -/
def callRelaxations : TestM Unit := do
  let unread := (walk [] established [l0 (arriving { seq := sq 1001, ack := some (sq 5001), wnd := 2000,
                                                          text := bytes "abc" })]).getD {}
  let take : Label := l0 (.receive (.ok (bytes "ab")))
  -- An RST flushes the octets on hand, or keeps them.
  let reset := next [] unread (l0 (arriving { seq := sq 1004, rst := true }))
  checkEq "RST with octets unread, strict: flushed or kept"
    (reset.map fun t => (t.state, t.received)) [(.closed, []), (.closed, bytes "abc")]
  checkEq "RST: RECEIVE in CLOSED returns what was kept, and only that"
    (reset.map fun t => (next [] t take).map (·.received)) [[], [bytes "c"]]
  check "RST: and no other octets"
    (reset.all fun t => (next kept t (l0 (.receive (.ok (bytes "x"))))).isEmpty)
  check "CLOSED: RECEIVE answers ok only with octets on hand"
    ((next kept {} (l0 (.receive (.ok [])))).isEmpty)
  -- ADR 0022.
  let r := Relaxation.unreadOutlastsClose
  for st in [State.closing, .lastAck, .timeWait] do
    let t := { unread with state := st }
    checkEq s!"RECEIVE in {repr st}, relaxed and strict: octets on hand"
      ((next kept t take).length, (next (kept.erase r) t take).length) (1, 0)
    let none_ := { t with received := [] }
    checkEq s!"RECEIVE in {repr st}, relaxed: nothing on hand, connection closing"
      ((next kept none_ (l0 (.receive (.ok [])))).length,
        (next kept none_ (l0 (.receive (.error .connectionClosing)))).length) (0, 1)
  let receivedAfter (rs : List Relaxation) (e : Event) := (next rs unread (l0 e)).map (·.received)
  checkEq "ABORT, relaxed: the unread octets are kept" (receivedAfter kept (.abort (.ok ()))) [bytes "abc"]
  checkEq "ABORT, strict: they are not" (receivedAfter (kept.erase r) (.abort (.ok ()))) [[]]
  check "USER TIMEOUT, relaxed and strict"
    ((receivedAfter kept (.timeout .user)).contains (bytes "abc") &&
      (receivedAfter kept (.timeout .user)).contains [] &&
      (receivedAfter (kept.erase r) (.timeout .user)).all (·.isEmpty))
  -- ADR 0023.
  let r := Relaxation.resetOnAbandon
  let owes (rs : List Relaxation) (t : Tcb) (e : Event) := (next rs t (l0 e)).map (·.owed.length)
  for st in [State.synSent, .closing, .lastAck, .timeWait] do
    let t := { established with state := st }
    checkEq s!"ABORT in {repr st}, relaxed and strict: an RST owed"
      (owes kept t (.abort (.ok ())), owes (kept.erase r) t (.abort (.ok ()))) ([1], [0])
  let synSent := (walk [] {} [l0 (.openActive lep (some rep) (sq 5000) (.ok ()))]).getD {}
  checkEq "CLOSE in SYN-SENT, relaxed and strict: an RST owed"
    (owes kept synSent (.close (.ok ())), owes (kept.erase r) synSent (.close (.ok ()))) ([1], [0])
  let listening := (walk [] {} [l0 (.openPassive { port := 80 } (.ok ()))]).getD {}
  checkEq "CLOSE and ABORT in LISTEN, relaxed: none"
    (owes kept listening (.close (.ok ())), owes kept listening (.abort (.ok ()))) ([0], [0])
  check "USER TIMEOUT, relaxed: an RST may be owed, and need not be"
    ((owes kept established (.timeout .user)).contains 1 &&
      (owes kept established (.timeout .user)).contains 0 &&
      (owes (kept.erase r) established (.timeout .user)).all (· == 0))
  -- ADR 0024.
  let refused : Event := .openActive lep (some rep) (sq 5000) (.error .connectionAlreadyExists)
  checkEq "active OPEN in LISTEN refused, relaxed and strict"
    ((next kept listening (l0 refused)).length,
      (next (kept.erase .activeOpenInListenRefused) listening (l0 refused)).length) (1, 0)
  -- ADR 0025.
  let r := Relaxation.callsRefusedBeforeEstablished
  let send : Event := .send (bytes "a") (.error .connectionIllegal)
  let receive : Event := .receive (.error .connectionIllegal)
  let synRcvd := (walk [] {} toSynReceived).getD {}
  for (name, t, e) in [("SEND in SYN-SENT", synSent, send), ("SEND in SYN-RECEIVED", synRcvd, send),
      ("RECEIVE in LISTEN", listening, receive), ("RECEIVE in SYN-SENT", synSent, receive),
      ("RECEIVE in SYN-RECEIVED", synRcvd, receive)] do
    checkEq s!"{name} refused, relaxed and strict"
      (next kept t (l0 e) == [t], (next (kept.erase r) t (l0 e)).isEmpty) (true, true)
  check "SEND and RECEIVE in ESTABLISHED are not refused, relaxed"
    ((next kept established (l0 send)).isEmpty && (next kept established (l0 receive)).isEmpty)

def ofRepr : TestM Unit := do
  let r : Wire.TcpRepr := { srcPort := 49500, dstPort := 80, control := .fin, seqNumber := sq 7,
                            ackNumber := some (sq 9), windowLen := 100, payload := ⟨#[1, 2]⟩ }
  check "Seg.ofRepr" (Seg.ofRepr r == { seq := sq 7, ack := some (sq 9), fin := true, wnd := 100,
                                         text := [1, 2] })
  check "Packet.ofRepr" (Packet.ofRepr ra la r == { src := rep, dst := lep, seg := .ofRepr r })

def suite : TestM Unit := do
  handshake
  sendData
  receiveData
  scaling
  synAckWindow
  closing
  rfc5961
  relaxations
  ackBeforeProbe
  finPastWindow
  callRelaxations
  ofRepr

end Smollet.Tests.Spec
