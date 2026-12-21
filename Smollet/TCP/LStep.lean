import Smollet.TCP.Step
import Smollet.Spec.OfRepr

/-!
# Labelled engine steps

`Socket.LStep s ls s'` is `Socket.Step` with what the step shows in RFC
9293's terms (ADR 0017): the labels `ls` of `Smollet.Spec.Rfc9293`, each an
event of §3.10 at the step's instant. M4's refinement is stated over these
steps: the spec, from a TCB related to `s`, follows the labels in order to
one related to `s'` (`Spec.Steps`).

A step shows zero or more labels, so `ls` is a list:

- none for a setter, `bind`, and a `prepare` that runs no timer the spec
  has;
- one for a user call, with what it returned;
- a segment's arrival, then the reply `process` sends at once, if any;
- a timeout that `prepare`'s timers find, then the segment `dispatch` sends,
  if any.

A user call that fails leaves the socket as it was, so it is no `Step`; it
is an `LStep`, since what it returned is an event the spec must allow.
`LStep.toStep` gives a `Step`, or that the socket did not change, so every
M3 invariant holds along labelled steps (`LStep.preserves`), and
`Step.toLStep` labels every `Step`, so the two lists of steps stay in step.

A label is what the step was given and returned: the call, the segments,
the octets, and whether a call succeeded. The spec, not the label, says
which are allowed. The engine's errors are coarser than the RFC's
(`invalidState`), so the error a refused call shows is chosen by the
state, as the one the RFC gives there, and the check shows whether a call
was refused, not which error it gave. Where the RFC refuses nothing, as for
a SEND before ESTABLISHED, which it queues, the label carries an error the
RFC never gives there (`refusedError`), so that the check shows the
departure. A `reset`, and a connection whose local address is gone, are
labelled USER TIMEOUT, which the spec allows in every state: the check
cannot show a connection dropped that way.
-/

namespace Smollet.TCP

open Smollet.Wire
open Std.Net (IPAddr)

/-! ## The spec's names for the engine's -/

/-- An endpoint, as the spec names it. -/
def Endpoint.toSpec (e : Endpoint) : Spec.Endpoint := { addr := e.addr, port := e.port }

/-- The local socket a passive OPEN on `ep` names. -/
def ListenEndpoint.toSpec (ep : ListenEndpoint) : Spec.LocalSocket :=
  { addr := ep.addr, port := ep.port }

/-- The state, one to one. CLOSED is the spec's "no TCB", whether or not an
abort's RST is still to go. -/
def State.toSpec : State → Spec.State
  | .closed => .closed
  | .listen => .listen
  | .synSent => .synSent
  | .synReceived => .synReceived
  | .established => .established
  | .finWait1 => .finWait1
  | .finWait2 => .finWait2
  | .closeWait => .closeWait
  | .closing => .closing
  | .lastAck => .lastAck
  | .timeWait => .timeWait

/-- A segment sent, as the spec reads it: its hop limit is no part of TCP. -/
def Packet.toSpec (p : Packet) : Spec.Packet := .ofRepr p.src p.dst p.segment

namespace Socket

/-! ## Results -/

/-- The error a refused `listen` gives: on an open socket, the RFC's
"connection already exists", whichever check the engine failed first; in
CLOSED, an endpoint with no port. -/
def listenError (s : Socket) : ListenError → Spec.Error
  | .invalidState => .connectionAlreadyExists
  | .unaddressable => if s.state == .closed then .connectionIllegal else .connectionAlreadyExists

/-- The error a refused CLOSE gives (§3.10.4): no connection in CLOSED, and
"connection closing" in CLOSING, LAST-ACK and TIME-WAIT. -/
def closeError : CloseError → Spec.Error
  | .invalidState => .connectionDoesNotExist
  | .closing => .connectionClosing

/-- The error a refused ABORT gives (§3.10.5): no connection in CLOSED. -/
def abortError : AbortError → Spec.Error
  | .invalidState => .connectionDoesNotExist

/-- Whether `connect` was given no remote socket: a port of 0 or the
unspecified address, which `connect` refuses as `unaddressable`. -/
def remoteUnspecified (remote : Endpoint) : Bool := remote.port == 0 || isUnspecified remote.addr

/-- The error a refused `connect` gives: the socket is in use, the remote
socket is unspecified, or the local one cannot be used for it. -/
def connectError (remote : Endpoint) : ConnectError → Spec.Error
  | .invalidState => .connectionAlreadyExists
  | .unaddressable =>
    if remoteUnspecified remote then .remoteSocketUnspecified else .connectionIllegal

/-- The error for a SEND or RECEIVE that the engine refuses for a reason
the RFC has no error for: before ESTABLISHED the RFC queues both, where the
engine refuses them (ADR 0025). "error: connection illegal for this
process", which the RFC gives only in CLOSED, is the RFC's refusal. -/
def refusedError : Spec.Error := .connectionIllegal

/-- The error a refused `sendSlice` gives, by why `maySend` is false: no
connection, no remote socket (LISTEN), CLOSE already called, or not yet
synchronized (`refusedError`). -/
def sendError (s : Socket) : SendError → Spec.Error
  | .invalidState =>
    match s.state with
    | .closed => .connectionDoesNotExist
    | .listen => .remoteSocketUnspecified
    | .finWait1 | .finWait2 | .closing | .lastAck | .timeWait => .connectionClosing
    | .synReceived => if s.closeQueued then .connectionClosing else refusedError
    | _ => refusedError

/-- The error a refused `recv` or `recvSlice` gives: the peer's FIN has
been received and read (`finished`), unless an RST then closed the
connection, or there is no connection, or it is not yet synchronized
(`refusedError`). -/
def recvError (s : Socket) : RecvError → Spec.Error
  | .finished => if s.state == .closed then .connectionDoesNotExist else .connectionClosing
  | .invalidState => if s.state == .closed then .connectionDoesNotExist else refusedError

/-- The octets `recv f` takes. -/
def recvTaken {α : Type} (s : Socket) (f : ByteArray → Nat × α) : ByteArray :=
  (s.rxBuffer.dequeueMany (f s.rxBuffer.offered).1).2

/-! ## Labels -/

/-- An event at `now`. -/
def label (now : Instant) (e : Spec.Event) : Spec.Label := { now, event := e }

/-- `process`: the segment arrives, with the ISS a SYN in LISTEN takes, and
the reply, if any, is sent. -/
def processLabels (cx : Context) (src dst : IPAddr) (repr : TcpRepr) (reply : Option Packet) :
    List Spec.Label :=
  label cx.now (.arrive (.ofRepr src dst repr) cx.isn) ::
    reply.toList.map fun p => label cx.now (.transmit p.toSpec)

/-- The timeouts `prepare` meets, before anything is sent:

- the local address has gone from the interface, and the connection is
  forgotten without an RST: the spec's USER TIMEOUT, which deletes the TCB
  at any time;
- the user timeout (`timedOut`);
- TIME-WAIT's end, when `prepare` resets a socket whose close timer has
  run out.

A retransmission timeout is the spec's too, but it changes nothing there,
so it is left out: sending again is a send step (ADR 0017). -/
def timerLabels (s : Socket) (cx : Context) : List Spec.Label :=
  match s.tuple with
  | none => []
  | some tuple =>
    if !cx.hasIpAddr tuple.localEp.addr then [label cx.now (.timeout .user)]
    else
      let r := s.runTimers cx.now
      if s.state != .closed && r.state == .closed then [label cx.now (.timeout .user)]
      else
        let p := s.prepare cx
        if p.2.isNone && p.1.tuple.isNone && r.timer.shouldClose cx.now then
          [label cx.now (.timeout .timeWait)]
        else []

/-- `dispatch`: the timeouts, then the segment sent, if any. -/
def dispatchLabels (s : Socket) (cx : Context) : List Spec.Label :=
  s.timerLabels cx ++ (s.dispatch cx).2.toList.map fun p => label cx.now (.transmit p.toSpec)

/-- A passive OPEN on `ep`, with its result. -/
def listenLabel (now : Instant) (ep : ListenEndpoint) (r : Except Spec.Error Unit) :
    Spec.Label :=
  label now (.openPassive ep.toSpec r)

/-- An active OPEN to `remote`, from the local endpoint the socket was
given or `cx` chose (the unspecified address if neither), with the ISS from
`cx` and its result. An unspecified remote socket is none. -/
def connectLabel (cx : Context) (remote : Endpoint) (localEp : ListenEndpoint)
    (r : Except ConnectError Socket) : Spec.Label :=
  let localSocket : Spec.Endpoint :=
    match r with
    | .ok s' => (s'.localEndpoint.map Endpoint.toSpec).getD default
    | .error _ =>
      { addr := (localEp.addr <|> cx.sourceAddress remote.addr).getD default, port := localEp.port }
  let remoteSocket := if remoteUnspecified remote then none else some remote.toSpec
  label cx.now (.openActive localSocket remoteSocket cx.isn (match r with
    | .ok _ => .ok ()
    | .error e => .error (connectError remote e)))

/-! ## Labelled steps -/

/-- `s'` is what one engine step makes of `s`, showing the labels `ls`.
The calls without a `Context` take the instant they happen at. -/
inductive LStep : Socket → List Spec.Label → Socket → Prop where
  | process {s : Socket} {cx : Context} {src dst : IPAddr} {repr : TcpRepr} :
      s.accepts src dst repr → repr.received →
      LStep s (processLabels cx src dst repr (s.process cx src dst repr).2)
        (s.process cx src dst repr).1
  | prepare {s : Socket} {cx : Context} : LStep s (s.timerLabels cx) (s.prepare cx).1
  | dispatch {s : Socket} {cx : Context} : LStep s (s.dispatchLabels cx) (s.dispatch cx).1
  | listen {s s' : Socket} {now : Instant} {ep : ListenEndpoint} :
      s.listen ep = .ok s' → LStep s [listenLabel now ep (.ok ())] s'
  | listenError {s : Socket} {now : Instant} {ep : ListenEndpoint} {e : ListenError} :
      s.listen ep = .error e → LStep s [listenLabel now ep (.error (s.listenError e))] s
  | connect {s s' : Socket} {cx : Context} {remote : Endpoint} {localEp : ListenEndpoint} :
      s.connect cx remote localEp = .ok s' →
      LStep s [connectLabel cx remote localEp (.ok s')] s'
  | connectError {s : Socket} {cx : Context} {remote : Endpoint} {localEp : ListenEndpoint}
      {e : ConnectError} :
      s.connect cx remote localEp = .error e →
      LStep s [connectLabel cx remote localEp (.error e)] s
  /-- `reset` forgets the connection without an RST, as the spec's USER
  TIMEOUT does. -/
  | reset {s : Socket} {now : Instant} : LStep s [label now (.timeout .user)] s.reset
  /-- A CLOSE that `closeErrorCheck` lets through. -/
  | close {s : Socket} {now : Instant} :
      s.closeErrorCheck = .ok () → LStep s [label now (.close (.ok ()))] s.close
  /-- A refused CLOSE, which `close` would leave as it was
  (`close_of_closeErrorCheck`). -/
  | closeError {s : Socket} {now : Instant} {e : CloseError} :
      s.closeErrorCheck = .error e → LStep s [label now (.close (.error (closeError e)))] s
  /-- An ABORT that `abortErrorCheck` lets through. -/
  | abort {s : Socket} {now : Instant} :
      s.abortErrorCheck = .ok () → LStep s [label now (.abort (.ok ()))] s.abort
  /-- A refused ABORT, which `abort` would leave as it was
  (`abort_of_abortErrorCheck`). -/
  | abortError {s : Socket} {now : Instant} {e : AbortError} :
      s.abortErrorCheck = .error e → LStep s [label now (.abort (.error (abortError e)))] s
  /-- A SEND of the octets that fit. -/
  | sendSlice {s s' : Socket} {now : Instant} {data : ByteArray} {n : Nat} :
      s.sendSlice data = .ok (s', n) →
      LStep s [label now (.send (data.extract 0 n).toList (.ok ()))] s'
  | sendSliceError {s : Socket} {now : Instant} {data : ByteArray} {e : SendError} :
      s.sendSlice data = .error e →
      LStep s [label now (.send data.toList (.error (s.sendError e)))] s
  | recv {α : Type} {s s' : Socket} {now : Instant} {f : ByteArray → Nat × α} {a : α} :
      s.recv f = .ok (s', a) → LStep s [label now (.receive (.ok (s.recvTaken f).toList))] s'
  | recvSlice {s s' : Socket} {now : Instant} {n : Nat} {data : ByteArray} :
      s.recvSlice n = .ok (s', data) → LStep s [label now (.receive (.ok data.toList))] s'
  /-- A refused `recv` or `recvSlice`: both refuse by `recvErrorCheck`. -/
  | recvError {s : Socket} {now : Instant} {e : RecvError} :
      s.recvErrorCheck = .error e → LStep s [label now (.receive (.error (s.recvError e)))] s
  | setTimeout {s : Socket} {d : Option Duration} : LStep s [] (s.setTimeout d)
  | setAckDelay {s : Socket} {d : Option Duration} : LStep s [] (s.setAckDelay d)
  | setNagleEnabled {s : Socket} {enabled : Bool} : LStep s [] (s.setNagleEnabled enabled)
  | setKeepAlive {s : Socket} {interval : Option Duration} : LStep s [] (s.setKeepAlive interval)
  | setHopLimit {s : Socket} {hopLimit : Option UInt8} : LStep s [] (s.setHopLimit hopLimit)
  | setCongestionControl {s : Socket} {c : CongestionControl} :
      LStep s [] (s.setCongestionControl c)
  | setTimestamps {s : Socket} {enabled : Bool} : LStep s [] (s.setTimestamps enabled)
  | bind {s : Socket} {ep : ListenEndpoint} :
      s.state = .closed → LStep s [] { s with listenEndpoint := ep }

/-- A labelled step is a `Step`, or a refused call that left the socket as
it was. -/
theorem LStep.toStep {s s' : Socket} {ls : List Spec.Label} (h : LStep s ls s') :
    Step s s' ∨ s' = s := by
  cases h with
  | process ha hr => exact .inl (.process ha hr)
  | prepare => exact .inl .prepare
  | dispatch => exact .inl .dispatch
  | listen h => exact .inl (.listen h)
  | listenError => exact .inr rfl
  | connect h => exact .inl (.connect h)
  | connectError => exact .inr rfl
  | reset => exact .inl .reset
  | close => exact .inl .close
  | closeError => exact .inr rfl
  | abort => exact .inl .abort
  | abortError => exact .inr rfl
  | sendSlice h => exact .inl (.sendSlice h)
  | sendSliceError => exact .inr rfl
  | recv h => exact .inl (.recv h)
  | recvSlice h => exact .inl (.recvSlice h)
  | recvError => exact .inr rfl
  | setTimeout => exact .inl .setTimeout
  | setAckDelay => exact .inl .setAckDelay
  | setNagleEnabled => exact .inl .setNagleEnabled
  | setKeepAlive => exact .inl .setKeepAlive
  | setHopLimit => exact .inl .setHopLimit
  | setCongestionControl => exact .inl .setCongestionControl
  | setTimestamps => exact .inl .setTimestamps
  | bind h => exact .inl (.bind h)

/-- Every `Step` is labelled, at any instant for the calls that take none. -/
theorem Step.toLStep {s s' : Socket} (h : Step s s') : ∃ ls, LStep s ls s' := by
  cases h with
  | process ha hr => exact ⟨_, .process ha hr⟩
  | prepare => exact ⟨_, .prepare⟩
  | dispatch => exact ⟨_, .dispatch⟩
  | listen h => exact ⟨_, .listen (now := ⟨0⟩) h⟩
  | connect h => exact ⟨_, .connect h⟩
  | reset => exact ⟨_, .reset (now := ⟨0⟩)⟩
  | close =>
    match hc : s.closeErrorCheck with
    | .ok () => exact ⟨_, .close (now := ⟨0⟩) hc⟩
    | .error _ =>
      rw [close_of_closeErrorCheck hc]
      exact ⟨_, LStep.closeError (now := ⟨0⟩) hc⟩
  | abort =>
    match hc : s.abortErrorCheck with
    | .ok () => exact ⟨_, .abort (now := ⟨0⟩) hc⟩
    | .error _ =>
      rw [abort_of_abortErrorCheck hc]
      exact ⟨_, LStep.abortError (now := ⟨0⟩) hc⟩
  | sendSlice h => exact ⟨_, .sendSlice (now := ⟨0⟩) h⟩
  | recv h => exact ⟨_, .recv (now := ⟨0⟩) h⟩
  | recvSlice h => exact ⟨_, .recvSlice (now := ⟨0⟩) h⟩
  | setTimeout => exact ⟨_, .setTimeout⟩
  | setAckDelay => exact ⟨_, .setAckDelay⟩
  | setNagleEnabled => exact ⟨_, .setNagleEnabled⟩
  | setKeepAlive => exact ⟨_, .setKeepAlive⟩
  | setHopLimit => exact ⟨_, .setHopLimit⟩
  | setCongestionControl => exact ⟨_, .setCongestionControl⟩
  | setTimestamps => exact ⟨_, .setTimestamps⟩
  | bind h => exact ⟨_, .bind h⟩

/-- What every step preserves, every labelled step does. -/
theorem LStep.preserves {P : Socket → Prop} (hP : Preserves P) {s s' : Socket}
    {ls : List Spec.Label} (h : LStep s ls s') (hs : P s) : P s' := by
  rcases h.toStep with h | rfl
  · exact hP h hs
  · exact hs

end Socket

end Smollet.TCP
