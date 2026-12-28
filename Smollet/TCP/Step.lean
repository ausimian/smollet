import Smollet.TCP.Dispatch
import Smollet.Wire.IPv6
import Std.WP

/-!
# Engine steps

The step invariants (`Smollet.TCP.Invariants`) are properties every engine
step preserves. `Socket.Step s s'` says what a step is: `s'` is what one of
these makes of `s`:

- `process`, given a segment the socket `accepts` that `TcpRepr.parse`
  could have returned (`TcpRepr.received`);
- `prepare` alone, which is what the interface keeps when it has no room to
  send the segment, and `dispatch`, which is `prepare` then `afterSend`;
- each call of the socket API that changes the socket.

- `bind`, which `Smollet.Async.TCP.Server.bind` does to a listener's
  template before it listens.

By inspection, those and `Socket.new` are the only ways `Smollet.Interface`
and `Smollet.Async.TCP` make or change a socket. The replayed test vectors
also call `reset`, which smoltcp keeps private, and so it is a step too;
their `set` steps, which write fields directly, are not.

The proofs that each invariant is preserved use Std's `vcgen` to take apart
the `do` blocks of `prepare`, `afterSend` and `process`. It is
experimental, hence `experimental.vcgen`.
-/

set_option experimental.vcgen true

open Std.WP

/-! ## What a segment brings -/

namespace Smollet.Wire.TcpRepr

/-- What every segment `parse` returns from an IPv4 or IPv6 packet
satisfies, as far as the step invariants need: a window scale within
RFC 7323's 14, to which `parse` clamps it, and a payload of at most 65,535
bytes, the most either packet holds without jumbograms
(`received_of_parse`). smoltcp itself panics past 2³¹ − 1 bytes
(`SeqNumber + usize`). -/
def received (r : TcpRepr) : Bool := r.windowScale.all (· ≤ 14) && r.payload.size ≤ 0xFFFF

theorem step_windowScale {acc acc' : OptionSummary} {o : TcpOption}
    (hacc : acc.windowScale.all (· ≤ 14)) (h : acc.step o = some acc') :
    acc'.windowScale.all (· ≤ 14) := by
  cases o <;> simp only [OptionSummary.step, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    first
    | exact hacc
    | (simp only [Option.all_some, decide_eq_true_eq]
       split <;> simp_all [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt] <;> omega)

theorem parseOptions_windowScale (l : List UInt8) (acc r : OptionSummary)
    (hacc : acc.windowScale.all (· ≤ 14)) (h : parseOptions l acc = .ok r) :
    r.windowScale.all (· ≤ 14) := by
  fun_induction parseOptions l acc
  · cases h; exact hacc
  · cases h
  · cases h; exact hacc
  · rename_i hs ih; exact ih (step_windowScale hacc hs) h

theorem parseOptions_spec (l : List UInt8) (acc : OptionSummary)
    (hacc : acc.windowScale.all (· ≤ 14)) :
    ⦃ True ⦄ parseOptions l acc
      ⦃ fun r => r.windowScale.all (· ≤ 14) = true; fun _ => True ⦄ := by
  constructor
  intro _
  rw [Except.wp_apply_eq]
  cases h : parseOptions l acc with
  | error e => trivial
  | ok r => exact parseOptions_windowScale l acc r hacc h

/-- The payload `Ipv4Repr.parse` returns, which `Interface.processIpv4`
hands to `parse`, is at most 65,535 bytes: it ends at the header's 16-bit
total length. -/
theorem _root_.Smollet.Wire.Ipv4Repr.parse_payload_size {b : ByteArray} {ip : Ipv4Repr}
    {payload : ByteArray} (h : Ipv4Repr.parse b = .ok (ip, payload)) :
    payload.size ≤ 0xFFFF := by
  have := (rd16 b 2).toNat_lt
  apply Except.of_eq_wp h (fun x => ∀ r, x = .ok r → r.2.size ≤ 0xFFFF) _ (ip, payload) rfl
  vcgen [Ipv4Repr.parse]
  all_goals (try simp_all)
  all_goals
    rename_i heq
    obtain ⟨-, rfl⟩ := heq
    simp +zetaDelta only [ByteArray.size_extract]
    omega

/-- The payload `Ipv6Repr.parse` returns, from which `Interface.processIpv6`
hands `parse` the bytes after any hop-by-hop header, is at most 65,535
bytes: it ends at its payload length, a 16-bit field. Jumbograms, whose length is in a
hop-by-hop option, are left out (ADR 0012). -/
theorem _root_.Smollet.Wire.Ipv6Repr.parse_payload_size {b : ByteArray} {ip : Ipv6Repr}
    {payload : ByteArray} (h : Ipv6Repr.parse b = .ok (ip, payload)) :
    payload.size ≤ 0xFFFF := by
  have := (rd16 b 4).toNat_lt
  apply Except.of_eq_wp h (fun x => ∀ r, x = .ok r → r.2.size ≤ 0xFFFF) _ (ip, payload) rfl
  vcgen [Ipv6Repr.parse]
  all_goals (try simp_all)
  all_goals
    rename_i heq
    obtain ⟨-, rfl⟩ := heq
    simp +zetaDelta only [ByteArray.size_extract]
    omega

/-- Every segment `parse` returns from an IPv4 or IPv6 packet's payload is
`received` (`Ipv4Repr.parse_payload_size`, `Ipv6Repr.parse_payload_size`). -/
theorem received_of_parse {src dst b} {r : TcpRepr} (hb : b.size ≤ 0xFFFF)
    (h : parse src dst b = .ok r) : r.received := by
  have hacc : ({} : OptionSummary).windowScale.all (· ≤ 14) = true := rfl
  have hw : r.windowScale.all (· ≤ 14) := by
    apply Except.of_eq_wp h (fun x => ∀ r, x = .ok r → r.windowScale.all (· ≤ 14)) _ r rfl
    vcgen [parse, parseOptions_spec _ _ hacc]
    all_goals (try simp_all)
    all_goals (rename_i ha heq; subst heq; exact ha)
  have hp : r.payload.size ≤ b.size := by
    apply Except.of_eq_wp h (fun x => ∀ r, x = .ok r → r.payload.size ≤ b.size) _ r rfl
    vcgen [parse, parseOptions_spec _ _ hacc]
    all_goals (try simp_all)
    all_goals (rename_i heq; subst heq; simp only [ByteArray.size_extract]; omega)
  simp only [received, hw, Bool.true_and, decide_eq_true_eq]
  omega

end Smollet.Wire.TcpRepr

namespace Smollet.TCP

open Smollet.Wire
open Std.Net (IPAddr)

namespace Socket

/-! ## Steps -/

/-- `s'` is what one engine step makes of `s`. -/
inductive Step : Socket → Socket → Prop where
  | process {s : Socket} {cx : Context} {src dst : IPAddr} {repr : TcpRepr} :
      s.accepts src dst repr → repr.received → Step s (s.process cx src dst repr).1
  | prepare {s : Socket} {cx : Context} : Step s (s.prepare cx).1
  | dispatch {s : Socket} {cx : Context} : Step s (s.dispatch cx).1
  | listen {s s' : Socket} {ep : ListenEndpoint} : s.listen ep = .ok s' → Step s s'
  | connect {s s' : Socket} {cx : Context} {remote : Endpoint} {localEp : ListenEndpoint} :
      s.connect cx remote localEp = .ok s' → Step s s'
  /-- smoltcp's `reset` is private, but its tests call it, and so do the
  replayed vectors. -/
  | reset {s : Socket} : Step s s.reset
  | close {s : Socket} : Step s s.close
  | abort {s : Socket} : Step s s.abort
  | sendSlice {s s' : Socket} {data : ByteArray} {n : Nat} :
      s.sendSlice data = .ok (s', n) → Step s s'
  | recv {α : Type} {s s' : Socket} {f : ByteArray → Nat × α} {a : α} :
      s.recv f = .ok (s', a) → Step s s'
  | recvSlice {s s' : Socket} {n : Nat} {data : ByteArray} :
      s.recvSlice n = .ok (s', data) → Step s s'
  | setTimeout {s : Socket} {d : Option Duration} : Step s (s.setTimeout d)
  | setAckDelay {s : Socket} {d : Option Duration} : Step s (s.setAckDelay d)
  | setNagleEnabled {s : Socket} {enabled : Bool} : Step s (s.setNagleEnabled enabled)
  | setKeepAlive {s : Socket} {interval : Option Duration} : Step s (s.setKeepAlive interval)
  | setHopLimit {s : Socket} {hopLimit : Option UInt8} : Step s (s.setHopLimit hopLimit)
  | setCongestionControl {s : Socket} {c : CongestionControl} :
      Step s (s.setCongestionControl c)
  | setTimestamps {s : Socket} {enabled : Bool} : Step s (s.setTimestamps enabled)
  /-- Set the endpoint a closed socket will listen on, as
  `Smollet.Async.TCP.Server.bind` does to a listener's template, which is
  closed until it listens. smoltcp has no such call: its `listen` takes the
  endpoint. Only in CLOSED: in SYN-RECEIVED and SYN-SENT the endpoint says
  whether the connection came from a passive OPEN. -/
  | bind {s : Socket} {ep : ListenEndpoint} :
      s.state = .closed → Step s { s with listenEndpoint := ep }

/-- `P` holds of every socket a step makes from one where it holds. -/
def Preserves (P : Socket → Prop) : Prop := ∀ {s s' : Socket}, Step s s' → P s → P s'

/-! ## Taking `process` apart -/

/-- `process` ends with the outcome its phases return or throw, so a
property of every such outcome is one of `process`'s. -/
theorem process_of_wp {s : Socket} {cx : Context} {src dst : IPAddr} {repr : TcpRepr}
    (P : Outcome → Prop) (hwp : wp (s.processPhases cx src dst repr) P P) :
    P (s.process cx src dst repr) := by
  have := Except.of_eq_wp (rfl : s.processPhases cx src dst repr = _)
    (fun r => P (match r with | .ok o | .error o => o)) hwp
  unfold process
  revert this
  generalize s.processPhases cx src dst repr = r
  cases r <;> exact id

/-- The control `transition` sees: PSH removed, and a FIN removed unless it lies
at RCV.NXT once the text kept is queued. -/
def takenControl (s : Socket) (repr : TcpRepr) (payload : ByteArray) (offset : Nat) : Control :=
  if repr.control.quashPsh == .fin && !s.finInOrder repr payload offset then .none
  else repr.control.quashPsh

theorem takenControl_rst {s : Socket} {repr : TcpRepr} {payload : ByteArray} {offset : Nat}
    (h : repr.control = .rst) : s.takenControl repr payload offset = .rst := by
  simp [takenControl, h, Control.quashPsh]

/-- `process` ends in one of its phases, so what holds of each phase's outcome
holds of `process`'s. Unlike `process_of_wp` it leaves the phases whole. -/
theorem process_cases {s : Socket} {cx : Context} {src dst : IPAddr} {repr : TcpRepr}
    (P : Outcome → Prop)
    (hcheck : ∀ o, s.checkAck cx src dst repr = .error o → P o)
    (htrim : s.checkAck cx src dst repr = .ok () →
      ∀ o, s.trimToWindow cx src dst repr = .error o → P o)
    (htrans : s.checkAck cx src dst repr = .ok () →
      ∀ s' p off, s.trimToWindow cx src dst repr = .ok (s', p, off) →
        match s'.transition cx src dst repr (s'.takenControl repr p off) (s'.ackedBy repr).ofFin with
        | .error o => P o
        | .ok t =>
          let u := (t.takeAck cx repr (s'.ackedBy repr).len).updateTimers cx repr
            (s'.ackedBy repr).len (s'.ackedBy repr).all
          if s'.challengedInLastAck (s'.ackedBy repr) then P (u.challengeAckReply cx src dst repr)
          else if s'.finAfterGap repr p off then P (u.ackReply cx src dst repr)
          else P (u.receive cx src dst repr p off)) :
    P (s.process cx src dst repr) := by
  unfold process processPhases
  revert hcheck htrim htrans
  cases s.checkAck cx src dst repr with
  | error o => intro h _ _; exact h o rfl
  | ok _ =>
    cases s.trimToWindow cx src dst repr with
    | error o => intro _ h _; exact h rfl o rfl
    | ok r =>
      obtain ⟨s', p, off⟩ := r
      intro _ _ h
      replace h := h rfl s' p off rfl
      simp only [takenControl] at h
      simp only [bind, Except.bind, pure, Except.pure]
      revert h
      generalize s'.transition cx src dst repr _ _ = r
      cases r with
      | error o => exact id
      | ok t =>
        dsimp only
        split
        · exact id
        · split <;> exact id

end Socket

end Smollet.TCP
