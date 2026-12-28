import Smollet
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-!
# Axioms check

Fails the build if any declaration in the `Smollet` library depends on an
axiom other than `propext`, `Quot.sound` and `Classical.choice`. That rules
out `sorry` (`sorryAx`), `native_decide` and `bv_decide` (`Lean.ofReduceBool`
and per-proof native axioms) and any `axiom` declared in the project.

Every declaration is checked, not only the headline theorems, so nothing can
slip in through a helper lemma. The headline theorems are also listed by name,
so that renaming or deleting one breaks this check rather than going unnoticed.
-/

open Lean Elab Command

private def standardAxioms : List Name := [``propext, ``Quot.sound, ``Classical.choice]

/-- Check every declaration from a `Smollet.*` module, and that each named
headline theorem exists. -/
elab "#check_smollet_axioms " headlines:ident* : command => do
  let env ← getEnv
  let mut checked : Nat := 0
  let mut failures : Array MessageData := #[]
  for (name, _) in env.constants.toList do
    let some modIdx := env.getModuleIdxFor? name | continue
    let modName := env.header.moduleNames[modIdx.toNat]!
    unless (`Smollet).isPrefixOf modName do continue
    let axioms ← liftCoreM <| collectAxioms name
    checked := checked + 1
    let bad := axioms.filter (· ∉ standardAxioms)
    unless bad.isEmpty do
      failures := failures.push m!"{name} depends on {bad.toList}"
  for h in headlines do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo h
    let axioms ← liftCoreM <| collectAxioms n
    logInfo m!"{n}: {axioms.toList}"
  unless failures.isEmpty do
    throwError m!"non-standard axioms:{indentD (MessageData.joinSep failures.toList "\n")}"
  logInfo m!"checked {checked} declarations: only standard axioms"

#check_smollet_axioms
  Smollet.Checksum.verify_fill
  Smollet.Checksum.verify_fill_pseudo
  Smollet.Checksum.sumFrom_eq
  Smollet.SeqNum.slt_iff_dist
  Smollet.SeqNum.slt_trans
  Smollet.SeqNum.sle_trans
  Smollet.SeqNum.sgt_iff
  Smollet.SeqNum.sge_iff
  Smollet.Wire.Ipv4Repr.parse_emit
  Smollet.Wire.Ipv6Repr.parse_emit
  Smollet.Wire.Icmpv4Repr.parse_emit
  Smollet.Wire.Icmpv6Repr.parse_emit
  Smollet.Wire.Ipv6HopByHopRepr.parse_emit
  Smollet.Wire.TcpRepr.parse_emit
  Smollet.Wire.Ipv4Repr.parse_payload_size
  Smollet.Wire.Ipv6Repr.parse_payload_size
  Smollet.Wire.TcpRepr.received_of_parse
  Smollet.TCP.Socket.Step.buffersWellFormed
  Smollet.TCP.Socket.Step.rxBuffer_capacity
  Smollet.TCP.Socket.Step.txBuffer_capacity
  Smollet.TCP.Socket.Step.windowScalesInRange
  Smollet.TCP.Socket.Step.remoteMssInRange
  Smollet.TCP.Socket.Step.tupleMatchesState
  Smollet.TCP.Socket.Step.finMatchesState
  Smollet.TCP.Socket.Step.assemblerWellFormed
  Smollet.TCP.Socket.Step.receiveSequence
  Smollet.TCP.Socket.Step.sendSequence
  Smollet.TCP.Socket.Step.advertisedFitsBuffer
  Smollet.TCP.Socket.Step.assemblerFitsWindow
  Smollet.TCP.Socket.Step.sentFitsQueue
  Smollet.TCP.Socket.Step.maxSndWndInRange
  Smollet.TCP.Socket.Step.windowFitsScale
  Smollet.TCP.Socket.Step.heldBeforeEdge
  Smollet.TCP.Socket.Step.queuesMatchState
  Smollet.TCP.Socket.Step.passiveOpenAcked
  Smollet.TCP.Socket.Step.closeTimerMatchesState
  Smollet.TCP.Socket.Step.probeTimerMatchesWindow
  Smollet.TCP.Socket.Step.assembler_capacity
  Smollet.TCP.Socket.refines
  Smollet.TCP.Socket.refines_new
  Smollet.TCP.Socket.prepare_sendsQueuedData
  Smollet.TCP.Socket.prepare_idle
  Smollet.TCP.Socket.prepare_before_pollAt
  Smollet.Interface.prepare_of_wake_after
  Smollet.TCP.Socket.new_buffersWellFormed
  Smollet.TCP.Socket.new_windowScalesInRange
  Smollet.TCP.Socket.new_remoteMssInRange
  Smollet.TCP.Socket.new_tupleMatchesState
  Smollet.TCP.Socket.new_finMatchesState
  Smollet.TCP.Socket.new_assemblerWellFormed
  Smollet.TCP.Socket.new_receiveSequence
  Smollet.TCP.Socket.new_sendSequence
  Smollet.TCP.Socket.new_advertisedFitsBuffer
  Smollet.TCP.Socket.new_assemblerFitsWindow
  Smollet.TCP.Socket.new_sentFitsQueue
  Smollet.TCP.Socket.new_maxSndWndInRange
  Smollet.TCP.Socket.new_windowFitsScale
  Smollet.TCP.Socket.new_heldBeforeEdge
  Smollet.TCP.Socket.new_queuesMatchState
  Smollet.TCP.Socket.new_passiveOpenAcked
  Smollet.TCP.Socket.new_closeTimerMatchesState
  Smollet.TCP.Socket.new_probeTimerMatchesWindow
