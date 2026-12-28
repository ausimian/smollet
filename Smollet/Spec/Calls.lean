import Smollet.Spec.Rfc9293

/-!
# The user calls, computed

`Spec.next` lists successors, and a simulation proof shows that the one it
chose is listed. These lemmas give that for the user calls of §3.10.1 to
§3.10.6 and the user timeout, one for each call and class of states, so
that the proofs of `Smollet.TCP.Refinement.Calls` need not unfold `next`.
Those a relaxation allows are stated for any `rs` that holds it.
-/

namespace Smollet.Spec

variable {rs : List Relaxation} {t : Tcb} {now : Instant}

/-- One label, one step. -/
theorem Steps.single {l : Label} {t' : Tcb} (h : Step rs t l t') : Steps rs t [l] t' :=
  .cons h .nil

/-! ## OPEN (§3.10.1) -/

theorem step_openPassive {l : LocalSocket} (h : t.state = .closed) :
    Step rs t ⟨now, .openPassive l (.ok ())⟩ (Tcb.listening l t.owed) := by
  simp [Step, next, Tcb.openPassive, h]

theorem step_openPassive_illegal {l : LocalSocket} (h : t.state = .closed) :
    Step rs t ⟨now, .openPassive l (.error .connectionIllegal)⟩ t := by
  simp [Step, next, Tcb.openPassive, h]

theorem step_openPassive_exists {l : LocalSocket} (h : t.state ≠ .closed) :
    Step rs t ⟨now, .openPassive l (.error .connectionAlreadyExists)⟩ t := by
  cases hs : t.state <;> simp_all [Step, next, Tcb.openPassive]

theorem step_openActive {le r : Endpoint} {iss : SeqNum} (h : t.state = .closed) :
    Step rs t ⟨now, .openActive le (some r) iss (.ok ())⟩
      { state := .synSent, origin := .active,
        localSocket := { addr := some le.addr, port := le.port }, remote := some r,
        iss, sndUna := iss, sndNxt := iss, sndMss := defaultSendMss r.addr,
        owed := t.owed } := by
  simp [Step, next, Tcb.openActive, h]

theorem step_openActive_unspecified {le : Endpoint} {iss : SeqNum} (h : t.state = .closed) :
    Step rs t ⟨now, .openActive le none iss (.error .remoteSocketUnspecified)⟩ t := by
  simp [Step, next, Tcb.openActive, h]

theorem step_openActive_illegal {le : Endpoint} {r : Option Endpoint} {iss : SeqNum}
    (h : t.state = .closed) :
    Step rs t ⟨now, .openActive le r iss (.error .connectionIllegal)⟩ t := by
  simp [Step, next, Tcb.openActive, h]

/-- In LISTEN by `activeOpenInListenRefused` (ADR 0024). -/
theorem step_openActive_exists {le : Endpoint} {r : Option Endpoint} {iss : SeqNum}
    (hr : rs.contains .activeOpenInListenRefused = true) (h : t.state ≠ .closed) :
    Step rs t ⟨now, .openActive le r iss (.error .connectionAlreadyExists)⟩ t := by
  cases hs : t.state <;> simp_all [Step, next, Tcb.openActive]

/-! ## SEND (§3.10.2) -/

theorem step_send {data : List UInt8} (h : t.state = .established ∨ t.state = .closeWait)
    (hq : t.closeQueued = false) :
    Step rs t ⟨now, .send data (.ok ())⟩ { t with sendQueue := t.sendQueue ++ data } := by
  rcases h with h | h <;> simp [Step, next, Tcb.send, h, hq]

theorem step_send_noConnection {data : List UInt8} (h : t.state = .closed) :
    Step rs t ⟨now, .send data (.error .connectionDoesNotExist)⟩ t := by
  simp [Step, next, Tcb.send, h, Error.noConnection]

theorem step_send_unspecified {data : List UInt8} (h : t.state = .listen) :
    Step rs t ⟨now, .send data (.error .remoteSocketUnspecified)⟩ t := by
  simp [Step, next, Tcb.send, h]

/-- By `callsRefusedBeforeEstablished` (ADR 0025). -/
theorem step_send_refused {data : List UInt8}
    (hr : rs.contains .callsRefusedBeforeEstablished = true)
    (h : t.state = .synSent ∨ t.state = .synReceived ∧ t.closeQueued = false) :
    Step rs t ⟨now, .send data (.error .connectionIllegal)⟩ t := by
  rcases h with h | ⟨h, hq⟩ <;> simp_all [Step, next, Tcb.send]

theorem step_send_closing {data : List UInt8}
    (h : t.state = .finWait1 ∨ t.state = .finWait2 ∨ t.state = .closing ∨ t.state = .lastAck ∨
      t.state = .timeWait ∨ t.state = .synReceived ∧ t.closeQueued = true) :
    Step rs t ⟨now, .send data (.error .connectionClosing)⟩ t := by
  rcases h with h | h | h | h | h | ⟨h, hq⟩ <;> simp_all [Step, next, Tcb.send]

/-! ## RECEIVE (§3.10.3) -/

/-- The octets on hand: in ESTABLISHED, FIN-WAIT-1 and FIN-WAIT-2 perhaps
none, and later only while some remain. In CLOSING, LAST-ACK and TIME-WAIT
by `unreadOutlastsClose` (ADR 0022). -/
theorem step_receive {data rest : List UInt8}
    (hr : rs.contains .unreadOutlastsClose = true) (hd : t.received = data ++ rest)
    (h : (t.state = .established ∨ t.state = .finWait1 ∨ t.state = .finWait2) ∨
      (t.state = .closeWait ∨ t.state = .closing ∨ t.state = .lastAck ∨ t.state = .timeWait ∨
        t.state = .closed) ∧ t.received ≠ []) :
    Step rs t ⟨now, .receive (.ok data)⟩ { t with received := rest } := by
  have h1 : (data == t.received.take data.length) = true := by simp [hd]
  have h2 : t.received.drop data.length = rest := by simp [hd]
  rcases h with (h | h | h) | ⟨h | h | h | h | h, hne⟩ <;>
    simp only [Step, next, Tcb.receive, h, h1, h2, hr] <;>
    simp_all

theorem step_receive_noConnection (h : t.state = .closed) :
    Step rs t ⟨now, .receive (.error .connectionDoesNotExist)⟩ t := by
  simp [Step, next, Tcb.receive, h, Error.noConnection]

/-- By `callsRefusedBeforeEstablished` (ADR 0025). -/
theorem step_receive_refused (hr : rs.contains .callsRefusedBeforeEstablished = true)
    (h : t.state = .listen ∨ t.state = .synSent ∨ t.state = .synReceived) :
    Step rs t ⟨now, .receive (.error .connectionIllegal)⟩ t := by
  rcases h with h | h | h <;> simp_all [Step, next, Tcb.receive]

theorem step_receive_closing
    (h : t.state = .closing ∨ t.state = .lastAck ∨ t.state = .timeWait ∨
      t.state = .closeWait ∧ t.received = []) :
    Step rs t ⟨now, .receive (.error .connectionClosing)⟩ t := by
  rcases h with h | h | h | ⟨h, hq⟩ <;> simp_all [Step, next, Tcb.receive]

/-! ## CLOSE (§3.10.4) -/

theorem step_close_listen (h : t.state = .listen) :
    Step rs t ⟨now, .close (.ok ())⟩ t.deleted := by
  simp [Step, next, Tcb.close, h]

/-- By `resetOnAbandon` (ADR 0023). -/
theorem step_close_synSent (hr : rs.contains .resetOnAbandon = true) (h : t.state = .synSent) :
    Step rs t ⟨now, .close (.ok ())⟩ (t.oweReset t.sndNxt).deleted := by
  simp only [Step, next, Tcb.close, h, hr]; simp

/-- By `closeAfterSynAcked` (ADR 0014). -/
theorem step_close_synReceived (hr : rs.contains .closeAfterSynAcked = true)
    (h : t.state = .synReceived) :
    Step rs t ⟨now, .close (.ok ())⟩ { t with closeQueued := true } := by
  simp only [Step, next, Tcb.close, h, hr, Bool.true_or, ↓reduceIte]
  split
  · rename_i hq
    simp only [List.mem_singleton]
    cases t; simp_all
  · simp

theorem step_close_established (h : t.state = .established) :
    Step rs t ⟨now, .close (.ok ())⟩ { t with state := .finWait1 } := by
  simp [Step, next, Tcb.close, h]

theorem step_close_closeWait (h : t.state = .closeWait) :
    Step rs t ⟨now, .close (.ok ())⟩ { t with state := .lastAck } := by
  simp [Step, next, Tcb.close, h]

theorem step_close_finWait (h : t.state = .finWait1 ∨ t.state = .finWait2) :
    Step rs t ⟨now, .close (.ok ())⟩ t := by
  rcases h with h | h <;> simp [Step, next, Tcb.close, h]

theorem step_close_noConnection (h : t.state = .closed) :
    Step rs t ⟨now, .close (.error .connectionDoesNotExist)⟩ t := by
  simp [Step, next, Tcb.close, h, Error.noConnection]

theorem step_close_closing
    (h : t.state = .closing ∨ t.state = .lastAck ∨ t.state = .timeWait) :
    Step rs t ⟨now, .close (.error .connectionClosing)⟩ t := by
  rcases h with h | h | h <;> simp [Step, next, Tcb.close, h]

/-! ## ABORT (§3.10.5) -/

theorem step_abort_listen (hu : rs.contains .unreadOutlastsClose = true) (h : t.state = .listen) :
    Step rs t ⟨now, .abort (.ok ())⟩ t.deletedKeepingUnread := by
  simp only [Step, next, Tcb.abort, h, Tcb.deletedWith, hu]; simp

/-- With a remote socket: from SYN-RECEIVED to CLOSE-WAIT by the RFC, and
elsewhere by `resetOnAbandon` (ADR 0023). The unread octets are kept by
`unreadOutlastsClose` (ADR 0022). -/
theorem step_abort (hr : rs.contains .resetOnAbandon = true)
    (hu : rs.contains .unreadOutlastsClose = true) (hc : t.state ≠ .closed)
    (hl : t.state ≠ .listen) :
    Step rs t ⟨now, .abort (.ok ())⟩ (t.oweReset t.sndNxt).deletedKeepingUnread := by
  cases hs : t.state <;>
    simp only [Step, next, Tcb.abort, hs, Tcb.deletedWith, hu, hr, ↓reduceIte] <;> simp_all

theorem step_abort_noConnection (h : t.state = .closed) :
    Step rs t ⟨now, .abort (.error .connectionDoesNotExist)⟩ t := by
  simp [Step, next, Tcb.abort, h, Error.noConnection]

/-! ## STATUS (§3.10.6) and the user timeout (§3.10.8) -/

theorem step_status (h : t.state ≠ .closed) :
    Step rs t ⟨now, .status (.ok t.state)⟩ t := by
  simp [Step, next, Tcb.status, h]

theorem step_status_noConnection (h : t.state = .closed) :
    Step rs t ⟨now, .status (.error .connectionDoesNotExist)⟩ t := by
  simp [Step, next, Tcb.status, h, Error.noConnection]

/-- The RFC's: "flush all queues, ... delete the TCB". -/
theorem step_userTimeout : Step rs t ⟨now, .timeout .user⟩ t.deleted := by
  simp [Step, next, Tcb.timeout]

/-- By `resetOnAbandon` (ADR 0023) and `unreadOutlastsClose` (ADR 0022). -/
theorem step_userTimeout_reset (ha : rs.contains .resetOnAbandon = true)
    (hu : rs.contains .unreadOutlastsClose = true) :
    Step rs t ⟨now, .timeout .user⟩ (t.oweReset t.sndNxt).deletedKeepingUnread := by
  simp only [Step, next, Tcb.timeout, ha, hu]
  simp

theorem step_timeWait (h : t.state = .timeWait) (hn : t.timeWaitFrom + msl * 2 ≤ now) :
    Step rs t ⟨now, .timeout .timeWait⟩ t.deleted := by
  simp [Step, next, Tcb.timeout, h, hn]

end Smollet.Spec
