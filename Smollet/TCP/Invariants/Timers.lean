import Smollet.TCP.Frame
import Smollet.TCP.Invariants

/-!
# When the close and probe timers run

Every step keeps the close timer to TIME-WAIT and CLOSED
(`closeTimerMatchesState`), and the zero-window probe timer to a window of 0
(`probeTimerMatchesWindow`).

`prepare` goes by the timer alone in both cases. When the close timer expires, it
forgets the connection, whatever the state. When the probe timer expires, it
sends one octet past what the window allows, whatever the window.
-/

set_option experimental.vcgen true

namespace Smollet.TCP.Socket

open Smollet.Storage Smollet.Wire Std.WP
open Std.Net (IPAddr)

/-- Both invariants, as a proposition. -/
def TimerOk (s : Socket) : Prop :=
  (∀ e, s.timer = .close e → s.state = .closed ∨ s.state = .timeWait) ∧
    ∀ e d, s.timer = .zeroWindowProbe e d → s.remoteWinLen = 0

theorem timerOk_iff (s : Socket) :
    TimerOk s ↔ s.closeTimerMatchesState = true ∧ s.probeTimerMatchesWindow = true := by
  unfold TimerOk closeTimerMatchesState probeTimerMatchesWindow
  cases s.timer <;> simp [Timer.isZeroWindowProbe]

theorem TimerOk.congr {s t : Socket} (h : TimerOk s) (ht : t.timer = s.timer)
    (hs : t.state = s.state) (hw : t.remoteWinLen = s.remoteWinLen) : TimerOk t := by
  unfold TimerOk; rw [ht, hs, hw]; exact h

/-- A closed connection keeps its timer, which does nothing. -/
theorem TimerOk.closed {s t : Socket} (h : TimerOk s) (ht : t.timer = s.timer)
    (hs : t.state = .closed) (hw : t.remoteWinLen = s.remoteWinLen) : TimerOk t := by
  refine ⟨fun _ _ => .inl hs, ?_⟩
  rw [ht, hw]; exact h.2

theorem TimerOk.of_idle {s : Socket} {k : Option Instant} (h : s.timer = .idle k) : TimerOk s := by
  simp [TimerOk, h]

/-! ## A segment's arrival -/

section
variable {s : Socket} {cx : Context} {src dst : IPAddr} {repr : TcpRepr}

theorem ackReply_timerOk (h : TimerOk s) : TimerOk (s.ackReply cx src dst repr).1 :=
  h.congr rfl rfl rfl

theorem challengeAckReply_timerOk (h : TimerOk s) :
    TimerOk (s.challengeAckReply cx src dst repr).1 := by
  rw [challengeAckReply_fst]
  split
  · exact h
  · exact h.congr rfl rfl rfl

theorem receive_timerOk {payload : ByteArray} {offset : Nat} (h : TimerOk s) :
    TimerOk (s.receive cx src dst repr payload offset).1 := by
  unfold receive
  split
  · exact h
  split
  · exact ackReply_timerOk h
  dsimp only
  generalize (if _ != 0 then _ else _) = rx
  repeat' split
  all_goals first
    | exact h.congr rfl rfl rfl
    | exact ackReply_timerOk (h.congr rfl rfl rfl)

theorem Ends.timerOk {t : Socket} (he : Ends s cx src dst repr t) (h : TimerOk s) : TimerOk t := by
  cases he with
  | drop => exact h
  | challenge => exact challengeAckReply_timerOk h
  | ack => exact ackReply_timerOk h
  | challengeTimeWait hs => exact challengeAckReply_timerOk ⟨fun _ _ => .inr hs, nofun⟩
  | ackTimeWait hs => exact ackReply_timerOk ⟨fun _ _ => .inr hs, nofun⟩
  | leave hs =>
    unfold leaveSynReceived
    split
    · exact ⟨fun e he => by simpa [hs] using h.1 e he, h.2⟩
    · exact h.closed rfl rfl rfl
  | closed => exact h.closed rfl rfl rfl

theorem takeMss_timer : (s.takeMss repr).timer = s.timer := by
  unfold takeMss
  repeat' split
  all_goals rfl

/-- Only entering TIME-WAIT starts the close timer. -/
theorem transition_closeTimer {t : Socket} {c : Control} {f : Bool} (h : TimerOk s)
    (ht : s.transition cx src dst repr c f = .ok t) :
    ∀ e, t.timer = .close e → t.state = .closed ∨ t.state = .timeWait := by
  have h1 := h.1
  unfold transition at ht
  dsimp only at ht
  split at ht
  all_goals first
    | (cases ht; done)
    | cases ht
  all_goals (repeat' split)
  all_goals simp_all [takeSynOptions, takeMss_timer, Timer.setForIdle]

theorem takeAck_closeTimer {n : Nat}
    (h : ∀ e, s.timer = .close e → s.state = .closed ∨ s.state = .timeWait) :
    ∀ e, (s.takeAck cx repr n).timer = .close e →
      (s.takeAck cx repr n).state = .closed ∨ (s.takeAck cx repr n).state = .timeWait := by
  generalize hr : s.takeAck cx repr n = r
  apply Id.of_run_eq_wp hr
  vcgen [takeAck] <;> simp_all +zetaDelta [Timer.setForFastRetransmit]

/-- `updateTimers` stops the probe timer when the window is open, and starts it
only when the window is 0. -/
theorem updateTimers_timerOk {n : Nat} {all : Bool}
    (h : ∀ e, s.timer = .close e → s.state = .closed ∨ s.state = .timeWait) :
    TimerOk (s.updateTimers cx repr n all) := by
  generalize hr : s.updateTimers cx repr n all = r
  apply Id.of_run_eq_wp hr
  vcgen [updateTimers] <;>
    simp_all +zetaDelta [TimerOk, Timer.setForIdle, Timer.setForRetransmit,
      Timer.setForZeroWindowProbe, Timer.isZeroWindowProbe] <;> grind

theorem process_timerOk (h : TimerOk s) : TimerOk (s.process cx src dst repr).1 := by
  apply process_cases (fun o => TimerOk o.1)
  · exact fun o ho => (checkAck_ends ho).timerOk h
  · exact fun _ o ho => (trimToWindow_ends ho).timerOk h
  · intro _ s' p off ho
    obtain ⟨⟨last, rfl⟩, -⟩ := trimToWindow_ok ho
    have h' : TimerOk { s with localRxLastSeq := last } := h.congr rfl rfl rfl
    split
    · rename_i hx
      exact (transition_ends hx).timerOk h'
    · rename_i t hx
      have hu := updateTimers_timerOk (cx := cx) (repr := repr)
        (n := ({ s with localRxLastSeq := last }.ackedBy repr).len)
        (all := ({ s with localRxLastSeq := last }.ackedBy repr).all)
        (takeAck_closeTimer (cx := cx) (repr := repr)
          (n := ({ s with localRxLastSeq := last }.ackedBy repr).len) (transition_closeTimer h' hx))
      dsimp only
      split
      · exact challengeAckReply_timerOk hu
      split
      · exact ackReply_timerOk hu
      · exact receive_timerOk hu

end

/-! ## Sending -/

theorem runTimers_timerOk {s : Socket} {now : Instant} (h : TimerOk s) :
    TimerOk (s.runTimers now) := by
  rw [runTimers.eq_def] at *
  generalize hr : Id.run _ = r
  apply Id.of_run_eq_wp hr
  vcgen [runTimers] <;>
    simp_all +zetaDelta [TimerOk, Timer.setForIdle, Timer.setForZeroWindowProbe] <;> grind

/-- `prepare` leaves the socket alone, forgets the connection, or runs the
timers. -/
theorem prepare_fst_cases (s : Socket) (cx : Context) :
    (s.prepare cx).1 = s ∨ (s.prepare cx).1 = s.reset ∨ (s.prepare cx).1 = s.runTimers cx.now ∨
      (s.prepare cx).1 = (s.runTimers cx.now).reset := by
  generalize hr : s.prepare cx = r
  apply Id.of_run_eq_wp hr
  vcgen [prepare] <;> simp +zetaDelta only [true_or, or_true]

theorem prepare_timerOk {s : Socket} {cx : Context} (h : TimerOk s) :
    TimerOk (s.prepare cx).1 := by
  rcases s.prepare_fst_cases cx with h' | h' | h' | h' <;> rw [h']
  · exact h
  · exact .of_idle rfl
  · exact runTimers_timerOk h
  · exact .of_idle rfl

theorem afterSend_timerOk {s : Socket} {cx : Context} {sent : Sent} (h : TimerOk s) :
    TimerOk (s.afterSend cx sent) := by
  generalize hr : s.afterSend cx sent = r
  apply Id.of_run_eq_wp hr
  obtain ⟨h1, h2⟩ := h
  cases ht : s.timer <;>
    (vcgen [afterSend] <;>
      simp_all +zetaDelta [TimerOk, Timer.rewindKeepAlive, Timer.rewindZeroWindowProbe,
        Timer.setForRetransmit, Timer.isRetransmit])

theorem dispatch_timerOk {s : Socket} {cx : Context} (h : TimerOk s) :
    TimerOk (s.dispatch cx).1 := by
  have hp := prepare_timerOk (cx := cx) h
  unfold dispatch
  split
  · rename_i heq; rw [heq] at hp; exact afterSend_timerOk hp
  · rename_i heq; rw [heq] at hp; exact hp

/-! ## Every step -/

theorem close_timerOk {s : Socket} (h : TimerOk s) : TimerOk s.close := by
  have hc : TimerOk { s with timer := s.closeTimer } := by
    unfold closeTimer
    split
    · simp_all [TimerOk, Timer.setForZeroWindowProbe]
    · exact h
  unfold close
  split
  · exact h.closed rfl rfl rfl
  · exact h.closed rfl rfl rfl
  · exact h.congr rfl rfl rfl
  all_goals first
    | exact h
    | (rename_i hs
       refine ⟨fun e he => ?_, hc.2⟩
       have := hc.1 e he
       simp [hs] at this)

theorem Step.timerOk {s s' : Socket} (h : Step s s') (ho : TimerOk s) : TimerOk s' := by
  cases h with
  | process => exact process_timerOk ho
  | prepare => exact prepare_timerOk ho
  | dispatch => exact dispatch_timerOk ho
  | listen h => obtain ⟨_, rfl⟩ := listen_ok h; exact .of_idle rfl
  | connect h => obtain ⟨_, rfl⟩ := connect_ok h; exact .of_idle rfl
  | sendSlice h =>
    simp only [Socket.sendSlice] at h
    repeat' split at h
    all_goals (try cases h)
    all_goals first
      | exact ho.congr rfl rfl rfl
      | simp_all [TimerOk, Timer.setForZeroWindowProbe]
  | recv h => obtain ⟨_, rfl⟩ := recv_ok h; exact ho.congr rfl rfl rfl
  | recvSlice h => rw [recvSlice_ok h]; exact ho.congr rfl rfl rfl
  | reset => exact .of_idle rfl
  | close => exact close_timerOk ho
  | abort => exact ho.closed rfl rfl rfl
  | setKeepAlive =>
    simp only [Socket.setKeepAlive]
    split
    · cases ht : s.timer with
      | idle k => cases k <;> exact .of_idle (by simp [Timer.setKeepAlive]; rfl)
      | _ => exact ho.congr (by simp [ht, Timer.setKeepAlive]) rfl rfl
    · exact ho.congr rfl rfl rfl
  | setHopLimit => simp only [Socket.setHopLimit]; split <;> exact ho.congr rfl rfl rfl
  | setCongestionControl => rename_i c; cases c <;> exact ho.congr rfl rfl rfl
  | _ => exact ho.congr rfl rfl rfl

/-- Every step keeps the close timer to TIME-WAIT and CLOSED. -/
theorem Step.closeTimerMatchesState {s s' : Socket} (h : Step s s')
    (hc : s.closeTimerMatchesState) (hp : s.probeTimerMatchesWindow) : s'.closeTimerMatchesState :=
  ((timerOk_iff s').mp (h.timerOk ((timerOk_iff s).mpr ⟨hc, hp⟩))).1

/-- Every step keeps the zero-window probe timer to a window of 0. -/
theorem Step.probeTimerMatchesWindow {s s' : Socket} (h : Step s s')
    (hc : s.closeTimerMatchesState) (hp : s.probeTimerMatchesWindow) :
    s'.probeTimerMatchesWindow :=
  ((timerOk_iff s').mp (h.timerOk ((timerOk_iff s).mpr ⟨hc, hp⟩))).2

theorem new_closeTimerMatchesState (rx tx : Nat) : (new rx tx).closeTimerMatchesState := rfl

theorem new_probeTimerMatchesWindow (rx tx : Nat) : (new rx tx).probeTimerMatchesWindow := rfl

end Smollet.TCP.Socket
