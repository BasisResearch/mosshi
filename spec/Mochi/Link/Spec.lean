import Mochi.Link.Defs
import Mochi.Link.Send
import Mochi.Link.Life
import Mochi.Link.Timed

/-!
# The Cove link: statements (revision 2, after Kiran's review of D2)

`docs/link-protocol.md` is the design; this file is what it promises. The
definitions are in `Mochi.Link.Defs`; the proofs in `Send`, `Life`,
`Stream` and `Timed`. **Every statement here is proved** (no `sorry`; only
the standard axioms: `#print axioms`). It was written with `sorry`
obligations first (revisions 1 and 2, changes 80 and 91), brute-forced by
`tools/link_check.py`, which runs each statement on random schedules and
must reject the broken variants it lists, and then proved (L1).

Core Lean only; no Mochi imports.

Revision 2 adds what Kiran asked for: time (retransmit and keepalive timers,
the grace period, deadlines on frames, real-time bounds), client restarts,
host daemon restarts, sleep and hibernation, and the session lifecycle.
UDP is the carrier from the start: the network below may drop, duplicate,
reorder and delay datagrams, which is all the model assumes.

Sections:
1. **Stream.** One direction of one session, in time.
2. **Mux.** Many sessions on one link: round-robin and credit.
3. **Send.** The typed send and its submission acknowledgement.
4. **Idem.** The delivery core shared with `mochid`.
5. **Lifecycle.** Sessions across program exits, kills, host reboots, adoption.
-/

namespace Mochi.Link

/-! ## 1. One stream, in time -/

-- PROVED: the headline. Whatever the drops, duplicates, reorders,
-- delays, sleeps and daemon restarts, a reliable stream's receiver that has
-- not restarted has exactly the bytes written, once each, in order.
theorem reliable_exact {α} {s : Stream α} (h : Reachable s)
    (hm : s.cfg.policy = .reliable) (hr : s.rx.prev = 0) :
    s.rx.out = (s.tx.written.take s.rx.next).map Ev.data :=
  Stream.reliable_exact h hm hr

-- PROVED: nothing is skipped silently, in either policy: every
-- offset below `next` is the written byte, or inside an explicit gap over a
-- byte the sender dropped or that an earlier incarnation of the client had.
theorem delivered_agrees {α} {s : Stream α} (h : Reachable s) :
    (expand s.rx.out).length = s.rx.next ∧
      Agrees (fun i => i ∈ s.tx.lost.map Drop.off ∨ i < s.rx.prev) 0 (expand s.rx.out) s.tx.written :=
  Stream.delivered_agrees h

-- PROVED: a reliable stream never drops an unacked byte.
theorem reliable_no_loss {α} {s : Stream α} (h : Reachable s) (hm : s.cfg.policy = .reliable) :
    s.tx.lost = [] :=
  Stream.reliable_no_loss h hm

-- PROVED: a graced stream drops only after `grace` of silence.
theorem lost_after_grace {α} {s : Stream α} (h : Reachable s) : ∀ e ∈ s.tx.lost, s.cfg.grace ≤ e.quiet :=
  Stream.lost_after_grace h

/-- A graced stream blocks its writer only while the receiver is not yet
`grace` silent: the program is never stalled longer than that. -/
theorem no_stall {α} (c : Cfg) (now : Nat) (t : Tx α) (a : α) (hn : Tx.write c now t a = none) :
    c.policy = .reliable ∨ now - t.heard < c.grace := by
  unfold Tx.write at hn
  by_cases h1 : t.hi - t.lo < c.cap
  · simp [h1] at hn
  · by_cases h2 : t.lo < t.acked
    · simp [h1, h2] at hn
    · by_cases h3 : c.policy = .graced ∧ c.grace ≤ now - t.heard
      · simp [h1, h2, h3] at hn
      · cases hp : c.policy
        · exact Or.inl rfl
        · right
          rw [hp] at h3
          exact Nat.lt_of_not_le (fun hg => h3 ⟨rfl, hg⟩)

-- PROVED: acks never run ahead of delivery. An ack from the
-- current incarnation is at most its `next`; any ack at most what some
-- incarnation had.
theorem ack_sound {α} {s : Stream α} (h : Reachable s) :
    s.tx.lo ≤ s.tx.hi ∧ s.rx.next ≤ s.tx.hi ∧ s.tx.acked ≤ s.tx.hi ∧ s.tx.peer ≤ s.rx.inc ∧
      (s.tx.peer = s.rx.inc → s.tx.acked ≤ s.rx.next) ∧ s.tx.acked ≤ max s.rx.next s.rx.prev :=
  Stream.ack_sound h

-- PROVED: the retained buffer never exceeds its capacity.
theorem buffer_bounded {α} {s : Stream α} (h : Reachable s) : s.tx.hi - s.tx.lo ≤ s.cfg.cap :=
  Stream.buffer_bounded h

-- PROVED: within one client incarnation, a delivery is never retracted.
theorem out_monotone {α} {s s' : Stream α} (h : Reachable s) (hs : Step none s s')
    (hi : s'.rx.inc = s.rx.inc) : s.rx.out <+: s'.rx.out :=
  Stream.out_monotone hs hi

-- PROVED: the timers are never further away than `rto`.
theorem timers_bounded {α} {s : Stream α} (h : Reachable s) :
    s.tx.rtxAt ≤ s.now + s.cfg.rto ∧ s.rx.ackAt ≤ s.now + s.cfg.rto :=
  Stream.timers_bounded h

-- PROVED: real-time bound. Once the network is good (every
-- datagram delivered within `d`, no restarts), everything written before
-- is delivered once more than `2·(rto + d)` has passed: one ack round to tell the sender
-- where a (possibly restarted) client is, one retransmission.
theorem latency {α} {s s' : Stream α} {d : Nat} (h : Reachable s) (hg : Good d s s')
    (ht : s.now + 2 * (s.cfg.rto + d) < s'.now) : s.tx.hi ≤ s'.rx.next :=
  Stream.latency h hg ht

-- PROVED: the grace period only bites after real silence. If
-- `grace > rto + d`, a good period drops nothing after its first `rto + d`.
theorem good_no_loss {α} {s s' : Stream α} {d : Nat} (h : Reachable s) (hg : Good d s s')
    (hgr : s.cfg.rto + d < s.cfg.grace) :
    ∀ e ∈ s'.tx.lost, e ∉ s.tx.lost → e.time ≤ s.now + s.cfg.rto + d :=
  Stream.good_no_loss h hg hgr

-- PROVED: a good period can always run on (no deadlock), with
-- time advancing, so `latency` is never vacuous.
theorem good_live {α} {s : Stream α} {d : Nat} (h : Reachable s) (T : Nat) :
    ∃ s', Good d s s' ∧ s.now + T ≤ s'.now ∧ s'.tx.written = s.tx.written :=
  Stream.good_live h T

/-! ## 2. Many sessions on one link -/

-- PROVED: bounded waiting. A session that stays ready is served
-- within `n` turns, whatever the others do.
theorem rr_wait (n i rr : Nat) (hi : i < n) (rs : List (Nat → Bool))
    (hlen : n ≤ rs.length) (hready : ∀ r ∈ rs, r i = true) :
    some i ∈ (schedule n rr rs).take n :=
  Mux.rr_wait n i rr hi rs hlen hready

-- PROVED: a session never holds more than its window in flight.
theorem credit_bounded (w : Nat) {c : Credit} (h : Star CStep { win := w } c) :
    c.sent - c.acked ≤ w :=
  Mux.credit_bounded w h

/-! ## 3. Typed send with a submission acknowledgement -/

-- PROVED: `submitted` on the Mac means the harness accepted it.
theorem submitted_sound {s : Agent} (h : AReachable s) (id : Nat)
    (hc : lookup s.client id = some .submitted) : id ∈ s.accepted :=
  Send.submitted_sound h id hc

-- PROVED: `failed` means it was not, and never will be, accepted.
theorem failed_sound {s : Agent} (h : AReachable s) (id : Nat)
    (hc : lookup s.client id = some .failed ∨ lookup s.adapter id = some .failed) :
    id ∉ s.accepted ∧ ∀ s', Star AStep s s' → id ∉ s'.accepted :=
  Send.failed_sound h id hc

-- PROVED: retries, duplicates and crashes never submit twice.
theorem accepted_nodup {s : Agent} (h : AReachable s) : s.accepted.Nodup :=
  Send.accepted_nodup h

-- PROVED: nothing vanishes. Every message the Mac sent reaches a
-- final status through progress steps alone.
theorem no_vanish {s : Agent} (h : AReachable s) (id : Nat) (hs : lookup s.client id ≠ none) :
    ∃ s', Star ABenign s s' ∧ (lookup s'.client id = some .submitted ∨ lookup s'.client id = some .failed) :=
  Send.no_vanish h id hs

/-! ## 4. The shared core: idempotent requests -/

theorem Idem.handle_twice {K S R} (I : Idem K S R) (hI : I.Lawful) (k : K) (s : S) :
    I.handle k (I.handle k s).1 = I.handle k s := by
  unfold Idem.handle
  cases hf : I.find s k with
  | some r => simp [hf]
  | none => simp [hI k s hf]

/-! ## 5. Session lifecycle -/

-- PROVED: ids are never shared, so a session id names one
-- session for its whole life (and a reattach finds it).
theorem ids_unique {t : List Sess} (h : Star LStep [] t) : (t.map Sess.id).Nodup :=
  Life.ids_unique h

-- PROVED: a reboot resumes exactly the running `auto` sessions,
-- each as a new run of the same session.
theorem reboot_resumes {t t' : List Sess} (h : Star LStep [] t)
    (ht : t' = (t.map fun x => if x.life = .running then { x with life := .stopped } else x).map
      fun x => if x.life = .stopped ∧ x.auto then { x with life := .running, run := x.run + 1 } else x) :
    ∀ x ∈ t, x.life = .running → x.auto = true → { x with run := x.run + 1 } ∈ t' :=
  Life.reboot_resumes ht

end Mochi.Link
