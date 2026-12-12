import Mochi.Link.Stream

/-!
# Proofs for one stream (`Spec` §1): time

A good period starts at `T0`. `Clock` says time never passes a timer set
in the period (a timer overdue at `T0` holds time at `T0` until it fires).

* `latency`: `Lat` says the run is in one of three phases: the receiver
  already has everything written at `T0`; or the sender knows the current
  incarnation and will retransmit, or has retransmitted, early enough; or the
  current incarnation's ack is on its way early enough.
* `good_no_loss`: `Hear` says the sender will hear an ack within `rto + d`
  of the last one, once the first ack of the period has arrived.
* `good_live`: overdue work can always be done, then time advances.
-/

namespace Mochi.Link

theorem step_cfg {α} {D} {s s' : Stream α} (h : Step D s s') : s'.cfg = s.cfg := by
  cases h with
  | deliver i hlt =>
    show (s.recv (s.wire[i]'hlt).f).cfg = s.cfg
    generalize (s.wire[i]'hlt).f = f
    cases f <;> rfl
  | _ => rfl

theorem step_weaken {α} {d} {s s' : Stream α} (h : Step (some d) s s') : Step none s s' := by
  cases h with
  | write a t hw => exact Step.write a t hw
  | send off len due h1 h2 hd => exact Step.send off len due h1 h2 trivial
  | fire due hd => exact Step.fire due trivial
  | ack due hd => exact Step.ack due trivial
  | deliver i hlt => exact Step.deliver i hlt
  | tick t ht => exact Step.tick t ht
  | drop _ _ hD => cases hD
  | dup _ _ hD => cases hD
  | freeze _ hD => cases hD
  | clientRestart hD => cases hD
  | daemonRestart hD => cases hD

theorem good_reach {α} {d} {s s' : Stream α} (h : Reachable s) (hg : Good d s s') : Reachable s' := by
  induction hg with
  | refl => exact h
  | step hs _ ih =>
    apply ih
    obtain ⟨h1, h2, h3⟩ := h
    have hc := step_cfg hs
    refine ⟨hc ▸ h1, hc ▸ h2, ?_⟩
    rw [hc]
    exact star_trans' h3 (Star.step (step_weaken hs) (Star.refl _))
where
  star_trans' {σ} {r : σ → σ → Prop} {a b c : σ} (h1 : Star r a b) (h2 : Star r b c) : Star r a c := by
    induction h1 with
    | refl => exact h2
    | step x _ ih => exact Star.step x (ih h2)

/-- What a good step keeps: the receiver's incarnation and `prev`; `next`,
`hi` and `now` only grow. -/
theorem good_step_mono {α} {d} {s s' : Stream α} (h : Step (some d) s s') :
    s'.rx.inc = s.rx.inc ∧ s'.rx.prev = s.rx.prev ∧ s.rx.next ≤ s'.rx.next ∧ s.tx.hi ≤ s'.tx.hi ∧
      s.now ≤ s'.now ∧ s'.cfg = s.cfg := by
  cases h with
  | write a t hw =>
    refine ⟨rfl, rfl, Nat.le_refl _, ?_, Nat.le_refl _, rfl⟩
    unfold Tx.write at hw
    split at hw
    · cases hw; simp [Tx.hi]
    · split at hw
      · cases hw; simp [Tx.hi]
      · split at hw
        · cases hw; simp [Tx.hi]
        · cases hw
  | send => exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, rfl⟩
  | fire => exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, rfl⟩
  | ack => exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, rfl⟩
  | deliver i hlt =>
    generalize (s.wire[i]'hlt).f = f
    cases f with
    | ack inc n =>
      refine ⟨rfl, rfl, Nat.le_refl _, ?_, Nat.le_refl _, rfl⟩
      show s.tx.hi ≤ (Tx.recvAck s.now s.tx inc n).hi
      unfold Tx.recvAck; split <;> simp [Tx.hi]
    | data lo off bs =>
      show (s.rx.recvData lo off bs).inc = _ ∧ (s.rx.recvData lo off bs).prev = _ ∧ _ ≤ (s.rx.recvData lo off bs).next ∧ _
      rw [recvData_eq]
      refine ⟨?_, ?_, ?_, Nat.le_refl _, Nat.le_refl _, rfl⟩
      · unfold dataStep gapStep; split <;> split <;> rfl
      · unfold dataStep gapStep; split <;> split <;> rfl
      · unfold dataStep gapStep
        split <;> split <;> simp_all <;> omega
  | tick t ht => exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, by simp, rfl⟩
  | drop _ _ hD => cases hD
  | dup _ _ hD => cases hD
  | freeze _ hD => cases hD
  | clientRestart hD => cases hD
  | daemonRestart hD => cases hD

/-- Time never passes a timer set in the period. -/
def Clock {α} (T0 : Nat) (s : Stream α) : Prop :=
  T0 ≤ s.now ∧ s.now ≤ max s.tx.rtxAt T0 ∧ s.now ≤ max s.rx.ackAt T0

theorem clock_step {α} {d T0} {s s' : Stream α} (hc : Clock T0 s) (h : Step (some d) s s') : Clock T0 s' := by
  obtain ⟨c1, c2, c3⟩ := hc
  cases h with
  | write a t hw =>
    unfold Tx.write at hw
    split at hw
    · cases hw; exact ⟨c1, c2, c3⟩
    · split at hw
      · cases hw; exact ⟨c1, c2, c3⟩
      · split at hw
        · cases hw; exact ⟨c1, c2, c3⟩
        · cases hw
  | send => exact ⟨c1, c2, c3⟩
  | fire => refine ⟨c1, ?_, c3⟩; simp [Stream.post]; omega
  | ack => refine ⟨c1, c2, ?_⟩; simp [Stream.post]; omega
  | deliver i hlt =>
    generalize (s.wire[i]'hlt).f = f
    cases f with
    | ack inc n =>
      refine ⟨c1, ?_, c3⟩
      simp [Stream.recv, Tx.recvAck]; split <;> simp_all
    | data lo off bs =>
      refine ⟨c1, c2, ?_⟩
      show s.now ≤ max (s.rx.recvData lo off bs).ackAt T0
      rw [recvData_eq]; unfold dataStep gapStep; split <;> split <;> simp_all
  | tick t ht =>
    obtain ⟨_, h2, h3⟩ := ht
    refine ⟨by simp; omega, by simp; omega, by simp; omega⟩
  | drop _ _ hD => cases hD
  | dup _ _ hD => cases hD
  | freeze _ hD => cases hD
  | clientRestart hD => cases hD
  | daemonRestart hD => cases hD

/-- A frame on the wire created in the good period: it arrives by `x`. -/
def Pending {α} (s : Stream α) (P : Frame α → Prop) (B : Nat) : Prop :=
  ∃ q ∈ s.wire, P q.f ∧ ∃ x, q.due = some x ∧ s.now ≤ x ∧ x ≤ B

theorem mem_erase_or {α} {l : List α} {i : Nat} (hi : i < l.length) {q : α} (h : q ∈ l) :
    q = l[i] ∨ q ∈ l.eraseIdx i := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 h
  by_cases e : j = i
  · subst e; left; rfl
  · right; exact List.mem_eraseIdx_iff_getElem.2 ⟨j, hj, e, rfl⟩


theorem pending_post {α} {s : Stream α} {P : Frame α → Prop} {B : Nat} (f : Frame α) (due : Option Nat)
    (h : Pending s P B) : Pending (s.post f due) P B := by
  obtain ⟨q, hq, hp, x, hx1, hx2, hx3⟩ := h
  exact ⟨q, by simp [Stream.post, hq], hp, x, hx1, hx2, hx3⟩

/-- A step preserving one predicate of all states along a run. -/
theorem star_inv {σ} {r : σ → σ → Prop} (P : σ → Prop) (hP : ∀ a b, P a → r a b → P b) :
    ∀ {a b}, Star r a b → P a → P b := by
  intro a b h
  induction h with
  | refl => exact id
  | step hs _ ih => exact fun ha => ih (hP _ _ ha hs)

/-! ## latency -/

def CoverF {α} (next H : Nat) : Frame α → Prop
  | .data lo off bs => off ≤ max next lo ∧ H ≤ off + bs.length
  | .ack _ _ => False

def AckF {α} (inc : Nat) : Frame α → Prop
  | .ack i _ => i = inc
  | .data _ _ _ => False

def Lat {α} (T0 H d : Nat) (s : Stream α) : Prop :=
  H ≤ s.tx.hi ∧
  (H ≤ s.rx.next ∨
   (s.tx.peer = s.rx.inc ∧ (s.tx.rtxAt + d ≤ T0 + 2 * (s.cfg.rto + d) ∨
      Pending s (CoverF s.rx.next H) (T0 + 2 * (s.cfg.rto + d)))) ∨
   (s.rx.ackAt ≤ T0 + s.cfg.rto ∨ Pending s (AckF s.rx.inc) (T0 + s.cfg.rto + d)))

theorem cover_delivers {α} {r : Rx α} {lo off H : Nat} {bs : List α} (hc : off ≤ max r.next lo)
    (hH : H ≤ off + bs.length) : H ≤ (r.recvData lo off bs).next := by
  rw [recvData_eq]
  have g : (gapStep r lo).next = max r.next lo := by
    unfold gapStep; split
    · show lo = max r.next lo; omega
    · show r.next = max r.next lo; omega
  unfold dataStep
  by_cases hc2 : off ≤ (gapStep r lo).next ∧ (gapStep r lo).next < off + bs.length
  · rw [if_pos hc2]; exact hH
  · rw [if_neg hc2]; omega

theorem cover_mono {α} {n n' H : Nat} (hn : n ≤ n') {f : Frame α} (h : CoverF n H f) : CoverF n' H f := by
  cases f with
  | data lo off bs => obtain ⟨h1, h2⟩ := h; exact ⟨by omega, h2⟩
  | ack => cases h

theorem write_fields {α} {c : Cfg} {now : Nat} {t t' : Tx α} {a : α} (h : Tx.write c now t a = some t') :
    t'.peer = t.peer ∧ t'.rtxAt = t.rtxAt ∧ t'.acked = t.acked ∧ t'.heard = t.heard ∧ t.hi ≤ t'.hi ∧
      (t'.lost = t.lost ∨ (c.grace ≤ now - t.heard ∧ ∃ e, t'.lost = t.lost ++ [e] ∧ e.time = now)) := by
  unfold Tx.write at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl, rfl, by simp [Tx.hi], Or.inl rfl⟩
  · split at h
    · cases h; exact ⟨rfl, rfl, rfl, rfl, by simp [Tx.hi], Or.inl rfl⟩
    · split at h
      · rename_i hg; cases h; exact ⟨rfl, rfl, rfl, rfl, by simp [Tx.hi], Or.inr ⟨hg.2, _, rfl, rfl⟩⟩
      · cases h

theorem pending_mono {α} {s s' : Stream α} {P P' : Frame α → Prop} {B : Nat}
    (hw : ∀ q ∈ s.wire, q ∈ s'.wire) (hn : s'.now = s.now) (hP : ∀ f, P f → P' f)
    (h : Pending s P B) : Pending s' P' B := by
  obtain ⟨q, hq, hp, x, hx1, hx2, hx3⟩ := h
  exact ⟨q, hw q hq, hP _ hp, x, hx1, by rw [hn]; exact hx2, hx3⟩

/-- Lat is kept by a step that leaves the receiver, the clock, the peer and
the retransmit timer alone and only adds frames. -/
theorem lat_congr {α} {T0 H d : Nat} {s s' : Stream α} (hl : Lat T0 H d s)
    (hc : s'.cfg = s.cfg) (hr : s'.rx = s.rx) (hn : s'.now = s.now) (hp : s'.tx.peer = s.tx.peer)
    (ht : s'.tx.rtxAt = s.tx.rtxAt) (hh : s.tx.hi ≤ s'.tx.hi) (hw : ∀ q ∈ s.wire, q ∈ s'.wire) :
    Lat T0 H d s' := by
  obtain ⟨hH, hl⟩ := hl
  refine ⟨Nat.le_trans hH hh, ?_⟩
  rw [hc, hr, hp, ht]
  rcases hl with h0 | ⟨hpe, h1 | h1⟩ | h2 | h2
  · exact Or.inl h0
  · exact Or.inr (Or.inl ⟨hpe, Or.inl h1⟩)
  · exact Or.inr (Or.inl ⟨hpe, Or.inr (pending_mono hw hn (fun _ h => h) h1)⟩)
  · exact Or.inr (Or.inr (Or.inl h2))
  · exact Or.inr (Or.inr (Or.inr (pending_mono hw hn (fun _ h => h) h2)))

theorem lat_step {α} {T0 H d : Nat} {s s' : Stream α} (hi : SInv s) (hc : Clock T0 s) (hl : Lat T0 H d s)
    (h : Step (some d) s s') : Lat T0 H d s' := by
  obtain ⟨c1, c2, c3⟩ := hc
  cases h with
  | write a t hw =>
    obtain ⟨f1, f2, -, -, f5, -⟩ := write_fields hw
    exact lat_congr hl rfl rfl rfl f1 f2 f5 (fun q hq => hq)
  | send off len due h1' h2' hd =>
    exact lat_congr hl rfl rfl rfl rfl rfl (Nat.le_refl _) (fun q hq => by simp [Stream.post, hq])
  | fire due hd =>
    simp only [DueOk] at hd; subst hd
    obtain ⟨hH, hl⟩ := hl
    refine ⟨hH, ?_⟩
    dsimp only [Stream.post, Pending]
    have hw : ∀ q ∈ s.wire, q ∈ s.wire ++ [⟨s.tx.resend, some (s.now + d)⟩] := fun q hq => by simp [hq]
    rcases hl with h0 | ⟨hp, h1 | h1⟩ | h2 | ⟨q, hq, hp2, hx⟩
    · exact Or.inl h0
    · right; left
      refine ⟨hp, Or.inr ⟨⟨s.tx.resend, some (s.now + d)⟩, by simp, ?_, s.now + d, rfl, Nat.le_add_right _ _, ?_⟩⟩
      · show max s.tx.lo s.tx.acked ≤ max s.rx.next s.tx.lo ∧
          H ≤ max s.tx.lo s.tx.acked + (s.tx.written.drop (max s.tx.lo s.tx.acked)).length
        rw [List.length_drop]
        have := hi.acked_cur hp; have := hi.lo_hi; have := hi.acked_hi
        unfold Tx.hi at *
        constructor <;> omega
      · omega
    · obtain ⟨q, hq, hp2, hx⟩ := h1
      exact Or.inr (Or.inl ⟨hp, Or.inr ⟨q, hw q hq, hp2, hx⟩⟩)
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr ⟨q, hw q hq, hp2, hx⟩))
  | ack due hd =>
    simp only [DueOk] at hd; subst hd
    obtain ⟨hH, hl⟩ := hl
    refine ⟨hH, ?_⟩
    dsimp only [Stream.post]
    rcases hl with h0 | ⟨hp, h1 | h1⟩ | h2 | h2
    · exact Or.inl h0
    · exact Or.inr (Or.inl ⟨hp, Or.inl h1⟩)
    · exact Or.inr (Or.inl ⟨hp, Or.inr (pending_mono (s := s) (fun q hq => by simp [hq]) rfl (fun _ h => h) h1)⟩)
    · right; right; right
      refine ⟨⟨.ack s.rx.inc s.rx.next, some (s.now + d)⟩, by simp [Stream.post], rfl, s.now + d, rfl, by simp [Stream.post], ?_⟩
      omega
    · exact Or.inr (Or.inr (Or.inr (pending_mono (s := s) (fun q hq => by simp [hq]) rfl (fun _ h => h) h2)))
  | deliver i hlt =>
    have hpk := hi.wire_ok _ (List.getElem_mem hlt)
    obtain ⟨hH, hl⟩ := hl
    have keep : ∀ {P : Frame α → Prop} {B : Nat}, Pending s P B →
        (P (s.wire[i]'hlt).f ∧ ∃ x, (s.wire[i]'hlt).due = some x ∧ s.now ≤ x ∧ x ≤ B) ∨
        ∃ q ∈ s.wire.eraseIdx i, P q.f ∧ ∃ x, q.due = some x ∧ s.now ≤ x ∧ x ≤ B := by
      intro P B ⟨q, hq, hp, x, hx1, hx2, hx3⟩
      rcases mem_erase_or hlt hq with e | e
      · subst e; exact Or.inl ⟨hp, x, hx1, hx2, hx3⟩
      · exact Or.inr ⟨q, e, hp, x, hx1, hx2, hx3⟩
    generalize hfe : (s.wire[i]'hlt).f = f at hpk keep
    cases f with
    | data lo off bs =>
      obtain ⟨k1, k2, k3, k4⟩ := hpk
      have mono : s.rx.next ≤ (s.rx.recvData lo off bs).next := by
        rw [recvData_eq]
        have G := gapStep_spec (OkGap s) s.tx.written s.rx lo hi.out_len hi.out_ag hi.gaps_pos hi.next_hi
          (fun p hp1 hp2 => by
            rcases k4 p hp2 with h | h | h
            · exact Or.inl h
            · omega
            · exact Or.inr h) k1
        have Dd := dataStep_spec (OkGap s) s.tx.written (gapStep s.rx lo) off bs G.2.2.1 G.2.2.2.1 G.2.2.2.2.1 G.2.1 k2 k3
        exact Nat.le_trans G.1 Dd.1
      have inc_eq : (s.rx.recvData lo off bs).inc = s.rx.inc := by
        rw [recvData_eq]; unfold dataStep gapStep; split <;> split <;> rfl
      have ack_eq : (s.rx.recvData lo off bs).ackAt = s.rx.ackAt := by
        rw [recvData_eq]; unfold dataStep gapStep; split <;> split <;> rfl
      refine ⟨hH, ?_⟩
      show H ≤ (s.rx.recvData lo off bs).next ∨
        (s.tx.peer = (s.rx.recvData lo off bs).inc ∧ (s.tx.rtxAt + d ≤ T0 + 2 * (s.cfg.rto + d) ∨
          ∃ q ∈ s.wire.eraseIdx i, CoverF (s.rx.recvData lo off bs).next H q.f ∧
            ∃ x, q.due = some x ∧ s.now ≤ x ∧ x ≤ T0 + 2 * (s.cfg.rto + d))) ∨
        ((s.rx.recvData lo off bs).ackAt ≤ T0 + s.cfg.rto ∨
          ∃ q ∈ s.wire.eraseIdx i, AckF (s.rx.recvData lo off bs).inc q.f ∧
            ∃ x, q.due = some x ∧ s.now ≤ x ∧ x ≤ T0 + s.cfg.rto + d)
      rw [inc_eq, ack_eq]
      rcases hl with h0 | ⟨hp, h1 | h1⟩ | h2 | h2
      · exact Or.inl (Nat.le_trans h0 mono)
      · exact Or.inr (Or.inl ⟨hp, Or.inl h1⟩)
      · rcases keep h1 with ⟨hc', _⟩ | ⟨q, hq, hp', hx⟩
        · exact Or.inl (cover_delivers hc'.1 hc'.2)
        · exact Or.inr (Or.inl ⟨hp, Or.inr ⟨q, hq, cover_mono mono hp', hx⟩⟩)
      · exact Or.inr (Or.inr (Or.inl h2))
      · rcases keep h2 with ⟨hc', _⟩ | hk
        · cases hc'
        · exact Or.inr (Or.inr (Or.inr hk))
    | ack inc n =>
      obtain ⟨k1, k2, k3⟩ := hpk
      have hrtx : (s.tx.recvAck s.now inc n).rtxAt = s.tx.rtxAt := by unfold Tx.recvAck; split <;> rfl
      have hhi : (s.tx.recvAck s.now inc n).hi = s.tx.hi := by unfold Tx.recvAck; split <;> rfl
      have hpeer : s.tx.peer = s.rx.inc → (s.tx.recvAck s.now inc n).peer = s.rx.inc := by
        intro hp; unfold Tx.recvAck; split
        · simp; omega
        · exact hp
      refine ⟨by show H ≤ (s.tx.recvAck s.now inc n).hi; rw [hhi]; exact hH, ?_⟩
      show H ≤ s.rx.next ∨
        ((s.tx.recvAck s.now inc n).peer = s.rx.inc ∧ ((s.tx.recvAck s.now inc n).rtxAt + d ≤ T0 + 2 * (s.cfg.rto + d) ∨
          ∃ q ∈ s.wire.eraseIdx i, CoverF s.rx.next H q.f ∧
            ∃ x, q.due = some x ∧ s.now ≤ x ∧ x ≤ T0 + 2 * (s.cfg.rto + d))) ∨
        (s.rx.ackAt ≤ T0 + s.cfg.rto ∨
          ∃ q ∈ s.wire.eraseIdx i, AckF s.rx.inc q.f ∧
            ∃ x, q.due = some x ∧ s.now ≤ x ∧ x ≤ T0 + s.cfg.rto + d)
      rw [hrtx]
      rcases hl with h0 | ⟨hp, h1 | h1⟩ | h2 | h2
      · exact Or.inl h0
      · exact Or.inr (Or.inl ⟨hpeer hp, Or.inl h1⟩)
      · rcases keep h1 with ⟨hc', _⟩ | hk
        · cases hc'
        · exact Or.inr (Or.inl ⟨hpeer hp, Or.inr hk⟩)
      · exact Or.inr (Or.inr (Or.inl h2))
      · rcases keep h2 with ⟨hc', x, hx1, hx2, hx3⟩ | hk
        · simp only [AckF] at hc'; subst hc'
          refine Or.inr (Or.inl ⟨?_, Or.inl ?_⟩)
          · unfold Tx.recvAck
            rw [if_pos ⟨by have := k2 rfl; have := hi.next_hi; omega, hi.peer_inc⟩]
          · have := hi.rtx; omega
        · exact Or.inr (Or.inr (Or.inr hk))
  | tick t ht =>
    obtain ⟨hw, _, _⟩ := ht
    obtain ⟨hH, hl⟩ := hl
    have tp : ∀ {P : Frame α → Prop} {B : Nat}, Pending s P B → Pending { s with now := s.now + t } P B := by
      intro P B ⟨q, hq, hp, x, hx1, hx2, hx3⟩
      exact ⟨q, hq, hp, x, hx1, hw q hq x hx1, hx3⟩
    refine ⟨hH, ?_⟩
    rcases hl with h0 | ⟨hp, h1 | h1⟩ | h2 | h2
    · exact Or.inl h0
    · exact Or.inr (Or.inl ⟨hp, Or.inl h1⟩)
    · exact Or.inr (Or.inl ⟨hp, Or.inr (tp h1)⟩)
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr (tp h2)))
  | drop _ _ hD => cases hD
  | dup _ _ hD => cases hD
  | freeze _ hD => cases hD
  | clientRestart hD => cases hD
  | daemonRestart hD => cases hD


theorem Stream.latency {α} {s s' : Stream α} {d : Nat} (h : Reachable s) (hg : Good d s s')
    (ht : s.now + 2 * (s.cfg.rto + d) < s'.now) : s.tx.hi ≤ s'.rx.next := by
  let P := fun x : Stream α => SInv x ∧ Clock s.now x ∧ Lat s.now s.tx.hi d x ∧ x.cfg = s.cfg
  have hP : ∀ a b, P a → Step (some d) a b → P b := fun a b ⟨i1, i2, i3, i4⟩ hs =>
    ⟨sinv_step i1 hs, clock_step i2 hs, lat_step i1 i2 i3 hs, (step_cfg hs).trans i4⟩
  have h0 : P s := by
    have hi := sinv_reach h
    exact ⟨hi, ⟨Nat.le_refl _, by omega, by omega⟩, ⟨Nat.le_refl _, Or.inr (Or.inr (Or.inl hi.ackt))⟩, rfl⟩
  obtain ⟨_, ⟨_, c2, c3⟩, ⟨_, hl⟩, hc⟩ := star_inv P hP hg h0
  rw [hc] at hl
  rcases hl with h0 | ⟨_, h1 | ⟨q, _, _, x, _, hx2, hx3⟩⟩ | h2 | ⟨q, _, _, x, _, hx2, hx3⟩
  · exact h0
  · omega
  · omega
  · omega
  · omega

/-! ## good_no_loss -/

def Hear {α} (T0 d : Nat) (s : Stream α) : Prop :=
  (Pending s (AckF s.rx.inc) (s.tx.heard + s.cfg.rto + d) ∨ s.rx.ackAt ≤ s.tx.heard + s.cfg.rto) ∨
  s.rx.ackAt ≤ T0 + s.cfg.rto ∨ Pending s (AckF s.rx.inc) (T0 + s.cfg.rto + d)

theorem pending_bound {α} {s : Stream α} {P : Frame α → Prop} {B B' : Nat} (hb : B ≤ B') (h : Pending s P B) :
    Pending s P B' := by
  obtain ⟨q, hq, hp, x, hx1, hx2, hx3⟩ := h
  exact ⟨q, hq, hp, x, hx1, hx2, by omega⟩

theorem hear_congr {α} {T0 d : Nat} {s s' : Stream α} (hl : Hear T0 d s)
    (hc : s'.cfg = s.cfg) (hr : s'.rx = s.rx) (hn : s'.now = s.now) (hh : s'.tx.heard = s.tx.heard)
    (hw : ∀ q ∈ s.wire, q ∈ s'.wire) : Hear T0 d s' := by
  unfold Hear at *
  rw [hc, hr, hh]
  rcases hl with (h1 | h1) | h2 | h2
  · exact Or.inl (Or.inl (pending_mono hw hn (fun _ h => h) h1))
  · exact Or.inl (Or.inr h1)
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (pending_mono hw hn (fun _ h => h) h2))

theorem hear_step {α} {T0 d : Nat} {s s' : Stream α} (hi : SInv s) (hc : Clock T0 s) (hl : Hear T0 d s)
    (h : Step (some d) s s') : Hear T0 d s' := by
  obtain ⟨c1, c2, c3⟩ := hc
  cases h with
  | write a t hw =>
    obtain ⟨-, -, -, f4, -, -⟩ := write_fields hw
    exact hear_congr hl rfl rfl rfl f4 (fun q hq => hq)
  | send off len due h1' h2' hd => exact hear_congr hl rfl rfl rfl rfl (fun q hq => by simp [Stream.post, hq])
  | fire due hd => exact hear_congr hl rfl rfl rfl rfl (fun q hq => by simp [Stream.post, hq])
  | ack due hd =>
    simp only [DueOk] at hd; subst hd
    unfold Hear at hl ⊢
    dsimp only [Stream.post]
    have hw : ∀ q ∈ s.wire, q ∈ s.wire ++ [⟨.ack s.rx.inc s.rx.next, some (s.now + d)⟩] := fun q hq => by simp [hq]
    have fresh : ∀ B, s.now + d ≤ B → Pending { s with rx := { s.rx with ackAt := s.now + s.cfg.rto }, wire := s.wire ++ [⟨.ack s.rx.inc s.rx.next, some (s.now + d)⟩] } (AckF s.rx.inc) B :=
      fun B hB => ⟨⟨.ack s.rx.inc s.rx.next, some (s.now + d)⟩, by simp, rfl, s.now + d, rfl, Nat.le_add_right _ _, hB⟩
    rcases hl with (h1 | h1) | h2 | h2
    · exact Or.inl (Or.inl (pending_mono (s := s) hw rfl (fun _ h => h) h1))
    · by_cases hT : T0 ≤ s.rx.ackAt
      · exact Or.inl (Or.inl (fresh _ (by omega)))
      · exact Or.inr (Or.inr (fresh _ (by omega)))
    · exact Or.inr (Or.inr (fresh _ (by omega)))
    · exact Or.inr (Or.inr (pending_mono (s := s) hw rfl (fun _ h => h) h2))
  | deliver i hlt =>
    have hpk := hi.wire_ok _ (List.getElem_mem hlt)
    have keep : ∀ {P : Frame α → Prop} {B : Nat}, Pending s P B →
        P (s.wire[i]'hlt).f ∨ ∃ q ∈ s.wire.eraseIdx i, P q.f ∧ ∃ x, q.due = some x ∧ s.now ≤ x ∧ x ≤ B := by
      intro P B ⟨q, hq, hp, x, hx1, hx2, hx3⟩
      rcases mem_erase_or hlt hq with e | e
      · subst e; exact Or.inl hp
      · exact Or.inr ⟨q, e, hp, x, hx1, hx2, hx3⟩
    unfold Hear at hl
    generalize hfe : (s.wire[i]'hlt).f = f at hpk keep
    cases f with
    | data lo off bs =>
      have inc_eq : (s.rx.recvData lo off bs).inc = s.rx.inc := by
        rw [recvData_eq]; unfold dataStep gapStep; split <;> split <;> rfl
      have ack_eq : (s.rx.recvData lo off bs).ackAt = s.rx.ackAt := by
        rw [recvData_eq]; unfold dataStep gapStep; split <;> split <;> rfl
      show ((∃ q ∈ s.wire.eraseIdx i, AckF (s.rx.recvData lo off bs).inc q.f ∧ ∃ x, q.due = some x ∧ s.now ≤ x ∧
              x ≤ s.tx.heard + s.cfg.rto + d) ∨ (s.rx.recvData lo off bs).ackAt ≤ s.tx.heard + s.cfg.rto) ∨
        (s.rx.recvData lo off bs).ackAt ≤ T0 + s.cfg.rto ∨
        ∃ q ∈ s.wire.eraseIdx i, AckF (s.rx.recvData lo off bs).inc q.f ∧ ∃ x, q.due = some x ∧ s.now ≤ x ∧
          x ≤ T0 + s.cfg.rto + d
      rw [inc_eq, ack_eq]
      rcases hl with (h1 | h1) | h2 | h2
      · rcases keep h1 with h | h
        · cases h
        · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h1)
      · exact Or.inr (Or.inl h2)
      · rcases keep h2 with h | h
        · cases h
        · exact Or.inr (Or.inr h)
    | ack inc n =>
      obtain ⟨k1, k2, k3⟩ := hpk
      by_cases hacc : n ≤ s.tx.hi ∧ s.tx.peer ≤ inc
      · -- an accepted ack: the sender heard just now
        left; right
        show s.rx.ackAt ≤ (s.tx.recvAck s.now inc n).heard + s.cfg.rto
        unfold Tx.recvAck; rw [if_pos hacc]; exact hi.ackt
      · have hsame : s.tx.recvAck s.now inc n = s.tx := by unfold Tx.recvAck; rw [if_neg hacc]
        have cur : ¬ AckF s.rx.inc (Frame.ack (α := α) inc n) := by
          intro e; simp only [AckF] at e; subst e
          exact hacc ⟨by have := k2 rfl; have := hi.next_hi; omega, hi.peer_inc⟩
        show ((∃ q ∈ s.wire.eraseIdx i, AckF s.rx.inc q.f ∧ ∃ x, q.due = some x ∧ s.now ≤ x ∧
              x ≤ (s.tx.recvAck s.now inc n).heard + s.cfg.rto + d) ∨
              s.rx.ackAt ≤ (s.tx.recvAck s.now inc n).heard + s.cfg.rto) ∨
          s.rx.ackAt ≤ T0 + s.cfg.rto ∨
          ∃ q ∈ s.wire.eraseIdx i, AckF s.rx.inc q.f ∧ ∃ x, q.due = some x ∧ s.now ≤ x ∧ x ≤ T0 + s.cfg.rto + d
        rw [hsame]
        rcases hl with (h1 | h1) | h2 | h2
        · rcases keep h1 with h | h
          · exact absurd h cur
          · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h1)
        · exact Or.inr (Or.inl h2)
        · rcases keep h2 with h | h
          · exact absurd h cur
          · exact Or.inr (Or.inr h)
  | tick t ht =>
    obtain ⟨hw, _, _⟩ := ht
    have tp : ∀ {P : Frame α → Prop} {B : Nat}, Pending s P B → Pending { s with now := s.now + t } P B := by
      intro P B ⟨q, hq, hp, x, hx1, hx2, hx3⟩
      exact ⟨q, hq, hp, x, hx1, hw q hq x hx1, hx3⟩
    unfold Hear at hl ⊢
    rcases hl with (h1 | h1) | h2 | h2
    · exact Or.inl (Or.inl (tp h1))
    · exact Or.inl (Or.inr h1)
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (tp h2))
  | drop _ _ hD => cases hD
  | dup _ _ hD => cases hD
  | freeze _ hD => cases hD
  | clientRestart hD => cases hD
  | daemonRestart hD => cases hD

theorem hear_bound {α} {T0 d : Nat} {s : Stream α} (hc : Clock T0 s) (hl : Hear T0 d s)
    (ht : T0 + s.cfg.rto + d < s.now) : s.now ≤ s.tx.heard + s.cfg.rto + d := by
  obtain ⟨c1, c2, c3⟩ := hc
  rcases hl with (⟨q, _, _, x, _, hx2, hx3⟩ | h1) | h2 | ⟨q, _, _, x, _, hx2, hx3⟩
  · omega
  · omega
  · omega
  · omega

def NoLoss {α} (T0 d : Nat) (lost0 : List Drop) (s : Stream α) : Prop :=
  ∀ e ∈ s.tx.lost, e ∉ lost0 → e.time ≤ T0 + s.cfg.rto + d

theorem noloss_step {α} {T0 d : Nat} {lost0 : List Drop} {s s' : Stream α} (hi : SInv s) (hc : Clock T0 s)
    (hl : Hear T0 d s) (hn : NoLoss T0 d lost0 s) (hgr : s.cfg.rto + d < s.cfg.grace)
    (h : Step (some d) s s') : NoLoss T0 d lost0 s' := by
  have hcfg := step_cfg h
  have same : s'.tx.lost = s.tx.lost → NoLoss T0 d lost0 s' := fun e => by
    unfold NoLoss at *; rw [e, hcfg]; exact hn
  cases h with
  | write a t hw =>
    obtain ⟨-, -, -, -, -, hlost⟩ := write_fields hw
    rcases hlost with e | ⟨hg, e0, e1, e2⟩
    · exact same e
    · intro e he hne
      show e.time ≤ T0 + s.cfg.rto + d
      rw [show ({ s with tx := t } : Stream α).tx.lost = t.lost from rfl, e1] at he
      rcases List.mem_append.1 he with he | he
      · exact hn e he hne
      · simp at he; subst he
        rw [e2]
        by_cases hT : T0 + s.cfg.rto + d < s.now
        · have := hear_bound hc hl hT; have := hi.heard; omega
        · omega
  | send => exact same rfl
  | fire => exact same rfl
  | ack => exact same rfl
  | deliver i hlt =>
    apply same
    show (s.recv (s.wire[i]'hlt).f).tx.lost = s.tx.lost
    cases (s.wire[i]'hlt).f with
    | data => rfl
    | ack inc n => show (s.tx.recvAck s.now inc n).lost = _; unfold Tx.recvAck; split <;> rfl
  | tick => exact same rfl
  | drop _ _ hD => cases hD
  | dup _ _ hD => cases hD
  | freeze _ hD => cases hD
  | clientRestart hD => cases hD
  | daemonRestart hD => cases hD

theorem Stream.good_no_loss {α} {s s' : Stream α} {d : Nat} (h : Reachable s) (hg : Good d s s')
    (hgr : s.cfg.rto + d < s.cfg.grace) :
    ∀ e ∈ s'.tx.lost, e ∉ s.tx.lost → e.time ≤ s.now + s.cfg.rto + d := by
  let P := fun x : Stream α => SInv x ∧ Clock s.now x ∧ Hear s.now d x ∧ NoLoss s.now d s.tx.lost x ∧ x.cfg = s.cfg
  have hP : ∀ a b, P a → Step (some d) a b → P b := fun a b ⟨i1, i2, i3, i4, i5⟩ hs =>
    ⟨sinv_step i1 hs, clock_step i2 hs, hear_step i1 i2 i3 hs,
     noloss_step i1 i2 i3 i4 (by rw [i5]; exact hgr) hs, (step_cfg hs).trans i5⟩
  have h0 : P s := by
    have hi := sinv_reach h
    exact ⟨hi, ⟨Nat.le_refl _, by omega, by omega⟩, Or.inr (Or.inl hi.ackt), fun e he hne => absurd he hne, rfl⟩
  obtain ⟨_, _, _, hn, hc⟩ := star_inv P hP hg h0
  intro e he hne
  have := hn e he hne
  rw [hc] at this; exact this


/-! ## good_live -/

def dueBy {α} (now : Nat) (p : Pkt α) : Bool :=
  match p.due with
  | some x => decide (x ≤ now)
  | none => false

def meas {α} (s : Stream α) : Nat :=
  2 * (if s.tx.rtxAt ≤ s.now then 1 else 0) + 2 * (if s.rx.ackAt ≤ s.now then 1 else 0) +
    (s.wire.filter (dueBy s.now)).length

theorem count_erase {β} (p : β → Bool) : ∀ (l : List β) (i : Nat) (hi : i < l.length), p (l[i]'hi) = true →
    ((l.eraseIdx i).filter p).length + 1 = (l.filter p).length := by
  intro l
  induction l with
  | nil => intro i hi; simp at hi
  | cons a l ih =>
    intro i hi hp
    cases i with
    | zero => simp at hp ⊢; rw [List.filter_cons_of_pos hp]; simp
    | succ i =>
      simp at hi hp
      have := ih i (by omega) hp
      simp only [List.eraseIdx_cons_succ, List.filter_cons]
      split <;> (try simp only [List.length_cons]) <;> omega

theorem count_append {β} (p : β → Bool) (l : List β) (a : β) :
    ((l ++ [a]).filter p).length ≤ (l.filter p).length + 1 := by
  rw [List.filter_append, List.length_append]
  have := List.length_filter_le p [a]
  simp at this ⊢; omega

theorem recv_timers {α} (s : Stream α) (f : Frame α) :
    (s.recv f).tx.rtxAt = s.tx.rtxAt ∧ (s.recv f).rx.ackAt = s.rx.ackAt ∧ (s.recv f).now = s.now ∧
      (s.recv f).tx.written = s.tx.written ∧ (s.recv f).cfg = s.cfg := by
  cases f with
  | ack inc n =>
    refine ⟨?_, rfl, rfl, ?_, rfl⟩
    · show (s.tx.recvAck s.now inc n).rtxAt = _; unfold Tx.recvAck; split <;> rfl
    · show (s.tx.recvAck s.now inc n).written = _; unfold Tx.recvAck; split <;> rfl
  | data lo off bs =>
    refine ⟨rfl, ?_, rfl, rfl, rfl⟩
    show (s.rx.recvData lo off bs).ackAt = _
    rw [recvData_eq]; unfold dataStep gapStep; split <;> split <;> rfl

theorem flush {α} (d : Nat) : ∀ (m : Nat) (x : Stream α), SInv x → 0 < x.cfg.rto → meas x = m →
    ∃ y, Good d x y ∧ y.now = x.now ∧ y.tx.written = x.tx.written ∧ y.cfg = x.cfg ∧ SInv y ∧ y.canWait 1 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro x hx hr hm
    by_cases h1 : x.tx.rtxAt ≤ x.now
    · let x1 : Stream α := { x.post x.tx.resend (some (x.now + d)) with tx := { x.tx with rtxAt := x.now + x.cfg.rto } }
      have st : Step (some d) x x1 := Step.fire _ rfl
      have hlt : meas x1 < m := by
        rw [← hm]; unfold meas
        have := count_append (dueBy x.now) x.wire ⟨x.tx.resend, some (x.now + d)⟩
        simp only [x1, Stream.post] at this ⊢
        have hh : ¬ (x.now + x.cfg.rto ≤ x.now) := by omega
        by_cases h2 : x.rx.ackAt ≤ x.now <;> simp only [hh, h1, h2, if_true, if_false] <;> omega
      obtain ⟨y, hy, e1, e2, e3, e4, e5⟩ := ih _ hlt x1 (sinv_step hx st) hr rfl
      exact ⟨y, Star.step st hy, e1, e2, e3, e4, e5⟩
    · by_cases h2 : x.rx.ackAt ≤ x.now
      · let x1 : Stream α := { x.post (.ack x.rx.inc x.rx.next) (some (x.now + d)) with rx := { x.rx with ackAt := x.now + x.cfg.rto } }
        have st : Step (some d) x x1 := Step.ack _ rfl
        have hlt : meas x1 < m := by
          rw [← hm]; unfold meas
          have := count_append (dueBy x.now) x.wire ⟨.ack x.rx.inc x.rx.next, some (x.now + d)⟩
          simp only [x1, Stream.post] at this ⊢
          have hh : ¬ (x.now + x.cfg.rto ≤ x.now) := by omega
          simp only [hh, h1, h2, if_true, if_false]
          omega
        obtain ⟨y, hy, e1, e2, e3, e4, e5⟩ := ih _ hlt x1 (sinv_step hx st) hr rfl
        exact ⟨y, Star.step st hy, e1, e2, e3, e4, e5⟩
      · by_cases h3 : ∃ i, ∃ hi : i < x.wire.length, dueBy x.now (x.wire[i]'hi) = true
        · obtain ⟨i, hi, hd⟩ := h3
          let x1 : Stream α := { x.recv (x.wire[i]'hi).f with wire := x.wire.eraseIdx i }
          have st : Step (some d) x x1 := Step.deliver i hi
          obtain ⟨t1, t2, t3, t4, t5⟩ := recv_timers x (x.wire[i]'hi).f
          have hlt : meas x1 < m := by
            rw [← hm]; unfold meas
            have := count_erase (dueBy x.now) x.wire i hi hd
            simp only [x1, t1, t2, t3]
            simp only [h1, h2, if_false]
            omega
          obtain ⟨y, hy, e1, e2, e3, e4, e5⟩ := ih _ hlt x1 (sinv_step hx st) (by simp only [x1, t5]; exact hr) rfl
          exact ⟨y, Star.step st hy, by rw [e1]; exact t3, by rw [e2]; exact t4, by rw [e3]; exact t5, e4, e5⟩
        · refine ⟨x, Star.refl _, rfl, rfl, rfl, hx, ?_, by omega, by omega⟩
          intro p hp y hy
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
          have := fun h => h3 ⟨i, hi, h⟩
          simp only [dueBy, hy] at this
          simp at this; omega

theorem Stream.good_live {α} {s : Stream α} {d : Nat} (h : Reachable s) (T : Nat) :
    ∃ s', Good d s s' ∧ s.now + T ≤ s'.now ∧ s'.tx.written = s.tx.written := by
  have hr := h.2.1
  have key : ∀ T (x : Stream α), SInv x → 0 < x.cfg.rto →
      ∃ y, Good d x y ∧ x.now + T ≤ y.now ∧ y.tx.written = x.tx.written := by
    intro T
    induction T with
    | zero => intro x _ _; exact ⟨x, Star.refl _, by omega, rfl⟩
    | succ T ih =>
      intro x hx hr
      obtain ⟨y, hy, e1, e2, e3, e4, e5⟩ := flush d _ x hx hr rfl
      have st : Step (some d) y { y with now := y.now + 1 } := Step.tick 1 e5
      obtain ⟨z, hz, f1, f2⟩ := ih { y with now := y.now + 1 } (sinv_step e4 st) (by simp; rw [e3]; exact hr)
      refine ⟨z, star_trans hy (Star.step st hz), ?_, by rw [f2]; exact e2⟩
      simp at f1; omega
  exact key T s (sinv_reach h) hr
where
  star_trans {σ} {r : σ → σ → Prop} {a b c : σ} (h1 : Star r a b) (h2 : Star r b c) : Star r a c := by
    induction h1 with
    | refl => exact h2
    | step x _ ih => exact Star.step x (ih h2)

end Mochi.Link
