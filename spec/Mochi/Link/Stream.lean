import Mochi.Link.Defs

/-!
# Proofs for one stream (`Spec` §1): safety

`SInv` holds in every reachable state. Its parts: the buffer bounds; acks in
the sender and on the wire never exceed what their incarnation had; every
offset below the sender's `lo` (and below the `lo` carried by any data frame
on the wire) is *gone*: dropped, already delivered to this incarnation, or
had by an earlier one; data frames carry true slices of `written`; and the
receiver's output agrees position by position with `written`, gaps only over
dropped bytes or bytes an earlier incarnation had.
-/

namespace Mochi.Link

/-! ## List facts -/

theorem expand_append {α} (u v : List (Ev α)) : expand (u ++ v) = expand u ++ expand v := by
  induction u with
  | nil => rfl
  | cons e u ih => cases e <;> simp [expand, ih]

theorem expand_map_data {α} (l : List α) : expand (l.map Ev.data) = l.map some := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [expand, ih]

theorem expand_gap {α} (n : Nat) : expand [(Ev.gap n : Ev α)] = List.replicate n none := by
  simp [expand]

/-- `Agrees`, position by position. -/
def AgreesAt {α} (ok : Nat → Prop) (v : List (Option α)) (w : List α) : Prop :=
  v.length ≤ w.length ∧ ∀ k, k < v.length → (∃ a, v[k]? = some (some a) ∧ w[k]? = some a) ∨ (v[k]? = some none ∧ ok k)

theorem agrees_iff {α} (ok : Nat → Prop) : ∀ (i : Nat) (v : List (Option α)) (w : List α),
    Agrees ok i v w ↔ AgreesAt (fun k => ok (i + k)) v w := by
  intro i v
  induction v generalizing i with
  | nil => intro w; simp [Agrees, AgreesAt]
  | cons x v ih =>
    intro w
    cases w with
    | nil => cases x <;> simp [Agrees, AgreesAt]
    | cons b w =>
      have hih := ih (i + 1) w
      cases x with
      | none =>
        simp only [Agrees, hih, AgreesAt, List.length_cons]
        constructor
        · rintro ⟨h0, hl, hk⟩
          refine ⟨by omega, fun k hk' => ?_⟩
          cases k with
          | zero => right; simpa using h0
          | succ k =>
            have := hk k (by omega)
            simpa [Nat.add_assoc, Nat.add_comm 1 k] using this
        · rintro ⟨hl, hk⟩
          refine ⟨?_, by omega, fun k hk' => ?_⟩
          · rcases hk 0 (by omega) with ⟨a, ha, _⟩ | ⟨_, h⟩
            · simp at ha
            · simpa using h
          · have := hk (k + 1) (by omega)
            simpa [Nat.add_assoc, Nat.add_comm 1 k] using this
      | some a =>
        simp only [Agrees, hih, AgreesAt, List.length_cons]
        constructor
        · rintro ⟨h0, hl, hk⟩
          refine ⟨by omega, fun k hk' => ?_⟩
          cases k with
          | zero => left; exact ⟨a, rfl, by simp [h0]⟩
          | succ k =>
            have := hk k (by omega)
            simpa [Nat.add_assoc, Nat.add_comm 1 k] using this
        · rintro ⟨hl, hk⟩
          refine ⟨?_, by omega, fun k hk' => ?_⟩
          · rcases hk 0 (by omega) with ⟨a', ha, hb⟩ | ⟨ha, _⟩
            · simp at ha hb; rw [ha, hb]
            · simp at ha
          · have := hk (k + 1) (by omega)
            simpa [Nat.add_assoc, Nat.add_comm 1 k] using this

theorem agreesAt_mono {α} {ok ok' : Nat → Prop} {v : List (Option α)} {w w' : List α}
    (h : AgreesAt ok v w) (hok : ∀ k, ok k → ok' k) (hw : w <+: w') : AgreesAt ok' v w' := by
  obtain ⟨hl, hk⟩ := h
  have hlen := hw.length_le
  refine ⟨by omega, fun k hk' => ?_⟩
  rcases hk k hk' with ⟨a, ha, hb⟩ | ⟨ha, ho⟩
  · left; refine ⟨a, ha, ?_⟩
    obtain ⟨t, rfl⟩ := hw
    rw [List.getElem?_append_left (by omega)]; exact hb
  · right; exact ⟨ha, hok k ho⟩

theorem agreesAt_append {α} {ok : Nat → Prop} {v u : List (Option α)} {w : List α}
    (h1 : AgreesAt ok v w)
    (h2 : v.length + u.length ≤ w.length)
    (hu : ∀ k, k < u.length → (∃ a, u[k]? = some (some a) ∧ w[v.length + k]? = some a) ∨
      (u[k]? = some none ∧ ok (v.length + k))) :
    AgreesAt ok (v ++ u) w := by
  refine ⟨by simp; omega, fun k hk => ?_⟩
  by_cases hkv : k < v.length
  · rw [List.getElem?_append_left hkv]; exact h1.2 k hkv
  · have hk' : k - v.length < u.length := by simp at hk; omega
    rw [List.getElem?_append_right (by omega)]
    have := hu (k - v.length) hk'
    have e : v.length + (k - v.length) = k := by omega
    rw [e] at this; exact this

/-! ## The invariant -/

/-- Offset `p` is gone from the sender's buffer legitimately. -/
def Gone {α} (s : Stream α) (p : Nat) : Prop :=
  p ∈ s.tx.lost.map Drop.off ∨ p < s.rx.next ∨ p < s.rx.prev

def PktOk {α} (s : Stream α) : Frame α → Prop
  | .data lo off bs => lo ≤ s.tx.hi ∧ off + bs.length ≤ s.tx.hi ∧
      bs = (s.tx.written.drop off).take bs.length ∧ ∀ p < lo, Gone s p
  | .ack inc n => inc ≤ s.rx.inc ∧ (inc = s.rx.inc → n ≤ s.rx.next) ∧ (inc < s.rx.inc → n ≤ s.rx.prev)

def OkGap {α} (s : Stream α) (i : Nat) : Prop := i ∈ s.tx.lost.map Drop.off ∨ i < s.rx.prev

structure SInv {α} (s : Stream α) : Prop where
  lo_hi : s.tx.lo ≤ s.tx.hi
  cap : s.tx.hi - s.tx.lo ≤ s.cfg.cap
  next_hi : s.rx.next ≤ s.tx.hi
  acked_hi : s.tx.acked ≤ s.tx.hi
  peer_inc : s.tx.peer ≤ s.rx.inc
  acked_cur : s.tx.peer = s.rx.inc → s.tx.acked ≤ s.rx.next
  acked_old : s.tx.peer < s.rx.inc → s.tx.acked ≤ s.rx.prev
  lo_ok : ∀ p < s.tx.lo, Gone s p
  wire_ok : ∀ q ∈ s.wire, PktOk s q.f
  out_len : (expand s.rx.out).length = s.rx.next
  out_ag : AgreesAt (OkGap s) (expand s.rx.out) s.tx.written
  gaps_pos : ∀ n, Ev.gap n ∈ s.rx.out → 0 < n
  rel : s.cfg.policy = .reliable → s.tx.lost = []
  quiet : ∀ e ∈ s.tx.lost, s.cfg.grace ≤ e.quiet
  rtx : s.tx.rtxAt ≤ s.now + s.cfg.rto
  ackt : s.rx.ackAt ≤ s.now + s.cfg.rto
  heard : s.tx.heard ≤ s.now

theorem sinv_init {α} (c : Cfg) : SInv (Stream.init (α := α) c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Stream.init, Tx.hi, expand, AgreesAt]


/-! ## The receiver's data step -/

theorem slice_get {α} {w : List α} {off : Nat} {bs : List α} (hs : bs = (w.drop off).take bs.length)
    (j : Nat) (hj : j < bs.length) : bs[j]? = w[off + j]? := by
  conv => lhs; rw [hs]
  rw [List.getElem?_take, if_pos hj, List.getElem?_drop]

def gapStep {α} (r : Rx α) (lo : Nat) : Rx α :=
  if r.next < lo then { r with next := lo, out := r.out ++ [Ev.gap (lo - r.next)] } else r

def dataStep {α} (r : Rx α) (off : Nat) (bs : List α) : Rx α :=
  if off ≤ r.next ∧ r.next < off + bs.length then
    { r with next := off + bs.length, out := r.out ++ (bs.drop (r.next - off)).map Ev.data }
  else r

theorem recvData_eq {α} (r : Rx α) (lo off : Nat) (bs : List α) :
    r.recvData lo off bs = dataStep (gapStep r lo) off bs := rfl

theorem gapStep_spec {α} (ok : Nat → Prop) (w : List α) (r : Rx α) (lo : Nat)
    (hlen : (expand r.out).length = r.next) (hag : AgreesAt ok (expand r.out) w)
    (hgp : ∀ n, Ev.gap n ∈ r.out → 0 < n) (hnw : r.next ≤ w.length)
    (hgone : ∀ p, r.next ≤ p → p < lo → ok p) (hlo : lo ≤ w.length) :
    let r1 := gapStep r lo
    r.next ≤ r1.next ∧ r1.next ≤ w.length ∧ (expand r1.out).length = r1.next ∧
      AgreesAt ok (expand r1.out) w ∧ (∀ n, Ev.gap n ∈ r1.out → 0 < n) ∧ r.out <+: r1.out ∧
      r1.inc = r.inc ∧ r1.prev = r.prev ∧ r1.ackAt = r.ackAt := by
  intro r1
  by_cases hl : r.next < lo
  · have e : r1 = { r with next := lo, out := r.out ++ [Ev.gap (lo - r.next)] } := by simp [r1, gapStep, hl]
    rw [e]
    refine ⟨by simp; omega, hlo, ?_, ?_, ?_, ⟨_, rfl⟩, rfl, rfl, rfl⟩
    · rw [expand_append, expand_gap]; simp; omega
    · rw [expand_append, expand_gap]
      refine agreesAt_append hag (by simp; omega) (fun k hk => ?_)
      right; simp at hk; refine ⟨by simp [hk], ?_⟩
      exact hgone _ (by omega) (by omega)
    · intro n hn; simp at hn
      rcases hn with hn | hn
      · exact hgp n hn
      · omega
  · have e : r1 = r := by simp [r1, gapStep, hl]
    rw [e]
    exact ⟨Nat.le_refl _, hnw, hlen, hag, hgp, List.prefix_refl _, rfl, rfl, rfl⟩

theorem dataStep_spec {α} (ok : Nat → Prop) (w : List α) (r : Rx α) (off : Nat) (bs : List α)
    (hlen : (expand r.out).length = r.next) (hag : AgreesAt ok (expand r.out) w)
    (hgp : ∀ n, Ev.gap n ∈ r.out → 0 < n) (hnw : r.next ≤ w.length)
    (hoff : off + bs.length ≤ w.length) (hs : bs = (w.drop off).take bs.length) :
    let r1 := dataStep r off bs
    r.next ≤ r1.next ∧ r1.next ≤ w.length ∧ (expand r1.out).length = r1.next ∧
      AgreesAt ok (expand r1.out) w ∧ (∀ n, Ev.gap n ∈ r1.out → 0 < n) ∧ r.out <+: r1.out ∧
      r1.inc = r.inc ∧ r1.prev = r.prev ∧ r1.ackAt = r.ackAt := by
  intro r1
  by_cases hc : off ≤ r.next ∧ r.next < off + bs.length
  · have e : r1 = { r with next := off + bs.length, out := r.out ++ (bs.drop (r.next - off)).map Ev.data } := by
      simp [r1, dataStep, hc]
    rw [e]
    obtain ⟨hc1, hc2⟩ := hc
    refine ⟨by simp; omega, hoff, ?_, ?_, ?_, ⟨_, rfl⟩, rfl, rfl, rfl⟩
    · rw [expand_append, expand_map_data]; simp; omega
    · rw [expand_append, expand_map_data]
      refine agreesAt_append hag (by simp; omega) (fun k hk => ?_)
      left
      simp at hk
      refine ⟨bs[r.next - off + k]'(by omega), ?_, ?_⟩
      · simp [List.getElem?_drop]
      · rw [hlen, ← List.getElem?_eq_getElem (by omega), slice_get hs _ (by omega)]
        congr 1; omega
    · intro n hn
      rcases List.mem_append.1 hn with hn | hn
      · exact hgp n hn
      · obtain ⟨_, _, hn⟩ := List.mem_map.1 hn; cases hn
  · have e : r1 = r := by simp [r1, dataStep, hc]
    rw [e]
    exact ⟨Nat.le_refl _, hnw, hlen, hag, hgp, List.prefix_refl _, rfl, rfl, rfl⟩


/-! ## Preservation -/

theorem prefix_append_one {α} (w : List α) (a : α) : w <+: w ++ [a] := ⟨_, rfl⟩

theorem slice_prefix {α} {w w' : List α} (hw : w <+: w') {off : Nat} {bs : List α}
    (hoff : off + bs.length ≤ w.length) (hs : bs = (w.drop off).take bs.length) :
    bs = (w'.drop off).take bs.length := by
  obtain ⟨t, rfl⟩ := hw
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  exact hs

/-- What a step that does not restart the client preserves of the
receiver's knowledge and the sender's log. -/
structure Grows {α} (s s' : Stream α) : Prop where
  w : s.tx.written <+: s'.tx.written
  lost : s.tx.lost <+: s'.tx.lost
  next : s.rx.next ≤ s'.rx.next
  prev : s.rx.prev = s'.rx.prev
  inc : s.rx.inc = s'.rx.inc

theorem gone_mono {α} {s s' : Stream α} (g : Grows s s') {p : Nat} (h : Gone s p) : Gone s' p := by
  rcases h with h | h | h
  · left; obtain ⟨t, ht⟩ := g.lost; rw [← ht]; simp at h ⊢; obtain ⟨x, hx, e⟩ := h; exact Or.inl ⟨x, hx, e⟩
  · right; left; exact Nat.lt_of_lt_of_le h g.next
  · right; right; rw [← g.prev]; exact h

theorem okgap_mono {α} {s s' : Stream α} (hl : s.tx.lost <+: s'.tx.lost) (hp : s.rx.prev ≤ s'.rx.prev)
    {p : Nat} (h : OkGap s p) : OkGap s' p := by
  rcases h with h | h
  · left; obtain ⟨t, ht⟩ := hl; rw [← ht]; simp at h ⊢; obtain ⟨x, hx, e⟩ := h; exact Or.inl ⟨x, hx, e⟩
  · right; omega

theorem pktok_mono {α} {s s' : Stream α} (g : Grows s s') {f : Frame α} (h : PktOk s f) : PktOk s' f := by
  have hl := g.w.length_le
  cases f with
  | data lo off bs =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨by simp [Tx.hi] at *; omega, by simp [Tx.hi] at *; omega, slice_prefix g.w h2 h3,
      fun p hp => gone_mono g (h4 p hp)⟩
  | ack inc n =>
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨by rw [← g.inc]; exact h1, fun e => ?_, fun e => ?_⟩
    · rw [← g.inc] at e; exact Nat.le_trans (h2 e) g.next
    · rw [← g.inc] at e; rw [← g.prev]; exact h3 e

theorem mem_eraseIdx {α} {l : List α} {i : Nat} {x : α} (h : x ∈ l.eraseIdx i) : x ∈ l :=
  (List.eraseIdx_sublist l i).subset h

theorem sinv_step {α} {D : Option Nat} {s s' : Stream α} (hi : SInv s) (h : Step D s s') : SInv s' := by
  cases h with
  | write a t hw =>
    unfold Tx.write at hw
    split at hw
    · rename_i hc
      cases hw
      have g : Grows s { s with tx := { s.tx with written := s.tx.written ++ [a] } } :=
        ⟨prefix_append_one _ _, List.prefix_refl _, Nat.le_refl _, rfl, rfl⟩
      refine ⟨?_, ?_, ?_, ?_, hi.peer_inc, hi.acked_cur, hi.acked_old, fun p hp => gone_mono g (hi.lo_ok p hp),
        fun q hq => pktok_mono g (hi.wire_ok q hq), hi.out_len,
        agreesAt_mono hi.out_ag (fun k hk => hk) (prefix_append_one _ _), hi.gaps_pos, hi.rel, hi.quiet, hi.rtx, hi.ackt, hi.heard⟩
      all_goals (have := hi.lo_hi; have := hi.next_hi; have := hi.acked_hi; simp [Tx.hi] at *; omega)
    · split at hw
      · rename_i hc hlt
        cases hw
        have g : Grows s { s with tx := { s.tx with written := s.tx.written ++ [a], lo := s.tx.lo + 1 } } :=
          ⟨prefix_append_one _ _, List.prefix_refl _, Nat.le_refl _, rfl, rfl⟩
        refine ⟨?_, ?_, ?_, ?_, hi.peer_inc, hi.acked_cur, hi.acked_old, fun p hp => ?_,
          fun q hq => pktok_mono g (hi.wire_ok q hq), hi.out_len,
          agreesAt_mono hi.out_ag (fun k hk => hk) (prefix_append_one _ _), hi.gaps_pos, hi.rel, hi.quiet, hi.rtx, hi.ackt, hi.heard⟩
        · have := hi.lo_hi; simp [Tx.hi] at *; omega
        · have := hi.cap; simp [Tx.hi] at *; omega
        · have := hi.next_hi; simp [Tx.hi] at *; omega
        · have := hi.acked_hi; simp [Tx.hi] at *; omega
        · simp at hp
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hp) with hp | hp
          · exact gone_mono g (hi.lo_ok p hp)
          · subst hp
            by_cases hpe : s.tx.peer = s.rx.inc
            · right; left; exact Nat.lt_of_lt_of_le hlt (hi.acked_cur hpe)
            · right; right; exact Nat.lt_of_lt_of_le hlt (hi.acked_old (Nat.lt_of_le_of_ne hi.peer_inc hpe))
      · split at hw
        · rename_i hc hlt hg
          cases hw
          have g : Grows s { s with tx := { s.tx with written := s.tx.written ++ [a], lo := s.tx.lo + 1, lost := s.tx.lost ++ [Drop.mk s.tx.lo s.now (s.now - s.tx.heard)] } } :=
            ⟨prefix_append_one _ _, prefix_append_one _ _, Nat.le_refl _, rfl, rfl⟩
          refine ⟨?_, ?_, ?_, ?_, hi.peer_inc, hi.acked_cur, hi.acked_old, fun p hp => ?_,
            fun q hq => pktok_mono g (hi.wire_ok q hq), hi.out_len,
            agreesAt_mono hi.out_ag (fun k hk => okgap_mono g.lost (Nat.le_refl _) hk) (prefix_append_one _ _),
            hi.gaps_pos, fun hr => ?_, fun e he => ?_, hi.rtx, hi.ackt, hi.heard⟩
          · have := hi.lo_hi; simp [Tx.hi] at *; omega
          · have := hi.cap; simp [Tx.hi] at *; omega
          · have := hi.next_hi; simp [Tx.hi] at *; omega
          · have := hi.acked_hi; simp [Tx.hi] at *; omega
          · simp at hp
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hp) with hp | hp
            · exact gone_mono g (hi.lo_ok p hp)
            · subst hp; left; simp
          · rw [hr] at hg; simp at hg
          · simp at he
            rcases he with he | he
            · exact hi.quiet e he
            · subst he; exact hg.2
        · cases hw
  | send off len due h1 h2 hd =>
    have g : Grows s (s.post (.data s.tx.lo off ((s.tx.written.drop off).take len)) due) :=
      ⟨List.prefix_refl _, List.prefix_refl _, Nat.le_refl _, rfl, rfl⟩
    refine { hi with wire_ok := fun q hq => ?_ }
    simp [Stream.post] at hq
    rcases hq with hq | hq
    · exact hi.wire_ok q hq
    · subst hq
      have hl : ((s.tx.written.drop off).take len).length = len := by simp [Tx.hi] at h2; simp; omega
      refine ⟨hi.lo_hi, ?_, ?_, hi.lo_ok⟩
      · show off + _ ≤ s.tx.hi; rw [hl]; exact h2
      · rw [hl]; rfl
  | fire due hd =>
    refine { hi with wire_ok := fun q hq => ?_, rtx := by simp [Stream.post] }
    simp [Stream.post] at hq
    rcases hq with hq | hq
    · exact hi.wire_ok q hq
    · subst hq
      have := hi.lo_hi; have := hi.acked_hi
      refine ⟨hi.lo_hi, ?_, ?_, hi.lo_ok⟩
      · simp [Tx.hi, Tx.resend] at *; omega
      · show List.drop _ _ = _; rw [List.take_of_length_le (by simp)]
  | ack due hd =>
    refine { hi with wire_ok := fun q hq => ?_, ackt := by simp [Stream.post] }
    simp [Stream.post] at hq
    rcases hq with hq | hq
    · exact hi.wire_ok q hq
    · subst hq; exact ⟨Nat.le_refl _, fun _ => Nat.le_refl _, fun e => absurd e (Nat.lt_irrefl _)⟩
  | deliver i hlt =>
    have hf := hi.wire_ok _ (List.getElem_mem hlt)
    generalize hfe : (s.wire[i]'hlt).f = f at hf
    cases f with
    | ack inc n =>
      simp only [Stream.recv]
      obtain ⟨k1, k2, k3⟩ := hf
      unfold Tx.recvAck
      split
      · rename_i hg
        obtain ⟨hn, hpe⟩ := hg
        refine { hi with acked_hi := ?_, peer_inc := k1, acked_cur := fun e => ?_, acked_old := fun e => ?_,
                         wire_ok := fun q hq => hi.wire_ok q (mem_eraseIdx hq), heard := by simp }
        · simp; split
          · exact hn
          · have := hi.acked_hi; simp [Tx.hi] at *; omega
        · simp at e ⊢; split
          · exact k2 e
          · rename_i hlt'
            have hpi : s.tx.peer = s.rx.inc := by omega
            exact Nat.max_le.2 ⟨hi.acked_cur hpi, k2 e⟩
        · simp at e ⊢; split
          · exact k3 e
          · have hpi : s.tx.peer < s.rx.inc := by omega
            exact Nat.max_le.2 ⟨hi.acked_old hpi, k3 e⟩
      · exact { hi with wire_ok := fun q hq => hi.wire_ok q (mem_eraseIdx hq) }
    | data lo off bs =>
      simp only [Stream.recv]
      obtain ⟨k1, k2, k3, k4⟩ := hf
      rw [recvData_eq]
      have G := gapStep_spec (OkGap s) s.tx.written s.rx lo hi.out_len hi.out_ag hi.gaps_pos hi.next_hi
        (fun p hp1 hp2 => by
          rcases k4 p hp2 with h | h | h
          · exact Or.inl h
          · omega
          · exact Or.inr h) k1
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := G
      have Dd := dataStep_spec (OkGap s) s.tx.written (gapStep s.rx lo) off bs a3 a4 a5 a2 k2 k3
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := Dd
      have g : Grows s { s with rx := dataStep (gapStep s.rx lo) off bs, wire := s.wire.eraseIdx i } :=
        ⟨List.prefix_refl _, List.prefix_refl _, Nat.le_trans a1 b1, by simp [b8, a8], by simp [b7, a7]⟩
      refine ⟨hi.lo_hi, hi.cap, b2, hi.acked_hi, ?_, fun e => ?_, fun e => ?_,
        fun p hp => gone_mono g (hi.lo_ok p hp),
        fun q hq => pktok_mono g (hi.wire_ok q (mem_eraseIdx hq)), b3, ?_, b5, hi.rel, hi.quiet, hi.rtx, ?_, hi.heard⟩
      · simp [b7, a7]; exact hi.peer_inc
      · simp [b7, a7] at e ⊢; exact Nat.le_trans (hi.acked_cur e) (Nat.le_trans a1 b1)
      · simp [b7, a7, b8, a8] at e ⊢; exact hi.acked_old e
      · exact agreesAt_mono b4 (fun k hk => by unfold OkGap at hk ⊢; simpa [b8, a8] using hk) (List.prefix_refl _)
      · simp [b9, a9]; exact hi.ackt
  | tick t ht =>
    refine { hi with rtx := ?_, ackt := ?_, heard := ?_ } <;> (have := hi.rtx; have := hi.ackt; have := hi.heard; simp; omega)
  | drop i hlt hD => exact { hi with wire_ok := fun q hq => hi.wire_ok q (mem_eraseIdx hq) }
  | dup i hlt hD =>
    refine { hi with wire_ok := fun q hq => ?_ }
    simp at hq
    rcases hq with hq | hq
    · exact hi.wire_ok q hq
    · subst hq; exact hi.wire_ok _ (List.getElem_mem hlt)
  | freeze t hD =>
    refine { hi with rtx := ?_, ackt := ?_, heard := ?_ } <;> (have := hi.rtx; have := hi.ackt; have := hi.heard; simp; omega)
  | clientRestart hD =>
    have hpm : ∀ p, Gone s p → Gone { s with rx := { inc := s.rx.inc + 1, prev := max s.rx.prev s.rx.next, ackAt := s.now } } p := by
      intro p h
      rcases h with h | h | h
      · exact Or.inl h
      · right; right; simp; omega
      · right; right; simp; omega
    refine ⟨hi.lo_hi, hi.cap, by simp, hi.acked_hi, ?_, fun e => ?_, fun _ => ?_, fun p hp => hpm p (hi.lo_ok p hp),
      fun q hq => ?_, by simp [expand], ?_, by simp, hi.rel, hi.quiet, hi.rtx, by simp, hi.heard⟩
    · have := hi.peer_inc; simp; omega
    · have := hi.peer_inc; simp at e; omega
    · simp
      by_cases hpe : s.tx.peer = s.rx.inc
      · have := hi.acked_cur hpe; omega
      · have := hi.acked_old (Nat.lt_of_le_of_ne hi.peer_inc hpe); omega
    · have hq' := hi.wire_ok q hq
      generalize q.f = f at hq'
      cases f with
      | data lo off bs =>
        obtain ⟨h1, h2, h3, h4⟩ := hq'
        exact ⟨h1, h2, h3, fun p hp => hpm p (h4 p hp)⟩
      | ack inc n =>
        obtain ⟨h1, h2, h3⟩ := hq'
        refine ⟨by simp; omega, fun e => by simp at e; omega, fun _ => ?_⟩
        simp
        by_cases hie : inc = s.rx.inc
        · have := h2 hie; omega
        · have := h3 (Nat.lt_of_le_of_ne h1 hie); omega
    · simp [expand, AgreesAt]
  | daemonRestart hD =>
    refine { hi with acked_hi := by simp, peer_inc := by simp, acked_cur := fun _ => by simp,
                     acked_old := fun _ => by simp, rtx := by simp, heard := by simp }


/-! ## The safety statements -/

theorem sinv_star {α} {D : Option Nat} {s s' : Stream α} (hi : SInv s) (h : Star (Step D) s s') : SInv s' := by
  induction h with
  | refl => exact hi
  | step hs _ ih => exact ih (sinv_step hi hs)

theorem sinv_reach {α} {s : Stream α} (h : Reachable s) : SInv s := by
  have := sinv_star (sinv_init (α := α) s.cfg) h.2.2
  exact this

theorem out_eq_of_expand {α} : ∀ (out : List (Ev α)) (l : List α), (∀ n, Ev.gap n ∈ out → 0 < n) →
    expand out = l.map some → out = l.map Ev.data := by
  intro out
  induction out with
  | nil => intro l _ h; cases l <;> simp_all [expand]
  | cons e out ih =>
    intro l hg h
    cases e with
    | data a =>
      cases l with
      | nil => simp [expand] at h
      | cons b l =>
        simp [expand] at h
        obtain ⟨rfl, h⟩ := h
        simp; exact ih l (fun n hn => hg n (by simp [hn])) h
    | gap n =>
      have hn := hg n (by simp)
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      cases l with
      | nil => simp [expand, List.replicate_succ] at h
      | cons b l => simp [expand, List.replicate_succ] at h

theorem Stream.reliable_exact {α} {s : Stream α} (h : Reachable s)
    (hm : s.cfg.policy = .reliable) (hr : s.rx.prev = 0) :
    s.rx.out = (s.tx.written.take s.rx.next).map Ev.data := by
  have hi := sinv_reach h
  apply out_eq_of_expand _ _ hi.gaps_pos
  have hl := hi.rel hm
  obtain ⟨hlen, hk⟩ := hi.out_ag
  apply List.ext_getElem?
  intro k
  by_cases hk' : k < (expand s.rx.out).length
  · rcases hk k hk' with ⟨a, ha, hb⟩ | ⟨_, ho⟩
    · rw [ha]; simp [List.getElem?_take, hi.out_len ▸ hk', hb]
    · unfold OkGap at ho; rw [hl, hr] at ho; simp at ho
  · rw [List.getElem?_eq_none (by omega)]
    simp [List.getElem?_take]; rw [hi.out_len] at hk'; omega

theorem Stream.delivered_agrees {α} {s : Stream α} (h : Reachable s) :
    (expand s.rx.out).length = s.rx.next ∧
      Agrees (fun i => i ∈ s.tx.lost.map Drop.off ∨ i < s.rx.prev) 0 (expand s.rx.out) s.tx.written := by
  have hi := sinv_reach h
  refine ⟨hi.out_len, (agrees_iff _ 0 _ _).2 ?_⟩
  exact agreesAt_mono hi.out_ag (fun k hk => by simpa [OkGap] using hk) (List.prefix_refl _)

theorem Stream.reliable_no_loss {α} {s : Stream α} (h : Reachable s) (hm : s.cfg.policy = .reliable) :
    s.tx.lost = [] := (sinv_reach h).rel hm

theorem Stream.lost_after_grace {α} {s : Stream α} (h : Reachable s) : ∀ e ∈ s.tx.lost, s.cfg.grace ≤ e.quiet :=
  (sinv_reach h).quiet

theorem Stream.ack_sound {α} {s : Stream α} (h : Reachable s) :
    s.tx.lo ≤ s.tx.hi ∧ s.rx.next ≤ s.tx.hi ∧ s.tx.acked ≤ s.tx.hi ∧ s.tx.peer ≤ s.rx.inc ∧
      (s.tx.peer = s.rx.inc → s.tx.acked ≤ s.rx.next) ∧ s.tx.acked ≤ max s.rx.next s.rx.prev := by
  have hi := sinv_reach h
  refine ⟨hi.lo_hi, hi.next_hi, hi.acked_hi, hi.peer_inc, hi.acked_cur, ?_⟩
  by_cases hpe : s.tx.peer = s.rx.inc
  · have := hi.acked_cur hpe; omega
  · have := hi.acked_old (Nat.lt_of_le_of_ne hi.peer_inc hpe); omega

theorem Stream.buffer_bounded {α} {s : Stream α} (h : Reachable s) : s.tx.hi - s.tx.lo ≤ s.cfg.cap :=
  (sinv_reach h).cap

theorem Stream.timers_bounded {α} {s : Stream α} (h : Reachable s) :
    s.tx.rtxAt ≤ s.now + s.cfg.rto ∧ s.rx.ackAt ≤ s.now + s.cfg.rto :=
  ⟨(sinv_reach h).rtx, (sinv_reach h).ackt⟩

theorem Stream.out_monotone {α} {s s' : Stream α} (hs : Step none s s')
    (hinc : s'.rx.inc = s.rx.inc) : s.rx.out <+: s'.rx.out := by
  cases hs with
  | deliver i hlt =>
    generalize (s.wire[i]'hlt).f = f
    cases f with
    | ack inc n => exact List.prefix_refl _
    | data lo off bs =>
      show s.rx.out <+: (s.rx.recvData lo off bs).out
      rw [recvData_eq]
      have e1 : s.rx.out <+: (gapStep s.rx lo).out := by
        unfold gapStep; split
        · exact ⟨_, rfl⟩
        · exact List.prefix_refl _
      have e2 : (gapStep s.rx lo).out <+: (dataStep (gapStep s.rx lo) off bs).out := by
        unfold dataStep; split
        · exact ⟨_, rfl⟩
        · exact List.prefix_refl _
      exact e1.trans e2
  | clientRestart hD => simp at hinc
  | _ => exact List.prefix_refl _

end Mochi.Link
