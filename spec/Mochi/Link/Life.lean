import Mochi.Link.Defs

/-! # Proofs for the session lifecycle (`Spec` §5) and the mux (`Spec` §2) -/

namespace Mochi.Link

theorem map_ids_same (t : List Sess) (f : Sess → Sess) (hf : ∀ x, (f x).id = x.id) :
    (t.map f).map Sess.id = t.map Sess.id := by
  induction t with
  | nil => rfl
  | cons x xs ih => simp [hf]

theorem lstep_nodup {t t' : List Sess} (hn : (t.map Sess.id).Nodup) (h : LStep t t') :
    (t'.map Sess.id).Nodup := by
  cases h with
  | create id auto hf =>
    rw [List.map_append, List.nodup_append]
    refine ⟨hn, by simp, ?_⟩
    intro a ha b hb
    simp at hb; subst hb
    simp at ha
    obtain ⟨x, hx, e⟩ := ha
    intro eq; exact hf x hx (e.trans eq)
  | exit id => rw [map_ids_same _ _ (fun x => by split <;> rfl)]; exact hn
  | restart id => rw [map_ids_same _ _ (fun x => by split <;> rfl)]; exact hn
  | hostDown => rw [map_ids_same _ _ (fun x => by split <;> rfl)]; exact hn
  | boot => rw [map_ids_same _ _ (fun x => by split <;> rfl)]; exact hn
  | forget id =>
    exact List.Nodup.sublist (List.Sublist.map _ (List.filter_sublist)) hn

theorem Life.ids_unique {t : List Sess} (h : Star LStep [] t) : (t.map Sess.id).Nodup := by
  have : ∀ a b, Star LStep a b → (a.map Sess.id).Nodup → (b.map Sess.id).Nodup := by
    intro a b hab
    induction hab with
    | refl => exact id
    | step hs _ ih => exact fun hn => ih (lstep_nodup hn hs)
  exact this _ _ h List.nodup_nil

theorem Life.reboot_resumes {t t' : List Sess}
    (ht : t' = (t.map fun x => if x.life = .running then { x with life := .stopped } else x).map
      fun x => if x.life = .stopped ∧ x.auto then { x with life := .running, run := x.run + 1 } else x) :
    ∀ x ∈ t, x.life = .running → x.auto = true → { x with run := x.run + 1 } ∈ t' := by
  intro x hx hr ha
  subst ht
  rw [List.map_map]
  refine List.mem_map.2 ⟨x, hx, ?_⟩
  simp only [Function.comp, hr, if_true]
  simp [ha]

/-! ## Mux -/

theorem credit_step {c c' : Credit} (hc : c.sent - c.acked ≤ c.win) (h : CStep c c') :
    c'.sent - c'.acked ≤ c'.win := by
  cases h with
  | send h => simp; omega
  | ack n h => simp; omega

theorem Mux.credit_bounded (w : Nat) {c : Credit} (h : Star CStep { win := w } c) :
    c.sent - c.acked ≤ w := by
  have : ∀ a b, Star CStep a b → a.sent - a.acked ≤ a.win → b.sent - b.acked ≤ b.win ∧ b.win = a.win := by
    intro a b hab
    induction hab with
    | refl => exact fun h => ⟨h, rfl⟩
    | step hs _ ih =>
      intro h0
      have hw : ∀ {x y : Credit}, CStep x y → y.win = x.win := by
        intro x y hxy; cases hxy <;> rfl
      obtain ⟨h1, h2⟩ := ih (credit_step h0 hs)
      exact ⟨h1, h2.trans (hw hs)⟩
  obtain ⟨h1, h2⟩ := this _ _ h (by simp)
  simpa [h2] using h1

theorem find_range_le (p : Nat → Bool) (f : Nat → Nat) (n D : Nat) (hD : D < n) (hp : p (f D) = true) :
    ∃ k, k ≤ D ∧ ((List.range n).map f).find? p = some (f k) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.find?_append]
    by_cases hlt : D < m
    · obtain ⟨k, hk, he⟩ := ih hlt
      exact ⟨k, hk, by rw [he]; rfl⟩
    · have hDm : D = m := by omega
      subst hDm
      cases hf : ((List.range D).map f).find? p with
      | some x =>
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hf)
        exact ⟨y, by simp at hy; omega, rfl⟩
      | none => exact ⟨D, Nat.le_refl _, by simp [hp]⟩

theorem start_offset (n rr i : Nat) (hi : i < n) : ∃ D, D < n ∧ (rr + D) % n = i := by
  have hn : 0 < n := by omega
  have hdm := Nat.div_add_mod rr n
  have hr : rr % n < n := Nat.mod_lt _ hn
  by_cases h : rr % n ≤ i
  · refine ⟨i - rr % n, by omega, ?_⟩
    have : rr + (i - rr % n) = i + n * (rr / n) := by omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  · refine ⟨n - rr % n + i, by omega, ?_⟩
    have : rr + (n - rr % n + i) = i + n * (rr / n + 1) := by rw [Nat.mul_add]; omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

theorem rr_wait_aux (n i : Nat) (hi : i < n) : ∀ D rr (rs : List (Nat → Bool)), D < n → (rr + D) % n = i →
    D + 1 ≤ rs.length → (∀ r ∈ rs, r i = true) → some i ∈ (schedule n rr rs).take (D + 1) := by
  intro D
  induction D using Nat.strongRecOn with
  | ind D ih =>
    intro rr rs hD hpos hlen hready
    cases rs with
    | nil => simp at hlen
    | cons r rs =>
      have hrI : r i = true := hready r (by simp)
      obtain ⟨k, hk, hfind⟩ := find_range_le r (fun k => (rr + k) % n) n D hD (by rw [hpos]; exact hrI)
      have hpick : pick n rr r = some ((rr + k) % n) := hfind
      simp only [schedule, hpick, List.take_succ_cons, List.mem_cons]
      by_cases hj : (rr + k) % n = i
      · left; rw [hj]
      · right
        have hkD : k < D := by
          rcases Nat.lt_or_eq_of_le hk with h | h
          · exact h
          · subst h; exact absurd hpos hj
        have hpos' : ((rr + k) % n + 1 + (D - k - 1)) % n = i := by
          have : (rr + k) % n + 1 + (D - k - 1) = (rr + k) % n + (D - k) := by omega
          rw [this, Nat.mod_add_mod]
          have : rr + k + (D - k) = rr + D := by omega
          rw [this, hpos]
        have := ih (D - k - 1) (by omega) ((rr + k) % n + 1) rs (by omega) hpos' (by simp at hlen; omega)
          (fun r' hr' => hready r' (by simp [hr']))
        exact List.take_subset_take_left _ (by omega) this

theorem Mux.rr_wait (n i rr : Nat) (hi : i < n) (rs : List (Nat → Bool))
    (hlen : n ≤ rs.length) (hready : ∀ r ∈ rs, r i = true) :
    some i ∈ (schedule n rr rs).take n := by
  obtain ⟨D, hD, hpos⟩ := start_offset n rr i hi
  have := rr_wait_aux n i hi D rr rs hD hpos (by omega) hready
  exact List.take_subset_take_left _ (by omega) this

end Mochi.Link
