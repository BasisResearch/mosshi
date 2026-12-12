import Mochi.Link.Defs

/-!
# Proofs for the typed send (`Spec` §3)

One invariant, `Inv`, holds in every reachable state:
the harness's log of accepted submissions is exactly the set of messages
the adapter's table marks `submitted`, with no repeats; the Mac shows
`submitted` or `failed` only when the adapter says so; once the Mac shows a
status past `queued` the adapter has the message; the adapter never holds
`queued`. Final adapter states never change (`final_stays`).
-/

namespace Mochi.Link

theorem find_filter_ne (xs : Tbl) {id id' : Nat} (h : id' ≠ id) :
    (xs.filter (·.1 != id)).find? (·.1 == id') = xs.find? (·.1 == id') := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x.1 = id
    · have hb : (x.1 == id') = false := by rw [hx]; simp; exact fun e => h e.symm
      have hf : (x.1 != id) = false := by simp [hx]
      rw [List.filter_cons, hf, List.find?_cons, hb]
      exact ih
    · have hf : (x.1 != id) = true := by simp [hx]
      rw [List.filter_cons, hf]
      simp only [ite_true, List.find?_cons]
      cases (x.1 == id') <;> simp [ih]

theorem lookup_setSt (m : Tbl) (id st id') :
    lookup (setSt m id st) id' = if id' = id then some st else lookup m id' := by
  unfold lookup setSt
  by_cases h : id' = id
  · subst h; simp
  · have hne : (id == id') = false := by simp; exact fun e => h e.symm
    rw [List.find?_cons, hne, if_neg h]
    simp only
    rw [find_filter_ne m h]

structure Inv (s : Agent) : Prop where
  acc : ∀ id, id ∈ s.accepted ↔ lookup s.adapter id = some .submitted
  nodup : s.accepted.Nodup
  csub : ∀ id, lookup s.client id = some .submitted → lookup s.adapter id = some .submitted
  cfail : ∀ id, lookup s.client id = some .failed → lookup s.adapter id = some .failed
  cknown : ∀ id st, lookup s.client id = some st → st ≠ .queued → lookup s.adapter id ≠ none
  noq : ∀ id, lookup s.adapter id ≠ some .queued

theorem inv_init : Inv {} :=
  ⟨fun _ => by simp [lookup], List.nodup_nil, fun _ h => by simp [lookup] at h,
   fun _ h => by simp [lookup] at h, fun _ _ h => by simp [lookup] at h, fun _ => by simp [lookup]⟩

theorem inv_benign {s s' : Agent} (hi : Inv s) (h : ABenign s s') : Inv s' := by
  cases h with
  | retry id _ => exact { hi with }
  | deliver i hlt =>
    simp only
    split
    · rename_i hn
      refine ⟨fun id' => ?_, hi.nodup, fun id' hc => ?_, fun id' hc => ?_, fun id' st hc hq => ?_, fun id' => ?_⟩
      · rw [hi.acc, lookup_setSt]; split
        · rename_i e; subst e; simp [hn]
        · rfl
      · have := hi.csub id' hc; rw [lookup_setSt]; split
        · rename_i e; subst e; rw [hn] at this; cases this
        · exact this
      · have := hi.cfail id' hc; rw [lookup_setSt]; split
        · rename_i e; subst e; rw [hn] at this; cases this
        · exact this
      · rw [lookup_setSt]; split
        · simp
        · exact hi.cknown id' st hc hq
      · rw [lookup_setSt]; split
        · simp
        · exact hi.noq id'
    · exact { hi with }
  | timeout id hinj =>
    refine ⟨fun id' => ?_, hi.nodup, fun id' hc => ?_, fun id' hc => ?_, fun id' st hc hq => ?_, fun id' => ?_⟩
    · rw [hi.acc, lookup_setSt]; split
      · rename_i e; subst e; simp [hinj]
      · rfl
    · have := hi.csub id' hc; rw [lookup_setSt]; split
      · rename_i e; subst e; rw [hinj] at this; cases this
      · exact this
    · rw [lookup_setSt]; split
      · rfl
      · exact hi.cfail id' hc
    · rw [lookup_setSt]; split
      · simp
      · exact hi.cknown id' st hc hq
    · rw [lookup_setSt]; split
      · simp
      · exact hi.noq id'
  | report id st hst =>
    refine ⟨hi.acc, hi.nodup, fun id' hc => ?_, fun id' hc => ?_, fun id' st' hc hq => ?_, hi.noq⟩
    · rw [lookup_setSt] at hc; split at hc
      · rename_i e; subst e; cases hc; exact hst
      · exact hi.csub id' hc
    · rw [lookup_setSt] at hc; split at hc
      · rename_i e; subst e; cases hc; exact hst
      · exact hi.cfail id' hc
    · rw [lookup_setSt] at hc; split at hc
      · rename_i e; subst e; rw [hst]; simp
      · exact hi.cknown id' st' hc hq

theorem inv_step {s s' : Agent} (hi : Inv s) (h : AStep s s') : Inv s' := by
  cases h with
  | send id hn =>
    refine ⟨hi.acc, hi.nodup, fun id' hc => ?_, fun id' hc => ?_, fun id' st hc hq => ?_, hi.noq⟩
    · rw [lookup_setSt] at hc; split at hc
      · cases hc
      · exact hi.csub id' hc
    · rw [lookup_setSt] at hc; split at hc
      · cases hc
      · exact hi.cfail id' hc
    · rw [lookup_setSt] at hc; split at hc
      · cases hc; exact absurd rfl hq
      · exact hi.cknown id' st hc hq
  | benign hb => exact inv_benign hi hb
  | drop i _ => exact { hi with }
  | submit i hlt =>
    simp only
    split
    · rename_i hinj
      have hnot : s.box[i] ∉ s.accepted := fun hm => by rw [hi.acc] at hm; rw [hinj] at hm; cases hm
      refine ⟨fun id' => ?_, ?_, fun id' hc => ?_, fun id' hc => ?_, fun id' st hc hq => ?_, fun id' => ?_⟩
      · simp only [List.mem_append, List.mem_singleton]
        rw [hi.acc, lookup_setSt]; split
        · rename_i e; subst e; simp
        · rename_i e; simp [e]
      · exact List.nodup_append.2 ⟨hi.nodup, by simp, by
          intro a ha b hb; simp at hb; subst hb; intro e; subst e; exact hnot ha⟩
      · have := hi.csub id' hc; rw [lookup_setSt]; split
        · rfl
        · exact this
      · have := hi.cfail id' hc; rw [lookup_setSt]; split
        · rename_i e; subst e; rw [hinj] at this; cases this
        · exact this
      · rw [lookup_setSt]; split
        · simp
        · exact hi.cknown id' st hc hq
      · rw [lookup_setSt]; split
        · simp
        · exact hi.noq id'
    · exact { hi with }
  | lose i _ => exact { hi with }
  | crash => exact { hi with }

theorem inv_star {s s' : Agent} (hi : Inv s) (h : Star AStep s s') : Inv s' := by
  induction h with
  | refl => exact hi
  | step hs _ ih => exact ih (inv_step hi hs)

theorem inv_reach {s : Agent} (h : AReachable s) : Inv s := inv_star inv_init h

/-- Final states of the adapter never change. -/
theorem final_stays {s s' : Agent} (h : AStep s s') (id : Nat) (st : St)
    (hf : st = .submitted ∨ st = .failed) (hl : lookup s.adapter id = some st) :
    lookup s'.adapter id = some st := by
  have hne_inj : st ≠ .injected := by rcases hf with e | e <;> subst e <;> simp
  cases h with
  | send _ _ => exact hl
  | benign hb =>
    cases hb with
    | retry _ _ => exact hl
    | deliver i hlt =>
      simp only; split
      · rename_i hn; rw [lookup_setSt]; split
        · rename_i e; subst e; rw [hn] at hl; cases hl
        · exact hl
      · exact hl
    | timeout id' hinj =>
      rw [lookup_setSt]; split
      · rename_i e; subst e; rw [hinj] at hl; cases hl; exact absurd rfl hne_inj
      · exact hl
    | report _ _ _ => exact hl
  | drop _ _ => exact hl
  | submit i hlt =>
    simp only; split
    · rename_i hinj; rw [lookup_setSt]; split
      · rename_i e; subst e; rw [hinj] at hl; cases hl; exact absurd rfl hne_inj
      · exact hl
    · exact hl
  | lose _ _ => exact hl
  | crash => exact hl

theorem final_stays_star {s s' : Agent} (h : Star AStep s s') (id : Nat) (st : St)
    (hf : st = .submitted ∨ st = .failed) (hl : lookup s.adapter id = some st) :
    lookup s'.adapter id = some st := by
  induction h with
  | refl => exact hl
  | step hs _ ih => exact ih (final_stays hs id st hf hl)

theorem star_trans {σ} {r : σ → σ → Prop} {a b c : σ} (h1 : Star r a b) (h2 : Star r b c) : Star r a c := by
  induction h1 with
  | refl => exact h2
  | step x _ ih => exact Star.step x (ih h2)

theorem star_one {σ} {r : σ → σ → Prop} {a b : σ} (h : r a b) : Star r a b := Star.step h (Star.refl b)

theorem Send.submitted_sound {s : Agent} (h : AReachable s) (id : Nat)
    (hc : lookup s.client id = some .submitted) : id ∈ s.accepted :=
  ((inv_reach h).acc id).2 ((inv_reach h).csub id hc)

theorem Send.failed_sound {s : Agent} (h : AReachable s) (id : Nat)
    (hc : lookup s.client id = some .failed ∨ lookup s.adapter id = some .failed) :
    id ∉ s.accepted ∧ ∀ s', Star AStep s s' → id ∉ s'.accepted := by
  have hf : lookup s.adapter id = some .failed := by
    rcases hc with hc | hc
    · exact (inv_reach h).cfail id hc
    · exact hc
  have notacc : ∀ t, AReachable t → lookup t.adapter id = some .failed → id ∉ t.accepted :=
    fun t ht hft hm => by rw [(inv_reach ht).acc, hft] at hm; cases hm
  refine ⟨notacc s h hf, fun s' hs' => ?_⟩
  have hr' : AReachable s' := star_trans h hs'
  exact notacc s' hr' (final_stays_star hs' id .failed (Or.inr rfl) hf)

theorem Send.accepted_nodup {s : Agent} (h : AReachable s) : s.accepted.Nodup := (inv_reach h).nodup

/-- From a state whose adapter holds a message, report finishes it. -/
theorem finish_from_adapter (s : Agent) (id : Nat) (hq : lookup s.adapter id ≠ some .queued)
    (hn : lookup s.adapter id ≠ none) :
    ∃ s', Star ABenign s s' ∧ (lookup s'.client id = some .submitted ∨ lookup s'.client id = some .failed) := by
  cases hst : lookup s.adapter id with
  | none => exact absurd hst hn
  | some st =>
    cases st with
    | queued => exact absurd hst hq
    | injected =>
      let s1 : Agent := { s with adapter := setSt s.adapter id .failed }
      have h1 : ABenign s s1 := ABenign.timeout id hst
      have hl : lookup s1.adapter id = some .failed := by simp [s1, lookup_setSt]
      refine ⟨{ s1 with client := setSt s1.client id .failed }, Star.step h1 (star_one (ABenign.report id .failed hl)), ?_⟩
      right; simp [lookup_setSt]
    | submitted =>
      exact ⟨_, star_one (ABenign.report id .submitted hst), Or.inl (by simp [lookup_setSt])⟩
    | failed =>
      exact ⟨_, star_one (ABenign.report id .failed hst), Or.inr (by simp [lookup_setSt])⟩

theorem Send.no_vanish {s : Agent} (h : AReachable s) (id : Nat) (hs : lookup s.client id ≠ none) :
    ∃ s', Star ABenign s s' ∧ (lookup s'.client id = some .submitted ∨ lookup s'.client id = some .failed) := by
  have hi := inv_reach h
  by_cases hn : lookup s.adapter id = none
  · -- the Mac still shows `queued`: retry, deliver, then finish
    obtain ⟨st, hst⟩ := Option.ne_none_iff_exists'.1 hs
    have hq : st = .queued := by
      cases st
      · rfl
      all_goals exact absurd hn (hi.cknown id _ hst (by simp))
    subst hq
    let s1 : Agent := { s with chan := s.chan ++ [id] }
    have h1 : ABenign s s1 := ABenign.retry id hst
    have hlt : s.chan.length < s1.chan.length := by simp [s1]
    have hget : s1.chan[s.chan.length]'hlt = id := by simp [s1]
    have h2 := ABenign.deliver (s := s1) s.chan.length hlt
    simp only [hget] at h2
    have hn1 : lookup s1.adapter id = none := hn
    rw [if_pos hn1] at h2
    obtain ⟨s3, h3, hf⟩ := finish_from_adapter
      { s1 with chan := s1.chan.eraseIdx s.chan.length, adapter := setSt s1.adapter id .injected, box := s1.box ++ [id] }
      id (by simp [lookup_setSt]) (by simp [lookup_setSt])
    exact ⟨s3, Star.step h1 (Star.step h2 h3), hf⟩
  · exact finish_from_adapter s id (hi.noq id) hn

end Mochi.Link
