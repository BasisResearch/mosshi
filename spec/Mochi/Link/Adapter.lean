import Mochi.Link.Send

/-!
# The adapter's message table (L2): the pure core of `mosshi`

The table the host's adapter keeps for typed sends, and the three things
that change it, as pure functions. `CoveLink.lean` runs them under the
table's lock and writes the table back durably (temp file, fsync, rename,
fsync of the directory) before answering, which is what makes the table the
durable `adapter` of `Spec` §3.

* `deliver`: a `Send` arrives. A known id is a retry and changes nothing
  (`ABenign.deliver`'s dedup); a new one is recorded `injected` and typed.
* `hook`: Claude Code's `UserPromptSubmit` hook, the commit point. The
  oldest `injected` message whose text is the prompt becomes `submitted` and
  the prompt goes through (`AStep.submit`, first branch). Otherwise the
  oldest `failed` message with that text that may still be in the input box
  is blocked, once (`AStep.submit`, second branch: the box held the text
  once). Otherwise the prompt is Kiran's own and goes through untouched.
* `expire`: `injected` messages older than the limit become `failed`
  (`ABenign.timeout`).

The lemmas below say each function changes the table's `(id, status)`
projection exactly as the model's step does (`lookup_setSt` form), and keeps
ids unique.
-/

namespace Mochi.Link.Adapter

open Mochi.Link

structure Msg where
  id : Nat
  st : St
  text : String
  /-- When it was injected (seconds). -/
  since : Nat
  /-- A failed message whose text may still be in the input box. -/
  inBox : Bool := true
  deriving Repr, DecidableEq

abbrev Table := List Msg

def proj (t : Table) : Tbl := t.map fun m => (m.id, m.st)

def Ids (t : Table) : Prop := (t.map Msg.id).Nodup

def deliver (t : Table) (id : Nat) (text : String) (now : Nat) : Table × Bool :=
  if t.any (·.id == id) then (t, false) else (t ++ [{ id, st := .injected, text, since := now }], true)

inductive Verdict
  | allow (id : Option Nat)
  | block (id : Nat)
  deriving Repr, DecidableEq

def setStatus (t : Table) (id : Nat) (st : St) : Table :=
  t.map fun m => if m.id = id then { m with st } else m

def hook (t : Table) (prompt : String) : Table × Verdict :=
  match t.find? (fun m => m.st == .injected && m.text == prompt) with
  | some m => (setStatus t m.id .submitted, .allow (some m.id))
  | none =>
    match t.find? (fun m => m.st == .failed && m.inBox && m.text == prompt) with
    | some m => (t.map (fun x => if x.id = m.id then { x with inBox := false } else x), .block m.id)
    | none => (t, .allow none)

def expire (t : Table) (now limit : Nat) : Table :=
  t.map fun m => if m.st = .injected ∧ limit ≤ now - m.since then { m with st := .failed } else m

/-- Give up on one message: `injected` becomes `failed` (`ABenign.timeout`); any other status stays. -/
def fail (t : Table) (id : Nat) : Table :=
  if lookup (proj t) id = some .injected then setStatus t id .failed else t

/-- The harness took one message (Codex: the `turn/start` reply, or its
`clientId` in the thread's history): `injected` becomes `submitted`
(`AStep.submit`, first branch); any other status stays. -/
def commit (t : Table) (id : Nat) : Table :=
  if lookup (proj t) id = some .injected then setStatus t id .submitted else t

def status (t : Table) (id : Nat) : Option St := lookup (proj t) id

def nextId (t : Table) : Nat := (t.map Msg.id).foldl max 0 + 1

/-! ## Lemmas: each operation is the model's step -/

theorem lookup_proj_map (t : Table) (f : Msg → Msg) (hf : ∀ m, (f m).id = m.id) (id : Nat) :
    lookup (proj (t.map f)) id = (t.find? (·.id == id)).map (fun m => (f m).st) := by
  unfold lookup proj
  induction t with
  | nil => rfl
  | cons m t ih =>
    simp only [List.map_cons, List.find?_cons, hf]
    split <;> simp_all

theorem lookup_proj (t : Table) (id : Nat) : lookup (proj t) id = (t.find? (·.id == id)).map (·.st) := by
  have := lookup_proj_map t (fun m => m) (fun _ => rfl) id
  simpa using this

theorem setStatus_lookup (t : Table) (id st id') (hin : ∃ m ∈ t, m.id = id) :
    lookup (proj (setStatus t id st)) id' = lookup (setSt (proj t) id st) id' := by
  unfold setStatus
  rw [lookup_proj_map _ _ (fun m => by split <;> rfl), lookup_setSt, lookup_proj]
  by_cases e : id' = id
  · subst e
    obtain ⟨m, hm, hmi⟩ := hin
    cases hf : t.find? (·.id == id') with
    | none => rw [List.find?_eq_none] at hf; have := hf m hm; simp [hmi] at this
    | some m' =>
      have := List.find?_some hf; simp at this; simp [this]
  · simp only [e, if_false]
    cases hf : t.find? (·.id == id') with
    | none => rfl
    | some m' => have := List.find?_some hf; simp at this; simp [this, e]

theorem expire_lookup (t : Table) (now limit id : Nat) :
    lookup (proj (expire t now limit)) id =
      (lookup (proj t) id).map fun st => st |> fun st =>
        if st = .injected ∧ ∃ m ∈ t.find? (·.id == id), limit ≤ now - m.since then .failed else st := by
  unfold expire
  rw [lookup_proj_map _ _ (fun m => by split <;> rfl), lookup_proj]
  cases hf : t.find? (·.id == id) with
  | none => rfl
  | some m => simp; split <;> simp_all

/-- `expire` only moves `injected` to `failed`: each change is `ABenign.timeout`. -/
theorem expire_step (t : Table) (now limit id : Nat) :
    lookup (proj (expire t now limit)) id = lookup (proj t) id ∨
      (lookup (proj t) id = some .injected ∧ lookup (proj (expire t now limit)) id = some .failed) := by
  rw [expire_lookup]
  cases h : lookup (proj t) id with
  | none => left; rfl
  | some st =>
    simp only [Option.map_some]
    split
    · rename_i hc; right; exact ⟨by rw [hc.1], rfl⟩
    · left; rfl

/-- A new id is recorded `injected` (`ABenign.deliver`, first branch); a
known one changes nothing (second branch). -/
theorem deliver_step (t : Table) (id : Nat) (text : String) (now : Nat) (hid : Ids t) :
    Ids (deliver t id text now).1 ∧
    ((lookup (proj t) id = none ∧ (deliver t id text now).2 = true ∧
        ∀ id', lookup (proj (deliver t id text now).1) id' = lookup (setSt (proj t) id .injected) id') ∨
     (lookup (proj t) id ≠ none ∧ (deliver t id text now) = (t, false))) := by
  unfold deliver
  split
  · rename_i hany
    refine ⟨hid, Or.inr ⟨?_, rfl⟩⟩
    rw [lookup_proj]
    obtain ⟨m, hm, hmi⟩ := List.any_eq_true.1 hany
    cases hf : t.find? (·.id == id) with
    | none => rw [List.find?_eq_none] at hf; exact absurd hmi (hf m hm)
    | some _ => simp
  · rename_i hany
    have hnone : ∀ m ∈ t, m.id ≠ id := fun m hm e => hany (List.any_eq_true.2 ⟨m, hm, by simp [e]⟩)
    refine ⟨?_, Or.inl ⟨?_, rfl, fun id' => ?_⟩⟩
    · unfold Ids; rw [List.map_append, List.nodup_append]
      refine ⟨hid, by simp, ?_⟩
      intro a ha b hb; simp at ha hb; subst hb
      obtain ⟨m, hm, rfl⟩ := ha; exact hnone m hm
    · rw [lookup_proj, List.find?_eq_none.2 (fun m hm => by simp [hnone m hm])]; rfl
    · rw [lookup_setSt, lookup_proj, lookup_proj, List.find?_append]
      by_cases e : id' = id
      · subst e
        rw [List.find?_eq_none.2 (fun m hm => by simp [hnone m hm])]; simp
      · simp only [e, if_false]
        cases t.find? (·.id == id') with
        | some _ => rfl
        | none => simp [e, Ne.symm e]

theorem mem_ids_eq {t : Table} (h : Ids t) {a b : Msg} (ha : a ∈ t) (hb : b ∈ t) (e : a.id = b.id) : a = b := by
  induction t with
  | nil => simp at ha
  | cons x t ih =>
    unfold Ids at h; simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    obtain ⟨hx, ht⟩ := h
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact absurd ⟨b, hb, e.symm⟩ hx
    · exact absurd ⟨a, ha, e⟩ hx
    · exact ih ht ha hb

theorem lookup_mem {t : Table} (h : Ids t) {m : Msg} (hm : m ∈ t) : lookup (proj t) m.id = some m.st := by
  rw [lookup_proj]
  cases hf : t.find? (·.id == m.id) with
  | none => rw [List.find?_eq_none] at hf; have := hf m hm; simp at this
  | some m' =>
    have h1 := List.find?_some hf; simp at h1
    have := mem_ids_eq h (List.mem_of_find?_eq_some hf) hm h1
    subst this; rfl

/-- The hook lets a prompt through as message `id` only if `id` was
`injected`, and then marks it `submitted` (`AStep.submit`, first branch). It
blocks only a `failed` message, changing no status (second branch). -/
theorem hook_step (t : Table) (prompt : String) (hid : Ids t) :
    (∀ id, (hook t prompt).2 = .allow (some id) →
      lookup (proj t) id = some .injected ∧
      ∀ id', lookup (proj (hook t prompt).1) id' = lookup (setSt (proj t) id .submitted) id') ∧
    (∀ id, (hook t prompt).2 = .block id →
      lookup (proj t) id = some .failed ∧ ∀ id', lookup (proj (hook t prompt).1) id' = lookup (proj t) id') ∧
    ((hook t prompt).2 = .allow none → (hook t prompt).1 = t) := by
  unfold hook
  cases h1 : t.find? (fun m => m.st == .injected && m.text == prompt) with
  | some m =>
    have hm := List.mem_of_find?_eq_some h1
    have hp := List.find?_some h1
    simp at hp
    refine ⟨fun id e => ?_, fun id e => by simp at e, fun e => by simp at e⟩
    simp at e; subst e
    refine ⟨?_, fun id' => setStatus_lookup t m.id .submitted id' ⟨m, hm, rfl⟩⟩
    rw [lookup_mem hid hm, hp.1]
  | none =>
    cases h2 : t.find? (fun m => m.st == .failed && m.inBox && m.text == prompt) with
    | some m =>
      have hm := List.mem_of_find?_eq_some h2
      have hp := List.find?_some h2
      simp at hp
      refine ⟨fun id e => by simp at e, fun id e => ?_, fun e => by simp at e⟩
      simp at e; subst e
      refine ⟨by rw [lookup_mem hid hm, hp.1.1], fun id' => ?_⟩
      congr 1
      unfold proj; rw [List.map_map]
      apply List.map_congr_left; intro x _
      simp only [Function.comp]; split <;> rfl
    | none => exact ⟨fun id e => by simp at e, fun id e => by simp at e, fun _ => rfl⟩

/-- `fail` is `ABenign.timeout` for that id, or nothing. -/
theorem fail_step (t : Table) (id : Nat) :
    fail t id = t ∨
      (lookup (proj t) id = some .injected ∧
        ∀ id', lookup (proj (fail t id)) id' = lookup (setSt (proj t) id .failed) id') := by
  unfold fail
  split
  · rename_i h
    right; refine ⟨h, fun id' => setStatus_lookup t id .failed id' ?_⟩
    rw [lookup_proj] at h
    cases hf : t.find? (·.id == id) with
    | none => rw [hf] at h; cases h
    | some m => exact ⟨m, List.mem_of_find?_eq_some hf, by have := List.find?_some hf; simpa using this⟩
  · left; rfl

theorem fail_ids (t : Table) (id : Nat) (h : Ids t) : Ids (fail t id) := by
  unfold fail; split
  · unfold Ids setStatus at *; rw [List.map_map]
    have : (Msg.id ∘ fun m => if m.id = id then { m with st := St.failed } else m) = Msg.id := by
      funext m; simp only [Function.comp]; split <;> rfl
    rw [this]; exact h
  · exact h

/-- `commit` is `AStep.submit` (first branch) for that id, or nothing; a
`failed` message is never committed. -/
theorem commit_step (t : Table) (id : Nat) :
    commit t id = t ∨
      (lookup (proj t) id = some .injected ∧
        ∀ id', lookup (proj (commit t id)) id' = lookup (setSt (proj t) id .submitted) id') := by
  unfold commit
  split
  · rename_i h
    right; refine ⟨h, fun id' => setStatus_lookup t id .submitted id' ?_⟩
    rw [lookup_proj] at h
    cases hf : t.find? (·.id == id) with
    | none => rw [hf] at h; cases h
    | some m => exact ⟨m, List.mem_of_find?_eq_some hf, by have := List.find?_some hf; simpa using this⟩
  · left; rfl

theorem commit_failed (t : Table) (id : Nat) (h : lookup (proj t) id = some .failed) : commit t id = t := by
  unfold commit; rw [h]; simp

theorem commit_ids (t : Table) (id : Nat) (h : Ids t) : Ids (commit t id) := by
  unfold commit; split
  · unfold Ids setStatus at *; rw [List.map_map]
    have : (Msg.id ∘ fun m => if m.id = id then { m with st := St.submitted } else m) = Msg.id := by
      funext m; simp only [Function.comp]; split <;> rfl
    rw [this]; exact h
  · exact h

end Mochi.Link.Adapter
