import Mochi.Link.Impl

/-!
# Reassembly (L3): frames that arrive ahead of `next`

The model's receiver drops a frame past `next` (`Rx.recvData`); the sender's
retransmission brings it again. Over UDP with loss that wastes most of a
burst: every datagram after a lost one is dropped too. The engine's receiver
therefore keeps frames that arrive ahead (`stash`, bounded) and applies them
once `next` reaches them.

That changes nothing the statements are about: a stashed frame applied later
is the same frame delivered later, which the network of the model may do
(`Step.deliver` of a packet still on the wire, or of a duplicate). Proved here:

* `push_frames`: what `RS.push` does is the engine receiver `IRx.recvData`
  applied to a list of frames, each of them the frame just received or one
  received earlier and stashed, and the events it emits are exactly those
  `recvData` emits; so, by `Impl.recvData_refines`, it is the model's receiver
  taking those frames, in that order;
* `stash_ahead`: everything kept in the stash is still ahead of `next`.
-/

namespace Mochi.Link.Reasm

open Mochi.Link Mochi.Link.Impl

/-- A data frame as received: `lo`, `off`, bytes. -/
abbrev DF := Nat × Nat × List UInt8

def DF.off (f : DF) : Nat := f.2.1
def DF.fin (f : DF) : Nat := f.2.1 + f.2.2.length

structure RS where
  rx : IRx
  stash : List DF := []

/-- Apply a list of frames with the engine receiver, collecting its events. -/
def applyAll (r : IRx) : List DF → IRx × List (Ev UInt8)
  | [] => (r, [])
  | f :: fs =>
    let p := r.recvData f.1 f.2.1 f.2.2
    let q := applyAll p.1 fs
    (q.1, p.2 ++ q.2)

/-- One pass: take the first stashed frame that covers `next`, if any; drop
the ones wholly behind it. -/
def takeCover (next : Nat) (st : List DF) : Option DF × List DF :=
  let st := st.filter (fun f => next < f.fin)
  match st.find? (fun f => f.off ≤ next) with
  | some f => (some f, st.erase f)
  | none => (none, st)

/-- Apply stashed frames while one covers `next` (at most `fuel` of them):
the receiver, the stash left, the events, and the frames applied in order. -/
def drain : Nat → IRx → List DF → IRx × List DF × List (Ev UInt8) × List DF
  | 0, r, st => (r, st, [], [])
  | fuel + 1, r, st =>
    match takeCover r.next st with
    | (none, st) => (r, st, [], [])
    | (some f, st) =>
      let p := r.recvData f.1 f.2.1 f.2.2
      let d := drain fuel p.1 st
      (d.1, d.2.1, p.2 ++ d.2.2.1, f :: d.2.2.2)

/-- The bytes a stash may hold. -/
def stashMax : Nat := 4 * 1024 * 1024

def stashBytes (st : List DF) : Nat := (st.map fun f => f.2.2.length).sum

def keep (s : RS) (f : DF) (next : Nat) : List DF :=
  if next < f.off ∧ stashBytes s.stash + f.2.2.length ≤ stashMax then f :: s.stash else s.stash

/-- Receive one frame: apply it; keep it if it is ahead of `next`; then apply
what the stash now covers. -/
def RS.push (s : RS) (f : DF) : RS × List (Ev UInt8) :=
  let p := s.rx.recvData f.1 f.2.1 f.2.2
  let st := keep s f p.1.next
  let d := drain (st.length + 1) p.1 st
  ({ rx := d.1, stash := d.2.1 }, p.2 ++ d.2.2.1)

theorem takeCover_mem {next : Nat} {st : List DF} {f : DF} {st' : List DF}
    (h : takeCover next st = (some f, st')) : f ∈ st := by
  unfold takeCover at h
  simp only at h
  split at h
  · rename_i g hg
    cases h
    exact (List.mem_filter.1 (List.mem_of_find?_eq_some hg)).1
  · cases h

theorem takeCover_sub {next : Nat} {st : List DF} {o : Option DF} {st' : List DF}
    (h : takeCover next st = (o, st')) : ∀ x ∈ st', x ∈ st := by
  unfold takeCover at h
  simp only at h
  split at h
  · cases h
    intro x hx
    exact (List.mem_filter.1 (List.mem_of_mem_erase hx)).1
  · cases h
    intro x hx
    exact (List.mem_filter.1 hx).1

theorem drain_spec (fuel : Nat) (r : IRx) (st : List DF) :
    applyAll r (drain fuel r st).2.2.2 = ((drain fuel r st).1, (drain fuel r st).2.2.1) ∧
      (∀ x ∈ (drain fuel r st).2.2.2, x ∈ st) ∧ (∀ x ∈ (drain fuel r st).2.1, x ∈ st) := by
  induction fuel generalizing r st with
  | zero => simp [drain, applyAll]
  | succ n ih =>
    rcases h : takeCover r.next st with ⟨o, st1⟩
    cases o with
    | none =>
      simp only [drain, h, applyAll]
      exact ⟨trivial, by simp, takeCover_sub h⟩
    | some f =>
      simp only [drain, h]
      have hf := takeCover_mem h
      have hs := takeCover_sub h
      obtain ⟨a, b, c⟩ := ih (r.recvData f.1 f.2.1 f.2.2).1 st1
      refine ⟨?_, ?_, fun x hx => hs x (c x hx)⟩
      · simp only [applyAll]; rw [a]
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hf
        · exact hs x (b x hx)

/-- What `push` does is the engine receiver applied to frames, each one the
frame just received or a frame received earlier, with exactly its events. -/
theorem push_frames (s : RS) (f : DF) :
    ∃ used : List DF, (∀ x ∈ used, x = f ∨ x ∈ s.stash) ∧
      applyAll s.rx (f :: used) = ((s.push f).1.rx, (s.push f).2) ∧
      (∀ x ∈ (s.push f).1.stash, x = f ∨ x ∈ s.stash) := by
  have hmem : ∀ next, ∀ x ∈ keep s f next, x = f ∨ x ∈ s.stash := by
    intro next x hx; unfold keep at hx; split at hx
    · simpa using hx
    · exact Or.inr hx
  let p := s.rx.recvData f.1 f.2.1 f.2.2
  let st := keep s f p.1.next
  obtain ⟨a, b, c⟩ := drain_spec (st.length + 1) p.1 st
  refine ⟨(drain (st.length + 1) p.1 st).2.2.2, fun x hx => hmem _ x (b x hx), ?_,
    fun x hx => hmem _ x (c x hx)⟩
  simp only [applyAll, RS.push]
  rw [a]

theorem takeCover_ahead {next : Nat} {st : List DF} {st' : List DF}
    (h : takeCover next st = (none, st')) : ∀ x ∈ st', next < x.off := by
  unfold takeCover at h
  simp only at h
  split at h
  · cases h
  · rename_i hf
    cases h
    intro x hx
    have := List.find?_eq_none.1 hf x hx
    simp at this; exact this

/-- When `drain` stops for want of a covering frame, the stash is all ahead of `next`. -/
theorem stash_ahead (fuel : Nat) (r : IRx) (st : List DF) (hf : st.length < fuel) :
    ∀ x ∈ (drain fuel r st).2.1, (drain fuel r st).1.next < x.off := by
  induction fuel generalizing r st with
  | zero => omega
  | succ n ih =>
    rcases h : takeCover r.next st with ⟨o, st1⟩
    cases o with
    | none =>
      simp only [drain, h]
      exact takeCover_ahead h
    | some f =>
      simp only [drain, h]
      have hl : st1.length < st.length := by
        unfold takeCover at h
        simp only at h
        split at h
        · rename_i g hg
          cases h
          have hm := List.mem_of_find?_eq_some hg
          rw [List.length_erase_of_mem hm]
          have := List.length_filter_le (fun f => decide (r.next < f.fin)) st
          have hp : 0 < (st.filter fun f => decide (r.next < f.fin)).length := List.length_pos_of_mem hm
          omega
        · cases h
      exact ih _ _ (by omega)

end Mochi.Link.Reasm
