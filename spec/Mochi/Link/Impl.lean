import Mochi.Link.Stream

/-!
# The stream engine the daemon runs (L3), and its refinement of the model

The model's sender keeps everything ever written (`Tx.written`, ghost) and its
receiver keeps everything delivered (`Rx.out`). The engine keeps only:

* sender: the ring, `buf` from index `start` (bytes `lo ..< hi`), and the
  model's volatile fields as they are;
* receiver: `inc`, `next`, `ackAt`, and it *emits* events instead of
  keeping them.

`TxR i t` / `RxR i r` relate engine and model states. Proved:

* `write_refines`, `recvAck_refines`, `resend_refines`: each sender step of
  the engine is the model's step, and `ITx.resend` sends the model's frame;
* `recvData_refines`: the receiver takes the model's step and emits exactly
  the events the model appends to `out`;
* `recvData_chunks`: a frame split into consecutive chunks (the datagrams of
  one retransmission, in order) is received exactly as the whole frame. This
  is the in-order case of the reassembly obligation of `docs/link-protocol.md`
  §3; out-of-order datagrams are dropped, as the model drops a frame past
  `next`, and retransmitted.

So every theorem of `Spec` about the model holds of the engine's observable
behaviour (the frames it sends, the events it emits).
-/

namespace Mochi.Link.Impl

open Mochi.Link

structure ITx (α : Type) where
  /-- The ring: bytes `lo ..< hi` are `buf[start:]`. -/
  buf : Array α := #[]
  start : Nat := 0
  lo : Nat := 0
  acked : Nat := 0
  peer : Nat := 0
  heard : Nat := 0
  rtxAt : Nat := 0
  deriving Repr

def ITx.hi {α} (t : ITx α) : Nat := t.lo + (t.buf.size - t.start)

/-- The ring as a list (proofs only). -/
def ITx.held {α} (t : ITx α) : List α := t.buf.toList.drop t.start

/-- The engine sender `i` implements model sender `t`. -/
def TxR {α} (i : ITx α) (t : Tx α) : Prop :=
  i.held = t.written.drop t.lo ∧ t.lo ≤ t.written.length ∧ i.start ≤ i.buf.size ∧
  i.lo = t.lo ∧ i.acked = t.acked ∧ i.peer = t.peer ∧ i.heard = t.heard ∧ i.rtxAt = t.rtxAt

theorem TxR.hi {α} {i : ITx α} {t : Tx α} (h : TxR i t) : i.hi = t.hi := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  have : i.held.length = t.written.length - t.lo := by rw [h1, List.length_drop]
  unfold ITx.held at this; simp only [List.length_drop, Array.length_toList] at this
  unfold ITx.hi Tx.hi; omega

/-- Drop the oldest held byte (the ring's start moves; `compact` reclaims space). -/
def ITx.trim {α} (t : ITx α) : ITx α := { t with start := t.start + 1, lo := t.lo + 1 }

/-- Reclaim the space before `start` (amortised: only when it is half the buffer). -/
def ITx.compact {α} (t : ITx α) : ITx α :=
  if t.start * 2 ≥ t.buf.size ∧ 0 < t.start then { t with buf := t.buf.extract t.start t.buf.size, start := 0 } else t

/-- (Each branch uses `t` once, after its tests, so the push is in place.) -/
def ITx.write {α} (c : Cfg) (now : Nat) (t : ITx α) (a : α) : Option (ITx α) :=
  if t.hi - t.lo < c.cap then some { t with buf := t.buf.push a }
  else if t.lo < t.acked then some (ITx.compact (ITx.trim { t with buf := t.buf.push a }))
  else if c.policy = .graced ∧ c.grace ≤ now - t.heard then some (ITx.compact (ITx.trim { t with buf := t.buf.push a }))
  else none

/-- `write` for the runtime: the unchanged state and `false` when the ring is
full, so the caller never keeps the old state alive and the push stays in place. -/
def ITx.write' {α} (c : Cfg) (now : Nat) (t : ITx α) (a : α) : ITx α × Bool :=
  if t.hi - t.lo < c.cap then ({ t with buf := t.buf.push a }, true)
  else if t.lo < t.acked then (ITx.compact (ITx.trim { t with buf := t.buf.push a }), true)
  else if c.policy = .graced ∧ c.grace ≤ now - t.heard then (ITx.compact (ITx.trim { t with buf := t.buf.push a }), true)
  else (t, false)

theorem write'_eq {α} (c : Cfg) (now : Nat) (t : ITx α) (a : α) :
    ITx.write' c now t a = match ITx.write c now t a with | some t' => (t', true) | none => (t, false) := by
  unfold ITx.write' ITx.write
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

def ITx.recvAck {α} (now : Nat) (t : ITx α) (inc n : Nat) : ITx α :=
  if n ≤ t.hi ∧ t.peer ≤ inc then
    { t with acked := if t.peer < inc then n else max t.acked n, peer := inc, heard := now }
  else t

def ITx.resend {α} (t : ITx α) : Frame α :=
  let from_ := max t.lo t.acked
  .data t.lo from_ (t.held.drop (from_ - t.lo))

theorem compact_rel {α} {i : ITx α} {t : Tx α} (h : TxR i t) : TxR (ITx.compact i) t := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  unfold ITx.compact
  split
  · refine ⟨?_, h2, by simp, h4, h5, h6, h7, h8⟩
    rw [← h1]; unfold ITx.held
    simp only [Array.toList_extract, List.extract, List.drop_zero]
    exact List.take_of_length_le (by simp)
  · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem push_rel {α} {i : ITx α} {t : Tx α} (h : TxR i t) (a : α) :
    TxR { i with buf := i.buf.push a } { t with written := t.written ++ [a] } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨?_, by simp; omega, by simp; omega, h4, h5, h6, h7, h8⟩
  unfold ITx.held at *
  simp only [Array.toList_push]
  rw [List.drop_append_of_le_length (by simpa using h3), List.drop_append_of_le_length h2, h1]

theorem trim_rel {α} {i : ITx α} {t : Tx α} (h : TxR i t) (hs : i.start < i.buf.size) :
    TxR (ITx.trim i) { t with lo := t.lo + 1 } := by
  have hh := h.hi
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hl : t.lo < t.written.length := by unfold ITx.hi Tx.hi at hh; omega
  refine ⟨?_, by simp only; omega, by simp [ITx.trim]; omega, by simp [ITx.trim, h4], h5, h6, h7, h8⟩
  unfold ITx.trim ITx.held at *
  simp only
  rw [← List.drop_drop, h1, List.drop_drop, Nat.add_comm]

theorem write_refines {α} (c : Cfg) (now : Nat) {i : ITx α} {t : Tx α} (h : TxR i t) (a : α) :
    (ITx.write c now i a).isSome = (Tx.write c now t a).isSome ∧
    ∀ i' t', ITx.write c now i a = some i' → Tx.write c now t a = some t' → TxR i' t' := by
  have hh := h.hi
  have hp := push_rel h a
  have h3 := h.2.2.1
  have hs : ({ i with buf := i.buf.push a } : ITx α).start < ({ i with buf := i.buf.push a } : ITx α).buf.size := by
    simp; omega
  have ht := compact_rel (trim_rel hp hs)
  have h4 := h.2.2.2.1
  have h5 := h.2.2.2.2.1
  have h7 := h.2.2.2.2.2.2.1
  unfold ITx.write Tx.write
  by_cases c1 : t.hi - t.lo < c.cap
  · rw [if_pos (by rw [hh, h4]; exact c1), if_pos c1]
    exact ⟨rfl, fun i' t' e1 e2 => by cases e1; cases e2; exact hp⟩
  · rw [if_neg (by rw [hh, h4]; exact c1), if_neg c1]
    by_cases c2 : t.lo < t.acked
    · rw [if_pos (by rw [h4, h5]; exact c2), if_pos c2]
      exact ⟨rfl, fun i' t' e1 e2 => by cases e1; cases e2; exact ht⟩
    · rw [if_neg (by rw [h4, h5]; exact c2), if_neg c2]
      by_cases c3 : c.policy = .graced ∧ c.grace ≤ now - t.heard
      · rw [if_pos (by rw [h7]; exact c3), if_pos c3]
        refine ⟨rfl, fun i' t' e1 e2 => ?_⟩
        cases e1; cases e2
        obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := ht
        exact ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩
      · rw [if_neg (by rw [h7]; exact c3), if_neg c3]
        exact ⟨rfl, fun _ _ e => by cases e⟩

theorem recvAck_refines {α} (now : Nat) {i : ITx α} {t : Tx α} (h : TxR i t) (inc n : Nat) :
    TxR (i.recvAck now inc n) (t.recvAck now inc n) := by
  have hh := h.hi
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  unfold ITx.recvAck Tx.recvAck
  rw [hh, h6]
  split
  · exact ⟨h1, h2, h3, h4, by rw [h5], rfl, rfl, h8⟩
  · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem resend_refines {α} {i : ITx α} {t : Tx α} (h : TxR i t) : i.resend = t.resend := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h
  unfold ITx.resend Tx.resend
  rw [h1, h4, h5]
  dsimp only
  rw [List.drop_drop]
  congr 2
  omega

/-! ## Receiver -/

structure IRx where
  inc : Nat := 0
  next : Nat := 0
  ackAt : Nat := 0
  deriving Repr, DecidableEq

def RxR {α} (i : IRx) (r : Rx α) : Prop := i.inc = r.inc ∧ i.next = r.next ∧ i.ackAt = r.ackAt

/-- The receiver step, emitting the events it delivers. -/
def IRx.recvData {α} (r : IRx) (lo off : Nat) (bs : List α) : IRx × List (Ev α) :=
  let (r, ev) := if r.next < lo then ({ r with next := lo }, [Ev.gap (lo - r.next)]) else (r, [])
  if off ≤ r.next ∧ r.next < off + bs.length then
    ({ r with next := off + bs.length }, ev ++ (bs.drop (r.next - off)).map Ev.data)
  else (r, ev)

theorem recvData_refines {α} {i : IRx} {r : Rx α} (h : RxR i r) (lo off : Nat) (bs : List α) :
    RxR (i.recvData lo off bs).1 (r.recvData lo off bs) ∧
      (r.recvData lo off bs).out = r.out ++ (i.recvData lo off bs).2 := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold IRx.recvData Rx.recvData
  by_cases g : r.next < lo
  · have g' : i.next < lo := h2 ▸ g
    rw [if_pos g, if_pos g']
    dsimp only
    by_cases c : off ≤ lo ∧ lo < off + bs.length
    · rw [if_pos c, if_pos c]
      exact ⟨⟨h1, rfl, h3⟩, by simp [h2, List.append_assoc]⟩
    · rw [if_neg c, if_neg c]
      exact ⟨⟨h1, rfl, h3⟩, by simp [h2]⟩
  · have g' : ¬ i.next < lo := h2 ▸ g
    rw [if_neg g, if_neg g']
    dsimp only
    by_cases c : off ≤ r.next ∧ r.next < off + bs.length
    · have c' : off ≤ i.next ∧ i.next < off + bs.length := h2 ▸ c
      rw [if_pos c, if_pos c']
      exact ⟨⟨h1, rfl, h3⟩, by simp [h2]⟩
    · have c' : ¬ (off ≤ i.next ∧ i.next < off + bs.length) := h2 ▸ c
      rw [if_neg c, if_neg c']
      exact ⟨⟨h1, h2, h3⟩, by simp⟩

/-! ## A burst: one frame sent as consecutive chunks -/

theorem gapStep_noop {α} (r : Rx α) (lo : Nat) (h : lo ≤ r.next) : gapStep r lo = r := by
  unfold gapStep; rw [if_neg (by omega)]

theorem gapStep_next {α} (r : Rx α) (lo : Nat) : lo ≤ (gapStep r lo).next := by
  unfold gapStep; split
  · exact Nat.le_refl _
  · omega

theorem dataStep_next {α} (r : Rx α) (off : Nat) (bs : List α) : r.next ≤ (dataStep r off bs).next := by
  unfold dataStep; split
  · show r.next ≤ off + bs.length; omega
  · exact Nat.le_refl _

theorem dataStep_append {α} (r : Rx α) (off : Nat) (b1 b2 : List α) :
    dataStep (dataStep r off b1) (off + b1.length) b2 = dataStep r off (b1 ++ b2) := by
  by_cases c1 : off ≤ r.next ∧ r.next < off + b1.length
  · have e1 : dataStep r off b1 = { r with next := off + b1.length, out := r.out ++ (b1.drop (r.next - off)).map Ev.data } := by
      unfold dataStep; rw [if_pos c1]
    rw [e1]
    by_cases hb : b2 = []
    · subst hb
      unfold dataStep
      rw [if_neg (by simp), if_pos (by simp; omega)]
      simp
    · have hl : 0 < b2.length := List.length_pos_iff.2 hb
      unfold dataStep
      rw [if_pos (by simp only; omega), if_pos (by simp only [List.length_append]; omega)]
      simp only [Nat.sub_self, List.drop_zero, List.length_append, Nat.add_assoc,
        List.drop_append_of_le_length (show r.next - off ≤ b1.length by omega), List.map_append,
        List.append_assoc]
  · have e1 : dataStep r off b1 = r := by unfold dataStep; rw [if_neg c1]
    rw [e1]
    unfold dataStep
    by_cases c0 : r.next < off
    · rw [if_neg (by omega), if_neg (by omega)]
    · have c0' : off + b1.length ≤ r.next := by omega
      by_cases c2 : r.next < off + b1.length + b2.length
      · rw [if_pos ⟨c0', c2⟩, if_pos ⟨by omega, by simp only [List.length_append]; omega⟩]
        simp only [List.length_append, Nat.add_assoc, List.drop_append, List.drop_of_length_le
          (show b1.length ≤ r.next - off by omega), List.nil_append]
        rw [Nat.sub_sub]
      · have n1 : ¬ (off + b1.length ≤ r.next ∧ r.next < off + b1.length + b2.length) := fun hc => c2 hc.2
        have n2 : ¬ (off ≤ r.next ∧ r.next < off + (b1 ++ b2).length) := fun hc => c2 (by
          have := hc.2; simp only [List.length_append] at this; omega)
        rw [if_neg n1, if_neg n2]

/-- Receiving `bs₁` then `bs₂` (the next chunk, same `lo`) is receiving `bs₁ ++ bs₂`:
the datagrams of one retransmission, arriving in order, are the model's one frame. -/
theorem recvData_chunks {α} (r : Rx α) (lo off : Nat) (b1 b2 : List α) :
    (r.recvData lo off b1).recvData lo (off + b1.length) b2 = r.recvData lo off (b1 ++ b2) := by
  rw [recvData_eq, recvData_eq, recvData_eq,
    gapStep_noop _ lo (Nat.le_trans (gapStep_next r lo) (dataStep_next _ _ _)), dataStep_append]

end Mochi.Link.Impl
