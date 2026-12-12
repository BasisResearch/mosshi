import Mochi.Link.Impl

/-!
# The ring the holder runs (L3): bytes, slices, and the ring's files

`Mochi.Link.Impl.ITx` is the engine over `Array α`. For terminal output that
is a boxed array, 8 bytes per byte. The holder runs `BTx`, the same engine over
a `ByteArray`, and this file proves the two the same (`BTx.toI`):

* `write'_toI`, `recvAck_toI`: each step of `BTx` is the step of `ITx` (so,
  through `Impl.write_refines` and `recvAck_refines`, the model's step);
* `slice_toList`: a slice of the ring is the model's bytes at those offsets,
  so a datagram `data lo o (slice o n)` is the model's `send` step for the
  range `[o, o + n)` (`slice_sendable`);
* `burst_recv`: the slices of one burst received in order are received as the
  one frame covering them all (with `Impl.recvData_chunks`).

The ring as files (`docs/link-protocol.md` §3, "Files"):

* `lo_eq`: in every reachable state `lo = hi - cap`, so the ring's start is a
  function of how much was written: nothing but the bytes need be on disk;
* `recover_held`: the holder writes byte `o` to segment file `o / S` at
  position `o % S`, and deletes a segment once it is wholly below `lo`.
  Reading back the segments present gives exactly the model's retained bytes
  `written.drop lo`, and `recover` builds from them an engine state related to
  the model's state after `daemonRestart` (`recover_rel`).
-/

namespace Mochi.Link.Ring

open Mochi.Link Mochi.Link.Impl

structure BTx where
  buf : ByteArray := .empty
  start : Nat := 0
  lo : Nat := 0
  acked : Nat := 0
  peer : Nat := 0
  heard : Nat := 0
  rtxAt : Nat := 0

def BTx.toI (t : BTx) : ITx UInt8 :=
  { buf := t.buf.data, start := t.start, lo := t.lo, acked := t.acked, peer := t.peer,
    heard := t.heard, rtxAt := t.rtxAt }

def BTx.hi (t : BTx) : Nat := t.lo + (t.buf.size - t.start)

theorem size_data (b : ByteArray) : b.data.size = b.size := rfl

theorem hi_toI (t : BTx) : t.toI.hi = t.hi := rfl

def BTx.trim (t : BTx) : BTx := { t with start := t.start + 1, lo := t.lo + 1 }

def BTx.compact (t : BTx) : BTx :=
  if t.start * 2 ≥ t.buf.size ∧ 0 < t.start then { t with buf := t.buf.extract t.start t.buf.size, start := 0 } else t

/-- `ITx.write'` over bytes: the new state and `false` when the ring is full and may not drop. -/
def BTx.write' (c : Cfg) (now : Nat) (t : BTx) (a : UInt8) : BTx × Bool :=
  if t.hi - t.lo < c.cap then ({ t with buf := t.buf.push a }, true)
  else if t.lo < t.acked then (BTx.compact (BTx.trim { t with buf := t.buf.push a }), true)
  else if c.policy = .graced ∧ c.grace ≤ now - t.heard then (BTx.compact (BTx.trim { t with buf := t.buf.push a }), true)
  else (t, false)

def BTx.recvAck (now : Nat) (t : BTx) (inc n : Nat) : BTx :=
  if n ≤ t.hi ∧ t.peer ≤ inc then
    { t with acked := if t.peer < inc then n else max t.acked n, peer := inc, heard := now }
  else t

theorem compact_toI (t : BTx) : t.compact.toI = t.toI.compact := by
  unfold BTx.compact ITx.compact BTx.toI
  simp only [size_data]
  split <;> simp [ByteArray.data_extract]

theorem write'_toI (c : Cfg) (now : Nat) (t : BTx) (a : UInt8) :
    (t.write' c now a).1.toI = (t.toI.write' c now a).1 ∧ (t.write' c now a).2 = (t.toI.write' c now a).2 := by
  unfold BTx.write' ITx.write'
  rw [hi_toI]
  have e1 : t.toI.lo = t.lo := rfl
  have e2 : t.toI.acked = t.acked := rfl
  have e3 : t.toI.heard = t.heard := rfl
  rw [e1, e2, e3]
  split
  · exact ⟨by simp [BTx.toI, ByteArray.data_push], rfl⟩
  · split
    · refine ⟨?_, rfl⟩
      rw [compact_toI]; congr 1
    · split
      · refine ⟨?_, rfl⟩
        rw [compact_toI]; congr 1
      · exact ⟨rfl, rfl⟩

theorem recvAck_toI (now : Nat) (t : BTx) (inc n : Nat) : (t.recvAck now inc n).toI = t.toI.recvAck now inc n := by
  unfold BTx.recvAck ITx.recvAck
  rw [hi_toI]
  have e : t.toI.peer = t.peer := rfl
  rw [e]
  by_cases hc : n ≤ t.hi ∧ t.peer ≤ inc
  · simp only [hc]; rfl
  · simp only [hc, ite_false]

/-! ## Slices: what goes into a datagram -/

/-- Bytes `[o, o + n)` of the ring (cut at `hi`), for `lo ≤ o`. -/
def BTx.slice (t : BTx) (o n : Nat) : ByteArray :=
  t.buf.extract (t.start + (o - t.lo)) (t.start + (o - t.lo) + n)

theorem slice_toList {t : BTx} {tm : Tx UInt8} (h : TxR t.toI tm) (o n : Nat) (ho : t.lo ≤ o) :
    (t.slice o n).data.toList = ((tm.written.drop o).take n) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  have hl : tm.lo = t.lo := h4.symm
  have hd : tm.written.drop o = (t.buf.data.toList.drop t.start).drop (o - t.lo) := by
    have : t.buf.data.toList.drop t.start = tm.written.drop tm.lo := h1
    rw [this, List.drop_drop, hl]; congr 1; omega
  rw [hd, List.drop_drop, BTx.slice, ByteArray.data_extract, Array.toList_extract]
  unfold List.extract
  congr 1
  omega

/-- A slice inside the ring is a range the model may `send`. -/
theorem slice_sendable {t : BTx} {tm : Tx UInt8} (h : TxR t.toI tm) (o n : Nat) (ho : t.lo ≤ o) (hn : o + n ≤ t.hi) :
    tm.lo ≤ o ∧ o + n ≤ tm.hi ∧ (t.slice o n).data.toList = (tm.written.drop o).take n := by
  have hh := h.hi
  rw [hi_toI] at hh
  exact ⟨h.2.2.2.1 ▸ ho, hh ▸ hn, slice_toList h o n ho⟩

/-! ## A burst: consecutive chunks are one frame -/

/-- Chunks at consecutive offsets from `off`. -/
def chunkOffs {α} : Nat → List (List α) → List (Nat × List α)
  | _, [] => []
  | off, b :: bs => (off, b) :: chunkOffs (off + b.length) bs

theorem gapStep_next_ge {α} (r : Rx α) (lo : Nat) : lo ≤ (gapStep r lo).next := Impl.gapStep_next r lo

theorem recvData_next_ge {α} (r : Rx α) (lo off : Nat) (bs : List α) : lo ≤ (r.recvData lo off bs).next := by
  rw [recvData_eq]
  exact Nat.le_trans (gapStep_next_ge r lo) (dataStep_next _ _ _)

/-- Receiving the chunks of a burst in order is receiving the whole burst. -/
theorem burst_recv {α} (lo : Nat) (b : List α) (bs : List (List α)) (off : Nat) (r : Rx α) :
    (chunkOffs off (b :: bs)).foldl (fun r p => r.recvData lo p.1 p.2) r = r.recvData lo off (b ++ bs.flatten) := by
  induction bs generalizing b off r with
  | nil => simp [chunkOffs]
  | cons c cs ih =>
    have e1 : chunkOffs off (b :: c :: cs) = (off, b) :: chunkOffs (off + b.length) (c :: cs) := rfl
    rw [e1, List.foldl_cons, ih c (off + b.length) (r.recvData lo off b), recvData_chunks,
      List.flatten_cons]

/-! ## `lo` is a function of `hi` -/

theorem write_lo {α} (c : Cfg) (now : Nat) (t t' : Tx α) (a : α) (h : Tx.write c now t a = some t')
    (hi : t.lo = t.hi - c.cap) (hc : 0 < c.cap) : t'.lo = t'.hi - c.cap := by
  unfold Tx.write at h
  unfold Tx.hi at *
  split at h
  · cases h; simp; omega
  · split at h
    · cases h; simp; omega
    · split at h
      · cases h; simp; omega
      · cases h

theorem lo_step {α} {D : Option Nat} {s s' : Stream α} (h : Step D s s') (hc : 0 < s.cfg.cap)
    (hi : s.tx.lo = s.tx.hi - s.cfg.cap) : s'.tx.lo = s'.tx.hi - s'.cfg.cap := by
  cases h with
  | write a t hw => exact write_lo _ _ _ _ _ hw hi hc
  | send => exact hi
  | fire => exact hi
  | ack => exact hi
  | deliver i hl =>
    simp only
    generalize (s.wire[i]'hl).f = f
    cases f <;> simp only [Stream.recv]
    · exact hi
    · unfold Tx.recvAck; split <;> exact hi
  | tick => exact hi
  | drop => exact hi
  | dup => exact hi
  | freeze => exact hi
  | clientRestart => exact hi
  | daemonRestart => exact hi

theorem cfg_step {α} {D : Option Nat} {s s' : Stream α} (h : Step D s s') : s.cfg = s'.cfg := by
  cases h <;> first | rfl | (simp only [Stream.recv]; split <;> rfl) | skip
  all_goals (rename_i i hl; simp only; generalize (s.wire[i]'hl).f = f; cases f <;> rfl)

theorem lo_star {α} {D : Option Nat} {s s' : Stream α} (h : Star (Step D) s s') (hc : 0 < s.cfg.cap)
    (hi : s.tx.lo = s.tx.hi - s.cfg.cap) : s'.tx.lo = s'.tx.hi - s'.cfg.cap := by
  induction h with
  | refl => exact hi
  | step hs _ ih =>
    have hcfg : _ = _ := cfg_step hs
    exact ih (hcfg ▸ hc) (lo_step hs hc hi)

/-- The ring's start is `hi - cap`: only the bytes need be stored. -/
theorem lo_eq {α} {s : Stream α} (h : Reachable s) : s.tx.lo = s.tx.hi - s.cfg.cap := by
  obtain ⟨hc, -, hs⟩ := h
  have := lo_star hs hc (by simp [Stream.init, Tx.hi])
  exact this

/-! ## The ring's files: segments of `S` bytes -/

/-- Segment `k` of `w`: bytes `[k S, (k + 1) S)`. -/
def seg {α} (S : Nat) (w : List α) (k : Nat) : List α := (w.drop (k * S)).take S

/-- The segments from `k`, `n` of them, joined. -/
theorem segs_join {α} (S : Nat) (w : List α) (k n : Nat) :
    ((List.range' k n).map (seg S w)).flatten = (w.drop (k * S)).take (n * S) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, List.flatten_cons, ih (k + 1), seg]
    rw [show (n + 1) * S = S + n * S by rw [Nat.succ_mul]; omega, List.take_add, List.drop_drop,
      show (k + 1) * S = k * S + S by rw [Nat.succ_mul]]

/-- The segments that hold `[lo, hi)`: indices `lo / S ..< (hi + S - 1) / S`. -/
def live (S lo hi : Nat) : List Nat := List.range' (lo / S) ((hi + S - 1) / S - lo / S)

/-- Reassemble the ring from the segments present. -/
def join {α} (S lo : Nat) (segs : List (List α)) : List α := segs.flatten.drop (lo - lo / S * S)

/-- The segments present on disk, read back in order, give the model's ring. -/
theorem recover_held {α} (S : Nat) (hS : 0 < S) (w : List α) (lo : Nat) (hlo : lo ≤ w.length) :
    join S lo ((live S lo w.length).map (seg S w)) = w.drop lo := by
  unfold join live
  rw [segs_join]
  have hk : lo / S * S ≤ lo := Nat.div_mul_le_self lo S
  have hend : w.length ≤ lo / S * S + ((w.length + S - 1) / S - lo / S) * S := by
    have h1 : w.length ≤ (w.length + S - 1) / S * S := by
      have := Nat.lt_div_mul_add (a := w.length + S - 1) hS
      have h2 := Nat.div_add_mod (w.length + S - 1) S
      have h3 := Nat.mod_lt (w.length + S - 1) hS
      rw [Nat.mul_comm] at h2
      omega
    have h4 : lo / S ≤ (w.length + S - 1) / S := Nat.div_le_div_right (by omega)
    rw [Nat.sub_mul]
    have h5 : lo / S * S ≤ (w.length + S - 1) / S * S := Nat.mul_le_mul_right S h4
    omega
  rw [List.drop_take, List.drop_drop, List.take_of_length_le]
  · congr 1; omega
  · simp; omega

/-- The engine state rebuilt from the ring's bytes: the model's state after
`daemonRestart`, with the bytes held from index 0. -/
def recover (cap now : Nat) (held : ByteArray) (hi : Nat) : BTx :=
  { buf := held, start := 0, lo := hi - cap, acked := 0, peer := 0, heard := now, rtxAt := now }

theorem recover_rel {s : Stream UInt8} (h : Reachable s) (held : ByteArray)
    (hh : held.data.toList = s.tx.written.drop (s.tx.hi - s.cfg.cap)) :
    TxR (recover s.cfg.cap s.now held s.tx.hi).toI
      { s.tx with acked := 0, peer := 0, heard := s.now, rtxAt := s.now } := by
  have hl := lo_eq h
  have hb := (Stream.ack_sound h).1
  refine ⟨?_, ?_, by simp [recover, BTx.toI], ?_, rfl, rfl, rfl, rfl⟩
  · simp only [ITx.held, recover, BTx.toI, List.drop_zero]; rw [hh, hl]
  · simp only; unfold Tx.hi at hb; exact hb
  · simp [recover, BTx.toI, hl]

end Mochi.Link.Ring
