/-!
# Local echo prediction for `mosshi attach` (L3)

Typed characters are shown at once at the cursor through kitty's pre-edit
overlay (our kitty's OSC 7766: `ESC ] 7766 ; TEXT ESC \`), and dropped as the
host's real echo arrives, so a slow link's round trip is not felt while
typing. A port of `cove-remote`'s predictor (`cove/remote/predict.go`), which
the link path bypasses (cove-remote execs `mosshi attach`).

The overlay is a display layer only: a wrong guess (a password prompt, vim's
normal mode) never reaches the screen or the scrollback; it disappears.
Predictions are shown only after three have been confirmed, only while the
measured echo time is at least 20 ms (always, with `--predict on`), and stop
when one is not confirmed in time.

What is proved here (`wrap_output`, `wrap_at_ground`): the host's output is
passed on unchanged and whole, with at most an overlay before it (lifting the
old one) and one after it; and an overlay is only ever put where the output
stream is between escape sequences, so it cannot split one.
-/

namespace CoveLink.Predict

/-- `ESC ] 7766 ;` -/
def oscL : List UInt8 := [0x1b, 0x5d, 0x37, 0x37, 0x36, 0x36, 0x3b]
/-- `ESC \` -/
def stL : List UInt8 := [0x1b, 0x5c]
/-- The overlay showing `w` (empty: none). -/
def overlayL (w : List UInt8) : List UInt8 := oscL ++ w ++ stL

/-- Bytes of a UTF-8 sequence from its first byte (0: not a first byte). -/
def utf8Len (c : UInt8) : Nat :=
  if c < 0x80 then 1 else if c >>> 5 == 6 then 2 else if c >>> 4 == 14 then 3 else if c >>> 3 == 30 then 4 else 0

/-- Where a byte stream is: ground (0), after ESC (1), in a CSI (2), in an
OSC/DCS/APC string (3), at an ESC inside one (4); and a partial UTF-8 character. -/
structure Scan where
  state : Nat := 0
  utf : List UInt8 := []
  deriving Inhabited, BEq

def Scan.ground (a : Scan) : Bool := a.state == 0 && a.utf.isEmpty

/-- One byte: the new position, and the printable character it completes, if any. -/
def Scan.step (a : Scan) (c : UInt8) : Scan × Option (List UInt8) :=
  match a.state with
  | 0 =>
    if !a.utf.isEmpty || c ≥ 0x80 then
      let u := a.utf ++ [c]
      let need := utf8Len (u.headD 0)
      if need == 0 || u.length > 4 then ({ a with utf := [] }, none)
      else if u.length == need then ({ a with utf := [] }, some u)
      else ({ a with utf := u }, none)
    else if c == 0x1b then ({ a with state := 1 }, none)
    else if 0x20 ≤ c && c < 0x7f then (a, some [c])
    else (a, none)
  | 1 =>
    if c == 0x5b then ({ a with state := 2 }, none)
    else if c == 0x5d || c == 0x50 || c == 0x5f || c == 0x5e || c == 0x58 then ({ a with state := 3 }, none)
    else if 0x20 ≤ c && c ≤ 0x2f then (a, none)   -- an intermediate: ESC ( B etc.
    else ({ a with state := 0 }, none)
  | 2 =>
    if 0x40 ≤ c && c ≤ 0x7e then ({ a with state := 0 }, none)
    else if c == 0x1b then ({ a with state := 1 }, none)
    else (a, none)
  | 3 =>
    if c == 0x07 then ({ a with state := 0 }, none)
    else if c == 0x1b then ({ a with state := 4 }, none)
    else (a, none)
  | _ => if c == 0x5c then ({ a with state := 0 }, none) else ({ a with state := 3 }, none)

structure P where
  /-- The terminal has the overlay (and prediction is not off). -/
  enabled : Bool := false
  /-- Show it however fast the echo comes back. -/
  always : Bool := false
  /-- Typed, not yet echoed: the character's bytes and when (ms). -/
  pend : Array (List UInt8 × Nat) := #[]
  streak : Nat := 0
  confident : Bool := false
  /-- The overlay on screen now. -/
  shown : List UInt8 := []
  out : Scan := {}
  inS : Scan := {}
  /-- Smoothed echo time (ms), from confirmed predictions. -/
  srtt : Nat := 0
  deriving Inhabited

def P.threshold (p : P) : Nat := if p.always then 0 else 20

/-- Learn from what was typed. -/
def P.onInput (p : P) (now : Nat) (b : List UInt8) : P := Id.run do
  let mut p := p
  for c in b do
    if p.inS.state != 0 || c == 0x1b then
      -- Escape sequences (arrows, mouse, paste brackets) move the cursor in
      -- ways not modelled: stop predicting until the screen catches up.
      p := { p with inS := (p.inS.step c).1, pend := #[] }
    else if p.inS.utf.isEmpty && (c == 0x7f || c == 0x08) then
      p := { p with pend := p.pend.pop }
    else if p.inS.utf.isEmpty && c < 0x20 then
      p := { p with pend := #[] }   -- enter, tab, control keys
    else
      let (s, o) := p.inS.step c
      p := { p with inS := s }
      if let some u := o then p := { p with pend := p.pend.push (u, now) }
  return p

/-- Give up on predictions the host has not echoed in time. -/
def P.expire (p : P) (now : Nat) : P :=
  match p.pend[0]? with
  | some (_, t) =>
    -- Before any echo was timed, wait long enough for a slow link's first one
    -- (with 300 ms, a link of 800 ms round trip never confirmed a prediction).
    let limit := if p.srtt == 0 then 5000 else max 300 (3 * p.srtt)
    if now - t > limit then { p with pend := #[], confident := false, streak := 0 } else p
  | none => p

/-- Check the host's output against the predictions. -/
def P.onOutput (p : P) (now : Nat) (b : List UInt8) : P := Id.run do
  let mut p := p
  for c in b do
    let (s, o) := p.out.step c
    p := { p with out := s }
    if let some u := o then
      if let some (v, t) := p.pend[0]? then
        if u == v then
          let sample := now - t
          let srtt := if p.srtt == 0 then sample else (7 * p.srtt + sample) / 8
          p := { p with pend := p.pend.extract 1 p.pend.size, streak := p.streak + 1, srtt,
                        confident := p.confident || p.streak + 1 ≥ 3 }
  return p.expire now

/-- What the overlay should show. -/
def P.want (p : P) : List UInt8 :=
  if p.enabled && !p.pend.isEmpty && p.confident && p.srtt ≥ p.threshold then
    p.pend.toList.flatMap (·.1)
  else []

/-- The overlay update to write now, if it is safe to (the output is between
escape sequences); `force` sends it again even if unchanged (the cursor moved). -/
def P.refresh (p : P) (force : Bool) : P × List UInt8 :=
  if !p.enabled || !p.out.ground then (p, []) else
  let w := p.want
  if w == p.shown && !(force && !w.isEmpty) then (p, []) else
  ({ p with shown := w }, overlayL w)

/-- Lift the overlay (before exiting, or writing something of our own). -/
def P.clear (p : P) : P × List UInt8 :=
  if !p.enabled || p.shown.isEmpty then (p, []) else ({ p with shown := [] }, overlayL [])

/-- What to write for a chunk of the host's output: the overlay lifted before
it and put back (at the new cursor) after it. -/
def P.wrap (p : P) (now : Nat) (out : List UInt8) : P × List UInt8 :=
  if !p.enabled then (p, out) else
  let (p1, pre) := if !p.shown.isEmpty && p.out.ground then ({ p with shown := [] }, overlayL []) else (p, [])
  let p2 := p1.onOutput now out
  let (p3, post) := p2.refresh true
  (p3, pre ++ out ++ post)

/-! ## What the predictor may write -/

/-- Empty, or one overlay. -/
def OverlayOrNone (x : List UInt8) : Prop := x = [] ∨ ∃ w, x = overlayL w

theorem refresh_spec (p : P) (f : Bool) :
    OverlayOrNone (p.refresh f).2 ∧ ((p.refresh f).2 ≠ [] → p.out.ground = true) ∧ (p.refresh f).1.out = p.out := by
  unfold P.refresh
  dsimp only
  split
  · exact ⟨Or.inl rfl, fun h => absurd rfl h, rfl⟩
  · next h1 =>
    have hg : p.out.ground = true := by
      revert h1; cases p.enabled <;> cases p.out.ground <;> simp
    split
    · exact ⟨Or.inl rfl, fun h => absurd rfl h, rfl⟩
    · exact ⟨Or.inr ⟨_, rfl⟩, fun _ => hg, rfl⟩

/-- The host's output passes through unchanged and whole: at most an overlay
before it and one after it. -/
theorem wrap_output (p : P) (now : Nat) (out : List UInt8) :
    ∃ pre post, (p.wrap now out).2 = pre ++ out ++ post ∧ OverlayOrNone pre ∧ OverlayOrNone post := by
  unfold P.wrap
  dsimp only
  split
  · exact ⟨[], [], by simp, Or.inl rfl, Or.inl rfl⟩
  · split
    · exact ⟨_, _, rfl, Or.inr ⟨[], rfl⟩, (refresh_spec _ true).1⟩
    · exact ⟨_, _, rfl, Or.inl rfl, (refresh_spec _ true).1⟩

/-- An overlay is only put where the output stream is between escape
sequences: the one before the chunk where the stream was, the one after it
where the chunk left it. -/
theorem wrap_at_ground (p : P) (now : Nat) (out : List UInt8) :
    ∃ pre post, (p.wrap now out).2 = pre ++ out ++ post ∧
      (pre ≠ [] → p.out.ground = true) ∧ (post ≠ [] → (p.wrap now out).1.out.ground = true) := by
  unfold P.wrap
  dsimp only
  split
  · exact ⟨[], [], by simp, fun h => absurd rfl h, fun h => absurd rfl h⟩
  · split
    · next h =>
      have hg : p.out.ground = true := by
        revert h; cases p.out.ground <;> simp
      refine ⟨_, _, rfl, fun _ => hg, fun hp => ?_⟩
      rw [(refresh_spec _ true).2.2]; exact (refresh_spec _ true).2.1 hp
    · refine ⟨_, _, rfl, fun h => absurd rfl h, fun hp => ?_⟩
      rw [(refresh_spec _ true).2.2]; exact (refresh_spec _ true).2.1 hp

/-! ## The terminal's answer to the probe -/

/-- `ESC [ ? 7766 $ p`: asks kitty whether it has the overlay. -/
def probeL : List UInt8 := [0x1b, 0x5b, 0x3f, 0x37, 0x37, 0x36, 0x36, 0x24, 0x70]

/-- Find the answer `ESC [ ? 7766 ; N $ y` in typed input: the input without it,
and whether the overlay is there (N is 1 or 3). -/
def takeReply (b : List UInt8) : Option (List UInt8 × Bool) :=
  go [] b
where
  go (acc : List UInt8) : List UInt8 → Option (List UInt8 × Bool)
    | 0x1b :: 0x5b :: 0x3f :: 0x37 :: 0x37 :: 0x36 :: 0x36 :: 0x3b :: n :: 0x24 :: 0x79 :: rest =>
      some (acc.reverse ++ rest, n == 0x31 || n == 0x33)
    | x :: rest => go (x :: acc) rest
    | [] => none

end CoveLink.Predict
