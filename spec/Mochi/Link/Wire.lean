/-!
# The wire codec (L3): frames and datagrams as bytes

`docs/link-protocol.md` §3. A datagram is `[link id u64][seq u32]` (little
endian) followed by frames; a frame is a tag byte and its fields, numbers as
LEB128 varints, byte strings as a varint length and the bytes.

Proved here:
* `decode_encode`: every frame decodes back from its encoding, whatever bytes
  follow it, so frames can be packed back to back;
* `decodeAll_encodeAll` and `unpack_pack`: a datagram decodes to exactly its
  header and frames;
* decoding is total (`Option`): garbage is rejected, never a crash.

Lists of `UInt8` keep the proofs simple; the program converts at the edge.
-/

namespace Mochi.Link.Wire

/-! ## Varints (LEB128) -/

def venc (n : Nat) : List UInt8 :=
  if n < 128 then [n.toUInt8] else (n % 128 + 128).toUInt8 :: venc (n / 128)
termination_by n
decreasing_by omega

def vdec : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | b :: rest =>
    if b.toNat < 128 then some (b.toNat, rest)
    else (vdec rest).map fun (m, r) => (b.toNat - 128 + 128 * m, r)

theorem toNat_toUInt8 {n : Nat} (h : n < 256) : n.toUInt8.toNat = n := by
  simp [Nat.toUInt8, UInt8.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem vdec_venc (n : Nat) (r : List UInt8) : vdec (venc n ++ r) = some (n, r) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [venc]
    split
    · rename_i h
      simp only [List.singleton_append, vdec, toNat_toUInt8 (by omega : n < 256), if_pos h]
    · rename_i h
      simp only [List.cons_append, vdec]
      rw [toNat_toUInt8 (by omega), if_neg (by omega), ih (n / 128) (by omega)]
      simp only [Option.map_some]
      congr 2
      omega

/-! ## Fixed width, little endian -/

def le : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, n => (n % 256).toUInt8 :: le k (n / 256)

def unle : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * unle bs

theorem le_length (k n : Nat) : (le k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [le, ih]

theorem unle_le (k n : Nat) : unle (le k n) = n % 256 ^ k := by
  induction k generalizing n with
  | zero => simp [le, unle, Nat.mod_one]
  | succ k ih =>
    simp only [le, unle, ih, toNat_toUInt8 (Nat.mod_lt _ (by omega))]
    rw [Nat.pow_succ, Nat.mul_comm (256 ^ k) 256, Nat.mod_mul, Nat.add_comm]

/-! ## Byte strings -/

def benc (bs : List UInt8) : List UInt8 := venc bs.length ++ bs

def bdec (l : List UInt8) : Option (List UInt8 × List UInt8) := do
  let (n, r) ← vdec l
  if n ≤ r.length then some (r.take n, r.drop n) else none

theorem bdec_benc (bs r : List UInt8) : bdec (benc bs ++ r) = some (bs, r) := by
  unfold bdec benc
  rw [List.append_assoc, vdec_venc]
  simp

/-! ## Frames -/

/-- A frame on the wire. `stream`: 0 `in`, 1 `ctl`, 2 `out`. -/
inductive Frame where
  | data (sess stream lo off : Nat) (bytes : List UInt8)
  | ack (sess stream inc next : Nat)
  | credit (sess n : Nat)
  | hello (daemonInc clientInc : Nat)
  | ping (t : Nat)
  | pong (t : Nat)
  | life (op sess : Nat)   -- 0 open, 1 close, 2 attach, 3 detach, 4 restart
  | resize (sess rows cols : Nat)
  | exit (sess code : Nat)   -- the session's program exited with `code`
  /-- Open channel `sess` of a link onto a session: `spec` is JSON
  (`{session, cwd, cmd, rows, cols, create}`). Repeating it is harmless. -/
  | opn (sess : Nat) (spec : List UInt8)
  /-- Channel `sess` is closed (or could not open), and why. -/
  | cls (sess : Nat) (why : List UInt8)
  /-- Link report: the highest datagram `seq` received, and how many arrived (AIMD). -/
  | rpt (hi count : Nat)
  /-- The next frame of channel `sess` in this datagram is its `n`th (from 0). -/
  | mark (sess n : Nat)
  /-- Session `sess`'s input ends at in-stream offset `n` (pipe mode: the
  holder closes the program's stdin once it has received up to `n`). -/
  | eof (sess n : Nat)
  deriving Repr, DecidableEq

def encode : Frame → List UInt8
  | .data s st lo off b => 0 :: venc s ++ venc st ++ venc lo ++ venc off ++ benc b
  | .ack s st i n => 1 :: venc s ++ venc st ++ venc i ++ venc n
  | .credit s n => 2 :: venc s ++ venc n
  | .hello d c => 3 :: venc d ++ venc c
  | .ping t => 4 :: venc t
  | .pong t => 5 :: venc t
  | .life o s => 6 :: venc o ++ venc s
  | .resize s r c => 7 :: venc s ++ venc r ++ venc c
  | .exit s c => 8 :: venc s ++ venc c
  | .opn s b => 9 :: venc s ++ benc b
  | .cls s b => 10 :: venc s ++ benc b
  | .rpt h c => 11 :: venc h ++ venc c
  | .mark s n => 12 :: venc s ++ venc n
  | .eof s n => 13 :: venc s ++ venc n

def decode : List UInt8 → Option (Frame × List UInt8)
  | [] => none
  | t :: r =>
    if t = 0 then do
      let (s, r) ← vdec r; let (st, r) ← vdec r; let (lo, r) ← vdec r; let (off, r) ← vdec r
      let (b, r) ← bdec r; some (.data s st lo off b, r)
    else if t = 1 then do
      let (s, r) ← vdec r; let (st, r) ← vdec r; let (i, r) ← vdec r; let (n, r) ← vdec r
      some (.ack s st i n, r)
    else if t = 2 then do let (s, r) ← vdec r; let (n, r) ← vdec r; some (.credit s n, r)
    else if t = 3 then do let (d, r) ← vdec r; let (c, r) ← vdec r; some (.hello d c, r)
    else if t = 4 then do let (x, r) ← vdec r; some (.ping x, r)
    else if t = 5 then do let (x, r) ← vdec r; some (.pong x, r)
    else if t = 6 then do let (o, r) ← vdec r; let (s, r) ← vdec r; some (.life o s, r)
    else if t = 7 then do let (s, r) ← vdec r; let (a, r) ← vdec r; let (b, r) ← vdec r; some (.resize s a b, r)
    else if t = 8 then do let (s, r) ← vdec r; let (c, r) ← vdec r; some (.exit s c, r)
    else if t = 9 then do let (s, r) ← vdec r; let (b, r) ← bdec r; some (.opn s b, r)
    else if t = 10 then do let (s, r) ← vdec r; let (b, r) ← bdec r; some (.cls s b, r)
    else if t = 11 then do let (h, r) ← vdec r; let (c, r) ← vdec r; some (.rpt h c, r)
    else if t = 12 then do let (s, r) ← vdec r; let (n, r) ← vdec r; some (.mark s n, r)
    else if t = 13 then do let (s, r) ← vdec r; let (n, r) ← vdec r; some (.eof s n, r)
    else none

theorem decode_encode (f : Frame) (r : List UInt8) : decode (encode f ++ r) = some (f, r) := by
  cases f <;> simp [encode, decode, List.append_assoc, vdec_venc, bdec_benc]

/-! ## Over a byte stream (Unix sockets, the ssh fallback)

A message is a 4-byte little-endian length and a packed datagram. -/

def frameMsg (d : List UInt8) : List UInt8 := le 4 d.length ++ d

/-- The next whole message and the rest, or `none` if more bytes are needed. -/
def takeMsg (l : List UInt8) : Option (List UInt8 × List UInt8) :=
  if l.length < 4 then none
  else
    let n := unle (l.take 4)
    if l.length < 4 + n then none else some ((l.drop 4).take n, (l.drop 4).drop n)

theorem takeMsg_frameMsg (d r : List UInt8) (h : d.length < 2 ^ 32) :
    takeMsg (frameMsg d ++ r) = some (d, r) := by
  have l4 := le_length 4 d.length
  unfold takeMsg frameMsg
  rw [if_neg (by simp [l4])]
  rw [List.append_assoc, List.take_left' l4, unle_le, Nat.mod_eq_of_lt h, if_neg (by simp [l4])]
  rw [List.drop_left' l4]
  simp

/-! ## Datagrams -/

def encodeAll : List Frame → List UInt8
  | [] => []
  | f :: fs => encode f ++ encodeAll fs

/-- Decode frames to the end; `none` if anything is left that isn't a frame.
Fuel is the input length: each frame takes at least one byte. -/
def decodeAllF : Nat → List UInt8 → Option (List Frame)
  | _, [] => some []
  | 0, _ :: _ => none
  | k + 1, l => do
    let (f, r) ← decode l
    let fs ← decodeAllF k r
    some (f :: fs)

def decodeAll (l : List UInt8) : Option (List Frame) := decodeAllF l.length l

theorem encode_ne_nil (f : Frame) : encode f ≠ [] := by cases f <;> simp [encode]

theorem encodeAll_length (fs : List Frame) : fs.length ≤ (encodeAll fs).length := by
  induction fs with
  | nil => simp [encodeAll]
  | cons f fs ih =>
    simp only [encodeAll, List.length_append, List.length_cons]
    have := encode_ne_nil f
    have : 0 < (encode f).length := List.length_pos_iff.2 this
    omega

theorem decodeAllF_encodeAll (fs : List Frame) (k : Nat) (hk : fs.length ≤ k) :
    decodeAllF k (encodeAll fs) = some fs := by
  induction fs generalizing k with
  | nil => cases k <;> simp [encodeAll, decodeAllF]
  | cons f fs ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      simp only [List.length_cons] at hk
      obtain ⟨c, cs, hc⟩ : ∃ c cs, encode f = c :: cs := by
        cases h : encode f with
        | nil => exact absurd h (encode_ne_nil f)
        | cons c cs => exact ⟨c, cs, rfl⟩
      show decodeAllF (k + 1) (encode f ++ encodeAll fs) = _
      rw [hc, List.cons_append]
      simp only [decodeAllF]
      rw [← List.cons_append, ← hc, decode_encode]
      simp [ih k (by omega)]

theorem decodeAll_encodeAll (fs : List Frame) : decodeAll (encodeAll fs) = some fs :=
  decodeAllF_encodeAll fs _ (encodeAll_length fs)

structure Datagram where
  link : Nat
  seq : Nat
  frames : List Frame
  deriving Repr, DecidableEq

def pack (d : Datagram) : List UInt8 := le 8 d.link ++ le 4 d.seq ++ encodeAll d.frames

def unpack (l : List UInt8) : Option Datagram :=
  if l.length < 12 then none
  else (decodeAll (l.drop 12)).map fun fs => { link := unle (l.take 8), seq := unle ((l.drop 8).take 4), frames := fs }

theorem unpack_pack (d : Datagram) (h1 : d.link < 2 ^ 64) (h2 : d.seq < 2 ^ 32) :
    unpack (pack d) = some d := by
  have l8 := le_length 8 d.link
  have l4 := le_length 4 d.seq
  have l12 : (le 8 d.link ++ le 4 d.seq).length = 12 := by simp [l8, l4]
  unfold unpack pack
  rw [if_neg (by simp only [List.length_append, l8, l4]; omega)]
  have e1 : (le 8 d.link ++ le 4 d.seq ++ encodeAll d.frames).drop 12 = encodeAll d.frames :=
    List.drop_left' l12
  have e2 : (le 8 d.link ++ le 4 d.seq ++ encodeAll d.frames).take 8 = le 8 d.link := by
    rw [List.append_assoc]; exact List.take_left' l8
  have e3 : ((le 8 d.link ++ le 4 d.seq ++ encodeAll d.frames).drop 8).take 4 = le 4 d.seq := by
    rw [List.append_assoc, List.drop_left' l8]; exact List.take_left' l4
  rw [e1, e2, e3, decodeAll_encodeAll, unle_le, unle_le, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  rfl

/-! ## Packing frames into datagrams of at most `mtu` bytes -/

/-- Greedy: frames in order, a new datagram when the next frame would not fit.
(A frame larger than `mtu - 12` gets a datagram to itself; the sender never
makes one, `chunk` below.) -/
def group (room : Nat) : List Frame → List (List Frame)
  | [] => []
  | f :: fs =>
    match group room fs with
    | [] => [[f]]
    | g :: gs => if (encode f).length + (encodeAll g).length ≤ room then (f :: g) :: gs else [f] :: g :: gs

theorem group_flatten (room : Nat) (fs : List Frame) : (group room fs).flatten = fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [group]
    split
    · rename_i h; rw [h] at ih; simp at ih; simp [ih]
    · rename_i g gs h; rw [h] at ih; split <;> simp [← ih]

theorem group_fits (room : Nat) (fs : List Frame) (hf : ∀ f ∈ fs, (encode f).length ≤ room) :
    ∀ g ∈ group room fs, (encodeAll g).length ≤ room := by
  induction fs with
  | nil => simp [group]
  | cons f fs ih =>
    have ih := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    have hf0 := hf f (List.mem_cons_self ..)
    simp only [group]
    split
    · intro g hg; simp at hg; subst hg; simpa [encodeAll] using hf0
    · rename_i g gs h
      rw [h] at ih
      split
      · rename_i hle
        intro x hx; simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · simpa [encodeAll] using hle
        · exact ih x (List.mem_cons_of_mem _ hx)
      · intro x hx; simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · simpa [encodeAll] using hf0
        · exact ih x (List.mem_cons.2 hx)

end Mochi.Link.Wire
