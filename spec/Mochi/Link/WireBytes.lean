import Mochi.Link.Wire

/-!
# The wire codec on byte arrays (L3)

`Wire.lean`'s codec is on lists of bytes, which keeps its proofs simple; the
program sent `⟨(pack d).toArray⟩`, building every datagram as list appends
and copying it into an array (about 540 ns for a keystroke's datagram). Here
the same encoding is written straight into one `ByteArray`, and proved equal:

* `packB_eq`: `packB d = ⟨(pack d).toArray⟩`, so every theorem about `pack`
  (`unpack_pack`, the framing) holds of what is sent, unchanged;
* `frameMsgB_eq`: the same for a message to a local end.

Each encoder appends to the buffer it is given (`acc`), and its lemma says the
buffer's bytes become `acc`'s followed by the list encoder's.
-/

namespace Mochi.Link.Wire

/-- `ByteArray.push` as list append (stated on `data`, the array). -/
theorem push_data (acc : ByteArray) (b : UInt8) : (acc.push b).data.toList = acc.data.toList ++ [b] := by
  simp [ByteArray.push]

def vencB (n : Nat) (acc : ByteArray) : ByteArray :=
  if n < 128 then acc.push n.toUInt8 else vencB (n / 128) (acc.push (n % 128 + 128).toUInt8)
termination_by n
decreasing_by omega

theorem vencB_data (n : Nat) (acc : ByteArray) : (vencB n acc).data.toList = acc.data.toList ++ venc n := by
  induction n using Nat.strongRecOn generalizing acc with
  | ind n ih =>
    rw [vencB, venc]
    split
    · simp
    · rename_i h
      rw [ih (n / 128) (by omega), push_data]
      simp

def leB : Nat → Nat → ByteArray → ByteArray
  | 0, _, acc => acc
  | k + 1, n, acc => leB k (n / 256) (acc.push (n % 256).toUInt8)

theorem leB_data (k n : Nat) (acc : ByteArray) : (leB k n acc).data.toList = acc.data.toList ++ le k n := by
  induction k generalizing n acc with
  | zero => simp [leB, le]
  | succ k ih => simp [leB, le, ih]

/-- The bytes, pushed one by one. -/
def bytesB (bs : List UInt8) (acc : ByteArray) : ByteArray := bs.foldl ByteArray.push acc

theorem bytesB_data (bs : List UInt8) (acc : ByteArray) : (bytesB bs acc).data.toList = acc.data.toList ++ bs := by
  induction bs generalizing acc with
  | nil => simp [bytesB]
  | cons b bs ih =>
    simp only [bytesB, List.foldl_cons] at ih ⊢
    rw [ih, push_data]
    simp

def bencB (bs : List UInt8) (acc : ByteArray) : ByteArray := bytesB bs (vencB bs.length acc)

theorem bencB_data (bs : List UInt8) (acc : ByteArray) : (bencB bs acc).data.toList = acc.data.toList ++ benc bs := by
  simp [bencB, benc, bytesB_data, vencB_data]

def encodeB (f : Frame) (acc : ByteArray) : ByteArray :=
  match f with
  | .data s st lo off b => bencB b (vencB off (vencB lo (vencB st (vencB s (acc.push 0)))))
  | .ack s st i n => vencB n (vencB i (vencB st (vencB s (acc.push 1))))
  | .credit s n => vencB n (vencB s (acc.push 2))
  | .hello d c => vencB c (vencB d (acc.push 3))
  | .ping t => vencB t (acc.push 4)
  | .pong t => vencB t (acc.push 5)
  | .life o s => vencB s (vencB o (acc.push 6))
  | .resize s r c => vencB c (vencB r (vencB s (acc.push 7)))
  | .exit s c => vencB c (vencB s (acc.push 8))
  | .opn s b => bencB b (vencB s (acc.push 9))
  | .cls s b => bencB b (vencB s (acc.push 10))
  | .rpt h c => vencB c (vencB h (acc.push 11))
  | .mark s n => vencB n (vencB s (acc.push 12))
  | .eof s n => vencB n (vencB s (acc.push 13))

theorem encodeB_data (f : Frame) (acc : ByteArray) : (encodeB f acc).data.toList = acc.data.toList ++ encode f := by
  cases f <;> simp [encodeB, encode, vencB_data, bencB_data]

def encodeAllB : List Frame → ByteArray → ByteArray
  | [], acc => acc
  | f :: fs, acc => encodeAllB fs (encodeB f acc)

theorem encodeAllB_data (fs : List Frame) (acc : ByteArray) :
    (encodeAllB fs acc).data.toList = acc.data.toList ++ encodeAll fs := by
  induction fs generalizing acc with
  | nil => simp [encodeAllB, encodeAll]
  | cons f fs ih => simp [encodeAllB, encodeAll, ih, encodeB_data]

/-- A datagram's bytes, written into one array. -/
def packB (d : Datagram) : ByteArray :=
  encodeAllB d.frames (leB 4 d.seq (leB 8 d.link (ByteArray.emptyWithCapacity 64)))

theorem eq_of_data (a : ByteArray) (l : List UInt8) (h : a.data.toList = l) : a = ⟨l.toArray⟩ := by
  cases a with
  | mk d => cases d with
    | mk xs => simp at h; simp [h]

theorem empty_data (n : Nat) : (ByteArray.emptyWithCapacity n).data.toList = [] := rfl

theorem packB_eq (d : Datagram) : packB d = ⟨(pack d).toArray⟩ := by
  apply eq_of_data
  unfold packB pack
  rw [encodeAllB_data, leB_data, leB_data, empty_data, List.nil_append, List.append_assoc]

/-- A message to a local end (`frameMsg`), written into one array. -/
def frameMsgB (d : ByteArray) : ByteArray :=
  bytesB d.data.toList (leB 4 d.size (ByteArray.emptyWithCapacity (d.size + 4)))

theorem frameMsgB_eq (d : ByteArray) : frameMsgB d = ⟨(frameMsg d.data.toList).toArray⟩ := by
  apply eq_of_data
  unfold frameMsgB frameMsg
  rw [bytesB_data, leB_data, empty_data, List.nil_append]
  rfl

/-! ## Sizes without encoding -/

def vlen (n : Nat) : Nat := if n < 128 then 1 else vlen (n / 128) + 1
termination_by n
decreasing_by omega

theorem vlen_eq (n : Nat) : vlen n = (venc n).length := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [vlen, venc]
    split
    · rfl
    · rw [ih (n / 128) (by omega)]; rfl

/-- `(encode f).length`, counted. -/
def frameSize : Frame → Nat
  | .data s st lo off b => 1 + vlen s + vlen st + vlen lo + vlen off + vlen b.length + b.length
  | .ack s st i n => 1 + vlen s + vlen st + vlen i + vlen n
  | .credit s n | .hello s n | .life s n | .exit s n | .rpt s n | .mark s n | .eof s n => 1 + vlen s + vlen n
  | .ping t | .pong t => 1 + vlen t
  | .resize s r c => 1 + vlen s + vlen r + vlen c
  | .opn s b | .cls s b => 1 + vlen s + vlen b.length + b.length

theorem frameSize_eq (f : Frame) : frameSize f = (encode f).length := by
  cases f <;> simp [frameSize, encode, benc, vlen_eq] <;> omega

/-! ## Decoding by position

Each decoder reads `b` from position `i` and returns the position it stopped
at; its lemma says the list decoder, on `b`'s bytes from `i` (`rest b i`),
gives the same value and leaves exactly `rest b j`. -/

/-- `b`'s bytes from position `i` (for the proofs only). -/
def rest (b : ByteArray) (i : Nat) : List UInt8 := b.data.toList.drop i

theorem len_toList (b : ByteArray) : b.data.toList.length = b.size := Array.length_toList

theorem rest_cons (b : ByteArray) (i : Nat) (h : i < b.size) : rest b i = b[i] :: rest b (i + 1) := by
  unfold rest
  rw [List.drop_eq_getElem_cons (by rw [len_toList]; exact h)]
  rfl

theorem rest_nil (b : ByteArray) (i : Nat) (h : ¬ i < b.size) : rest b i = [] := by
  apply List.drop_eq_nil_of_le
  rw [len_toList]
  omega

theorem rest_length (b : ByteArray) (i : Nat) : (rest b i).length = b.size - i := by
  rw [rest, List.length_drop, len_toList]

def vdecAt (b : ByteArray) (i : Nat) : Option (Nat × Nat) :=
  if h : i < b.size then
    if b[i].toNat < 128 then some (b[i].toNat, i + 1)
    else (vdecAt b (i + 1)).map fun (m, j) => (b[i].toNat - 128 + 128 * m, j)
  else none
termination_by b.size - i

theorem vdec_at (b : ByteArray) (i : Nat) :
    vdec (rest b i) = (vdecAt b i).map fun (n, j) => (n, rest b j) := by
  rw [vdecAt]
  split
  · rename_i h
    rw [rest_cons b i h, vdec]
    split
    · simp
    · rw [vdec_at b (i + 1), Option.map_map, Option.map_map]
      rfl
  · rename_i h
    rw [rest_nil b i h]
    rfl
termination_by b.size - i

def bdecAt (b : ByteArray) (i : Nat) : Option (List UInt8 × Nat) := do
  let (n, j) ← vdecAt b i
  if n ≤ b.size - j then some ((b.data.extract j (j + n)).toList, j + n) else none

theorem bdec_at (b : ByteArray) (i : Nat) :
    bdec (rest b i) = (bdecAt b i).map fun (x, j) => (x, rest b j) := by
  unfold bdec bdecAt
  rw [vdec_at]
  cases vdecAt b i with
  | none => rfl
  | some p =>
    obtain ⟨n, j⟩ := p
    show (if n ≤ (rest b j).length then _ else _) = Option.map _ (if n ≤ b.size - j then _ else _)
    rw [rest_length]
    split
    · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · rw [Array.toList_extract, rest]; simp
      · rw [rest, rest, List.drop_drop]
    · rfl

/-- `decode`, reading `b` from `i`. -/
def decodeAt (b : ByteArray) (i : Nat) : Option (Frame × Nat) :=
  if h : i < b.size then
    let t := b[i]
    let r := i + 1
    if t = 0 then do
      let (s, r) ← vdecAt b r; let (st, r) ← vdecAt b r; let (lo, r) ← vdecAt b r; let (off, r) ← vdecAt b r
      let (x, r) ← bdecAt b r; some (.data s st lo off x, r)
    else if t = 1 then do
      let (s, r) ← vdecAt b r; let (st, r) ← vdecAt b r; let (i, r) ← vdecAt b r; let (n, r) ← vdecAt b r
      some (.ack s st i n, r)
    else if t = 2 then do let (s, r) ← vdecAt b r; let (n, r) ← vdecAt b r; some (.credit s n, r)
    else if t = 3 then do let (d, r) ← vdecAt b r; let (c, r) ← vdecAt b r; some (.hello d c, r)
    else if t = 4 then do let (x, r) ← vdecAt b r; some (.ping x, r)
    else if t = 5 then do let (x, r) ← vdecAt b r; some (.pong x, r)
    else if t = 6 then do let (o, r) ← vdecAt b r; let (s, r) ← vdecAt b r; some (.life o s, r)
    else if t = 7 then do let (s, r) ← vdecAt b r; let (a, r) ← vdecAt b r; let (c, r) ← vdecAt b r; some (.resize s a c, r)
    else if t = 8 then do let (s, r) ← vdecAt b r; let (c, r) ← vdecAt b r; some (.exit s c, r)
    else if t = 9 then do let (s, r) ← vdecAt b r; let (x, r) ← bdecAt b r; some (.opn s x, r)
    else if t = 10 then do let (s, r) ← vdecAt b r; let (x, r) ← bdecAt b r; some (.cls s x, r)
    else if t = 11 then do let (h, r) ← vdecAt b r; let (c, r) ← vdecAt b r; some (.rpt h c, r)
    else if t = 12 then do let (s, r) ← vdecAt b r; let (n, r) ← vdecAt b r; some (.mark s n, r)
    else if t = 13 then do let (s, r) ← vdecAt b r; let (n, r) ← vdecAt b r; some (.eof s n, r)
    else none
  else none

theorem decode_at (b : ByteArray) (i : Nat) :
    decode (rest b i) = (decodeAt b i).map fun (f, j) => (f, rest b j) := by
  by_cases h : i < b.size
  · rw [decodeAt]; simp only [h, ↓reduceDIte]
    rw [rest_cons b i h]
    rw [decode.eq_2]
    simp only [apply_ite (Option.map _), vdec_at, bdec_at, Option.bind_map, Option.map_bind, bind,
      Function.comp_def, Option.map_some, Option.map_none]
  · rw [decodeAt]; simp only [h, ↓reduceDIte]; rw [rest_nil b i h]
    rfl

/-- `decodeAllF`, reading `b` from `i` to its end. -/
def decodeAllFAt : Nat → ByteArray → Nat → Option (List Frame)
  | k, b, i =>
    if i < b.size then
      match k with
      | 0 => none
      | k + 1 => do
        let (f, j) ← decodeAt b i
        let fs ← decodeAllFAt k b j
        some (f :: fs)
    else some []

theorem decodeAllF_at (k : Nat) (b : ByteArray) (i : Nat) :
    decodeAllF k (rest b i) = decodeAllFAt k b i := by
  induction k generalizing i with
  | zero =>
    by_cases h : i < b.size
    · rw [rest_cons b i h, decodeAllFAt]; simp only [h, ↓reduceIte]; rfl
    · rw [rest_nil b i h, decodeAllFAt]; simp only [h, ↓reduceIte]; rfl
  | succ k ih =>
    by_cases h : i < b.size
    · rw [decodeAllFAt]; simp only [h, ↓reduceIte]
      rw [rest_cons b i h, decodeAllF.eq_3 _ _ (by simp), ← rest_cons b i h, decode_at]
      cases decodeAt b i with
      | none => rfl
      | some p => obtain ⟨f, j⟩ := p; show (decodeAllF k (rest b j)).bind _ = (decodeAllFAt k b j).bind _; rw [ih]
    · rw [rest_nil b i h, decodeAllFAt]; simp only [h, ↓reduceIte]; rfl

/-- `unle` of `k` bytes of `b` from `i` (bytes past the end count as none). -/
def unleAt (b : ByteArray) (i : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (if h : i < b.size then b[i].toNat else 0) + 256 * unleAt b (i + 1) k

theorem unleAt_eq (b : ByteArray) (i k : Nat) : unleAt b i k = unle ((rest b i).take k) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [unleAt, ih]
    by_cases h : i < b.size
    · rw [rest_cons b i h]; simp only [h, ↓reduceDIte, List.take_succ_cons, unle]
    · rw [rest_nil b i h, rest_nil b (i + 1) (by omega)]; simp only [h, ↓reduceDIte, List.take_nil, unle]

/-- A datagram, read from a byte array. -/
def unpackB (b : ByteArray) : Option Datagram :=
  if b.size < 12 then none
  else (decodeAllFAt (b.size - 12) b 12).map fun fs =>
    { link := unleAt b 0 8, seq := unleAt b 8 4, frames := fs }

theorem unpackB_eq (b : ByteArray) : unpackB b = unpack b.data.toList := by
  unfold unpackB unpack
  rw [len_toList]
  by_cases h : b.size < 12
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    have e : b.data.toList.drop 12 = rest b 12 := rfl
    rw [decodeAll, e, rest_length, decodeAllF_at, unleAt_eq, unleAt_eq]
    rfl

/-- `unpackB` on what `packB` writes: the datagram back. -/
theorem unpackB_packB (d : Datagram) (h1 : d.link < 2 ^ 64) (h2 : d.seq < 2 ^ 32) :
    unpackB (packB d) = some d := by
  rw [unpackB_eq, packB_eq]
  exact unpack_pack d h1 h2


/-- Write a local socket envelope without materialising a list. -/
def frameMsgFast (d : ByteArray) : ByteArray :=
  leB 4 d.size (ByteArray.emptyWithCapacity (d.size + 4)) ++ d

theorem frameMsgFast_eq (d : ByteArray) : frameMsgFast d = frameMsgB d := by
  rw [frameMsgB_eq]
  apply eq_of_data
  simp [frameMsgFast, frameMsg, leB_data, empty_data]

/-- Preserve the original specification at every call, including control messages. -/
@[csimp] theorem useFrameMsgFast : @frameMsgB = @frameMsgFast :=
  funext fun d => (frameMsgFast_eq d).symm

/-- A single contiguous data frame for the holder's local socket. -/
def dataMsgFast (stream lo seq off : Nat) (p : ByteArray) : ByteArray :=
  let a := vencB lo (vencB stream (vencB 0 (ByteArray.empty.push 0)))
  let h := leB 4 seq (leB 8 0 (ByteArray.emptyWithCapacity 64))
  frameMsgFast (h ++ (vencB p.size (vencB off a) ++ p))

theorem dataMsgFast_eq (stream lo seq off : Nat) (p : ByteArray) :
    dataMsgFast stream lo seq off p =
    frameMsgB (packB ⟨0, seq, [.data 0 stream lo off p.data.toList]⟩) := by
  dsimp only [dataMsgFast]
  rw [frameMsgFast_eq]
  apply congrArg frameMsgB
  rw [packB_eq]
  apply eq_of_data
  simp [vencB_data, leB_data, empty_data, pack, encodeAll, encode, benc]

end Mochi.Link.Wire
