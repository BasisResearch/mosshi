import Mochi.Link.WireBytes
import Mochi.Link.Ring
import Mochi.Link.Reasm
import CoveLink.Sys
import CoveLink.Predict
import Lean.Data.Json
import Std.Sync.Mutex
import Std.Data.HashMap
import Std.Async.TCP

/-!
# `mosshi hold` and `attach` (L3): a session's pty, held on its host

`hold` runs the session's program on a pty (the C shim, D6), keeps its output
in the ring (`Mochi.Link.Ring.BTx`, proved the same as the engine `Impl.ITx`
and so as the model's sender; `graced`, 8 MiB), and serves clients on a Unix
socket (mode 0600, same uid only) in the session's directory. `attach` is the
local client: raw mode, the ring's replay, then live output, keystrokes and
resizes.

Both sides speak the link's frames (`Mochi.Link.Wire`), length-prefixed over
the socket (`frameMsg`/`takeMsg`). Nothing here assumes the socket is
reliable: the daemons that carry these messages over UDP may drop, duplicate,
reorder or delay them, which is exactly the network of the model.

* **Out** (host to client). The holder sends each client the ring's slices
  (`BTx.slice`, each one a model `send` frame: `Ring.slice_sendable`) with
  go-back-N: up to `window` bytes past the client's ack, and back to the ack
  when no ack has moved for `rto`. That is both the retransmit timer and the
  flow control: a client that stops reading holds up only itself. The
  newest incarnation's acks are the model's acks (`BTx.recvAck`) and decide
  what the ring may drop.
* **In** (client to host). `attach` keeps its keystrokes in a reliable ring
  (`BTx`) and resends from the holder's ack every `rto`; the holder receives
  them with the proved reassembler (`Reasm.RS`: the receiver `IRx` with
  frames ahead of it kept, as `attach` does for the out stream; the daemons
  may reorder) and acks them. Each byte reaches the program once, in order.

**The ring is files** (`$dir/ring/<k>`, segment `k` holds offsets
`[k S, (k + 1) S)`, `S` = 1 MiB). The holder appends what the program writes
and deletes a segment once it is wholly below `lo`. A new holder for the same
session (after a crash, a reboot, a restart) reads them back (`Ring.join`,
proved: `recover_held`) and continues the stream at the same offsets, after a
"restarted" line: the scrollback stays in one piece. Before any byte at or past
offset `R` reaches a client, `R` (`ring/reserved`) is moved 1 MiB further
and fsynced; after a host crash the bytes between what reached the disk and
`R` are written as NULs (which terminals ignore), so no offset is ever reused
with different bytes.

`Ctrl-]` then `d` detaches `attach`; `Ctrl-]` twice sends one `Ctrl-]`.

The session directory is `$COVE_LINK_DIR/<session>` (default
`~/.cache/cove-link/s`): `sock`, `info.json` (`{pid, cmd, cwd, status:
running | exited, code}`), `ring/`.
-/

namespace CoveLink

/-- A wake-up for one waiting thread: `notify` is remembered until the next
`wait` returns, so a notify between a waiter's look for work and its wait is
not lost. (On its own condition variable: waiting on a promise (`IO.wait`)
waits on the runtime's one condition variable for every task, which any
promise resolved anywhere wakes: with a writer per channel, each 2 ms tick and
keystroke woke every waiting thread in the process (40 sessions: ~3.5 cores,
traced on Linux; the keystroke echo ~0.8 ms behind ssh there).) -/
structure Signal where
  m : Std.BaseMutex
  cv : Std.Condvar
  set : IO.Ref Bool

def Signal.new : BaseIO Signal := do
  return { m := ← Std.BaseMutex.new, cv := ← Std.Condvar.new, set := ← IO.mkRef false }

def Signal.notify (s : Signal) : BaseIO Unit := do
  s.m.lock
  s.set.set true
  s.cv.notifyOne
  s.m.unlock

def Signal.wait (s : Signal) : BaseIO Unit := do
  s.m.lock
  while !(← s.set.get) do s.cv.wait s.m
  s.set.set false
  s.m.unlock

end CoveLink

namespace CoveLink.Hold

open Lean Mochi.Link Mochi.Link.Impl Mochi.Link.Ring CoveLink.Sys

@[extern "mochi_fsync_path"] opaque fsyncPath (p : @& String) : IO Bool

def streamIn : Nat := 0
def streamOut : Nat := 2
def chunk : Nat := 1100

def baseDir : IO System.FilePath := do
  if let some d := (← IO.getEnv "COVE_LINK_DIR").filter (· ≠ "") then return d
  return (((← IO.getEnv "HOME").getD "/tmp") : System.FilePath) / ".cache" / "cove-link" / "s"

def sessDir (sess : String) : IO System.FilePath := return (← baseDir) / sess

def msgBytes (seq : Nat) (fs : List Wire.Frame) : ByteArray :=
  Wire.frameMsgB (Wire.packB { link := 0, seq, frames := fs })

/-- Bytes `[o, o + n)` of the ring as data frames of at most `chunk` bytes,
consecutive (a burst: `Ring.burst_recv`); `n = 0` is one empty frame, which
still tells a client behind `lo` about its gap. -/
def sliceFrames (stream : Nat) (t : BTx) (o n : Nat) : List Wire.Frame := Id.run do
  if n == 0 then return [.data 0 stream t.lo o []]
  let mut fs : Array Wire.Frame := #[]
  let mut p := o
  for _ in [0:(n + chunk - 1) / chunk] do
    let k := min chunk (o + n - p)
    fs := fs.push (.data 0 stream t.lo p (t.slice p k).data.toList)
    p := p + k
  return fs.toList


/-- Existing semantics for a data burst, possibly with a trailing acknowledgement. -/
def burstMsg (seq stream : Nat) (t : BTx) (o n : Nat) (extra : List Wire.Frame) :=
  msgBytes seq (sliceFrames stream t o n ++ extra)

def burstFast (seq stream : Nat) (t : BTx) (o n : Nat) (extra : List Wire.Frame) :=
  if 0 < n ∧ n ≤ chunk ∧ extra = [] then
    Wire.dataMsgFast stream t.lo seq o (t.slice o n)
  else msgBytes seq (sliceFrames stream t o n ++ extra)

@[csimp] theorem useBurstFast : @burstMsg = @burstFast := by
  funext seq stream t o n extra
  unfold burstMsg burstFast
  split
  · rename_i h
    obtain ⟨hn, hk, rfl⟩ := h
    have one : (n + chunk - 1) / chunk = 1 := by unfold chunk at *; omega
    rw [Wire.dataMsgFast_eq, List.append_nil]
    have eq : sliceFrames stream t o n = [.data 0 stream t.lo o (t.slice o n).data.toList] := by
      simp [sliceFrames, Nat.ne_of_gt hn, one, Nat.min_eq_right hk]
    rw [eq]
    rfl
  · rfl

/-- Split a byte buffer into whole messages (decoded) and the rest. -/
partial def drain (buf : ByteArray) (acc : Array Wire.Datagram := #[]) : Array Wire.Datagram × ByteArray :=
  if buf.size < 4 then (acc, buf) else
  let n := Wire.unleAt buf 0 4   -- the length `Wire.frameMsg` wrote
  if buf.size < 4 + n then (acc, buf) else
  let rest := buf.extract (4 + n) buf.size
  match Wire.unpackB (buf.extract 4 (4 + n)) with
  | some d => drain rest (acc.push d)
  | none => drain rest acc   -- tolerated: a garbled message is skipped

/-! ## The ring on disk -/

def segBytes : Nat := 1024 * 1024
def reserveStep : Nat := 1024 * 1024

/-- This boot of the host: the page cache survives a holder crash, not a reboot. -/
def bootId : IO String := do
  if let .ok b ← (IO.FS.readFile "/proc/sys/kernel/random/boot_id").toBaseIO then return b.trimAscii.toString
  let o ← IO.Process.output { cmd := "sysctl", args := #["-n", "kern.bootsessionuuid"] }
  return o.stdout.trimAscii.toString

structure Disk where
  dir : System.FilePath
  boot : String
  /-- The open segment: its index and handle. -/
  cur : IO.Ref (Option (Nat × IO.FS.Handle))
  /-- Segments below this index are deleted. -/
  first : IO.Ref Nat
  reserved : IO.Ref Nat
  /-- Reservations one at a time (so the durable value only grows). -/
  rlock : Std.Mutex Unit
  /-- A reservation ahead of need is being taken. -/
  ahead : IO.Ref Bool

def segPath (dir : System.FilePath) (k : Nat) : System.FilePath := dir / toString k

/-- Open segment `k` for appending at offset `o`: byte `o` must land at
position `o % S`, so a short (or missing) file is padded first. -/
def Disk.openSeg (d : Disk) (k o : Nat) : IO IO.FS.Handle := do
  let p := segPath d.dir k
  let have_ ← if ← p.pathExists then pure (← p.metadata).byteSize.toNat else pure 0
  let h ← IO.FS.Handle.mk p .append
  if have_ < o - k * segBytes then h.write (ByteArray.mk (Array.replicate (o - k * segBytes - have_) 0))
  d.cur.set (some (k, h))
  return h

/-- Append `b`, the bytes from offset `off`, to the segments. -/
def Disk.append (d : Disk) (off : Nat) (b : ByteArray) : IO Unit := do
  let mut o := off
  let mut i := 0
  while i < b.size do
    let k := o / segBytes
    let n := min (segBytes - o % segBytes) (b.size - i)
    let h ← match ← d.cur.get with
      | some (k', h) => if k' == k then pure h else do h.flush; d.openSeg k o
      | none => d.openSeg k o
    h.write (b.extract i (i + n))
    o := o + n
    i := i + n
  if let some (_, h) ← d.cur.get then h.flush

/-- Delete the segments wholly below `lo`. -/
def Disk.trim (d : Disk) (lo : Nat) : IO Unit := do
  let mut k ← d.first.get
  while (k + 1) * segBytes ≤ lo do
    try IO.FS.removeFile (segPath d.dir k) catch _ => pure ()
    k := k + 1
  d.first.set k

/-- Make sure offsets below `upto` are reserved (durably) before they are sent. -/
def Disk.reserve (d : Disk) (upto : Nat) : IO Unit := do
  if upto ≤ (← d.reserved.get) then return
  d.rlock.atomically do
    if upto ≤ (← d.reserved.get) then return
    let r := upto + reserveStep
    let p := d.dir / "reserved"
    IO.FS.writeFile (d.dir / "reserved.tmp") s!"{r} {d.boot}\n"
    IO.FS.rename (d.dir / "reserved.tmp") p
    let _ ← fsyncPath p.toString
    let _ ← fsyncPath d.dir.toString
    d.reserved.set r

/-- Past the middle of the reservation (output now at `hi`): take the next in
the background, so output reaching the end seldom waits for a sync. Sending
still checks with `reserve` (which waits for this one if it is not done). -/
def Disk.reserveAhead (d : Disk) (hi : Nat) : IO Unit := do
  if hi + reserveStep / 2 ≤ (← d.reserved.get) then return
  if ← d.ahead.modifyGet (fun a => (a, true)) then return
  let _ ← IO.asTask (prio := .dedicated) do
    try d.reserve (hi + reserveStep / 2) finally d.ahead.set false

/-- Open the ring's files, reading back what an earlier holder left: the bytes
`[lo, hi)` (`lo = hi - cap`, as `Ring.lo_eq`), after padding with NULs to the
reservation if the disk lost a tail. -/
def Disk.load (dir : System.FilePath) (cap : Nat) : IO (Disk × ByteArray × Nat) := do
  IO.FS.createDirAll dir
  let mut ks : Array Nat := #[]
  for e in ← dir.readDir do
    if let some k := e.fileName.toNat? then ks := ks.push k
  ks := ks.qsort (· < ·)
  let boot ← bootId
  let rf := ((← (IO.FS.readFile (dir / "reserved")).toBaseIO).toOption.getD "").trimAscii.toString.splitOn " "
  let reserved := (rf[0]?.bind String.toNat?).getD 0
  -- Same boot: the files hold every byte written (the page cache), so nothing is padded.
  let sameBoot := rf[1]? == some boot
  let rlock ← Std.Mutex.new ()
  let ahead ← IO.mkRef false
  let d : Disk := { dir, boot, cur := ← IO.mkRef none, first := ← IO.mkRef 0, reserved := ← IO.mkRef reserved, rlock, ahead }
  if ks.isEmpty then
    d.first.set (reserved / segBytes)
    -- Every segment is gone but offsets were reserved: start past them.
    return (d, .empty, reserved)
  -- The contiguous run of segments ending at the last one.
  let last := ks[ks.size - 1]!
  let mut lowK := last
  while lowK > 0 && ks.contains (lowK - 1) do lowK := lowK - 1
  let lastSize := (← (segPath dir last).metadata).byteSize.toNat
  let mut hi := last * segBytes + lastSize
  d.first.set lowK
  if hi < reserved && !sameBoot then
    -- A host crash lost the tail: NULs to the reservation, so offsets are never reused.
    d.append hi (ByteArray.mk (Array.replicate (reserved - hi) 0))
    hi := reserved
  let lo := max (hi - cap) (lowK * segBytes)
  let mut held := ByteArray.empty
  for k in [lo / segBytes : hi / segBytes + 1] do
    let p := segPath dir k
    if ← p.pathExists then
      let b ← IO.FS.readBinFile p
      let a := if k * segBytes < lo then lo - k * segBytes else 0
      held := held ++ b.extract a b.size
  -- Older segments are no longer needed.
  for k in ks do
    if (k + 1) * segBytes ≤ lo then try IO.FS.removeFile (segPath dir k) catch _ => pure ()
  d.first.set (lo / segBytes)
  return (d, held, hi)

/-! ## The holder -/

structure Client where
  id : Nat
  fd : UInt32
  /-- Outbound messages; a writer task drains it, so a slow client blocks nobody. -/
  queue : IO.Ref (Array ByteArray)
  queued : IO.Ref Nat
  alive : IO.Ref Bool
  /-- The writer task has stopped (it no longer touches `fd`). -/
  stopped : IO.Ref Bool
  /-- Wakes the writer (bytes queued, or stopping). -/
  wake : Signal
  /-- The writer owns the socket's output: set whenever anything is queued,
  cleared by the writer (under `wlock`) once the queue is empty. While it is
  clear, `enqueue` writes directly (no hand-off to the writer's thread);
  `wlock` orders those writes and the queue. -/
  writing : IO.Ref Bool
  wlock : Std.Mutex Unit
  /-- The retransmission timer is backed off: the next message from this
  client (its path is back) resets it and resends at once. -/
  backedOff : IO.Ref Bool
  /-- When this client was last heard from (ms). -/
  heardAt : IO.Ref Nat
  -- The out stream to this client (go-back-N).
  ready : Bool := false
  inc : Nat := 0
  acked : Nat := 0
  sent : Nat := 0
  rtxAt : Nat := 0
  exitAt : Nat := 0
  /-- Acks in a row that did not move (with bytes outstanding). -/
  dups : Nat := 0
  /-- Round-trip estimate to this client (ms), from one timed offset at a time. -/
  srtt : Nat := 100
  probe : Option (Nat × Nat) := none
  /-- Congestion window (bytes in flight), Reno-like: slow start to `ssthresh`,
  then one chunk per window; halved on a loss. It only delays sends. -/
  cwnd : Nat := 128 * 1024
  ssthresh : Nat := 1024 * 1024
  /-- In recovery until the ack passes this (what was sent when it began). -/
  recover : Nat := 0
  /-- A partial ack in recovery: resend the next hole at once. -/
  holeNow : Bool := false
  /-- What the last ack newly acked (bytes). -/
  adv : Nat := 0
  /-- Timeouts in a row, as a multiplier of the timer (reset by an ack): with
  a fixed 300 ms one, a slow link whose queue holds seconds got a window resent
  every 300 ms, and the copies crowded out what the client needed. -/
  backoff : Nat := 1
  /-- An input ack not yet sent (terminal sessions): it goes with the next
  output to this client, usually the keystroke's echo, so a keystroke costs one
  message back through the link's shared daemons instead of two; or alone from
  the timer if no output comes. (incarnation, next, since ms) -/
  owed : Option (Nat × Nat × Nat) := none

structure State where
  tx : BTx := {}
  clients : Array Client := #[]
  nextClient : Nat := 1
  seq : Nat := 0
  exitCode : Option Nat := none
  /-- The input streams, one per attach incarnation, received by the proved
  reassembler (`Reasm.RS`), whose `inc` is this holder's run: they outlive a
  connection, so a client that reconnects (a link daemon restarted) never
  delivers a keystroke twice. -/
  inRxs : Std.HashMap Nat Reasm.RS := {}
  /-- Pipe mode: where the input ends (an `eof` frame), and whether the
  program's stdin is closed. -/
  eofAt : Option Nat := none
  inClosed : Bool := false

def outCfg : Cfg := { policy := .graced, cap := 8 * 1024 * 1024, grace := 30000, rto := 1000 }

/-- Bytes in flight to one client. -/
def window : Nat := 1024 * 1024

/-- A client whose queue passes this is dropped (it can attach again and replay). -/
def maxQueued : Nat := 16 * 1024 * 1024

def enqueue (c : Client) (b : ByteArray) : IO Unit := do
  unless ← c.alive.get do return
  let q ← c.queued.modifyGet fun n => (n + b.size, n + b.size)
  if q > maxQueued then
    if (← IO.getEnv "COVE_LINK_DEBUG") == some "1" then IO.eprintln s!"holder: client {c.id} queue {q} past the limit: dropped"
    c.alive.set false
    c.wake.notify
  else
    -- Written here when the writer is idle; what the socket does not take at
    -- once is queued behind it, in order.
    let off ← c.wlock.atomically do
      let off ← if ← c.writing.get then pure 0 else
        (do return (← fdWriteSome c.fd b 0).toNat) <|> pure 0
      if off < b.size then
        c.writing.set true
        c.queue.modify (·.push (b.extract off b.size))
      return off
    -- What was written here is no longer queued (the writer counts the rest).
    let _ ← c.queued.modifyGet fun n => ((), n - off)
    if off == b.size then trace "H.tx" b.size
    else c.wake.notify

def writerLoop (c : Client) : IO Unit := do
  while ← c.alive.get do
    -- An enqueue or stop after this look is remembered by `wake` (the wait
    -- below returns at once).
    let batch ← c.queue.modifyGet fun q => (q, #[])
    if batch.isEmpty then
      -- Nothing left: hand the socket back to direct writes (under the lock, so
      -- nothing is queued between the look and the hand-back).
      let idle ← c.wlock.atomically do
        if (← c.queue.get).isEmpty then c.writing.set false; return true else return false
      if idle then c.wake.wait
      continue
    for b in batch do
      try fdWrite c.fd b catch e => do
        if (← IO.getEnv "COVE_LINK_DEBUG") == some "1" then IO.eprintln s!"holder: write to client {c.id}: {e}"
        c.alive.set false
      trace "H.tx" b.size
      let _ ← c.queued.modifyGet fun n => ((), n - b.size)
  -- Wake the reader (it closes the descriptor: the only closer, so the number
  -- is never reused under a task of this client).
  try fdShutdown c.fd catch _ => pure ()
  c.stopped.set true

/-- Retransmission: `resend` bytes from the client's ack, after `rtxMs`
without progress or two acks that did not move. The client keeps what
arrives ahead (`Reasm`), so one hole costs one resend, not the window. -/
def resend : Nat := 64 * 1024

/-- The retransmit timer: twice the round trip and a little, at least 100 ms
and at most the model's `rto` (1 s), the bound the statements assume. -/
def Client.rtx (c : Client) : Nat := min 3000 (max 100 (2 * c.srtt + 50) * c.backoff)

def retransmit (tx : BTx) (seq now : Nat) (c : Client) (timeout : Bool) : IO Client := do
  let from_ := max c.acked tx.lo
  -- Duplicate acks (a loss episode starts): 16 KB from the ack (a lossy path
  -- has many holes). A partial ack: as much as it acked, at least two frames
  -- (packet conservation: send as data leaves the network; 16 KB at each, on a
  -- slow link, filled it with copies). A timeout: more.
  -- (A short round trip: 16 KB at each partial ack too; at 10% random loss
  -- conservation alone made a 5 MB download five times slower.)
  let n0 := if timeout then resend else if c.holeNow && c.srtt ≥ 100 then min (16 * 1024) (max (2 * chunk) c.adv) else 16 * 1024
  let n := min n0 (tx.hi - from_)
  enqueue c (burstMsg seq streamOut tx from_ n [])
  let fresh := c.acked ≥ c.recover
  -- One window cut per loss episode (NewReno): not again while recovering.
  let ss := if fresh then max (64 * 1024) (c.cwnd / 2) else c.ssthresh
  let c := if timeout then { c with backoff := min 32 (c.backoff * 2) } else c
  if timeout then c.backedOff.set true
  -- Karn: a sample is ambiguous only if its timed bytes were resent (dropping
  -- it at every resend, a slow link's round trip was never measured).
  let probe := match c.probe with | some (o, t) => if o ≤ from_ + n then none else some (o, t) | none => none
  return { c with rtxAt := now + c.rtx, dups := 0, probe, holeNow := false, ssthresh := ss,
                  cwnd := if timeout then 64 * 1024 else if fresh then ss else c.cwnd,
                  recover := if fresh || timeout then c.sent else c.recover }

/-- Send a client what it may have next: the ring from `max sent lo` to
`acked + window`, and a retransmission when one is due; then the exit, once
it has everything, again every `rto` until it leaves. Every slice sent is a
model `send` (`Ring.slice_sendable`). -/
def pump (tx : BTx) (exitCode : Option Nat) (seq now : Nat) (c : Client) : IO Client := do
  if !c.ready then return c
  let mut c := c
  -- Fast retransmit on the second duplicate ack, outside recovery; a partial
  -- ack in recovery resends the next hole; the timer always may.
  -- No resend while this client's own queue is not empty: what has not left
  -- the holder yet cannot have been lost, and on a slow link resends queued
  -- behind resends (a megabyte of them) crowded out what the client needed.
  let idle := (← c.queued.get) == 0
  let due := c.rtxAt ≤ now && idle
  if c.rtxAt ≤ now && !due then c := { c with rtxAt := now + c.rtx }
  if c.acked < c.sent && (due || (idle && ((c.dups ≥ 2 && c.acked ≥ c.recover) || c.holeNow))) then
    c ← retransmit tx seq now c due
  let from_ := max c.sent tx.lo
  let upto := min tx.hi (max c.acked tx.lo + min window c.cwnd)
  if from_ < upto || c.sent < tx.lo then
    let n := if from_ < upto then upto - from_ else 0
    if c.acked ≥ c.sent then c := { c with rtxAt := now + c.rtx }
    let ackFs : List Wire.Frame := match c.owed with | some (i, k, _) => [.ack 0 streamIn i k] | none => []
    enqueue c (burstMsg seq streamOut tx from_ n ackFs)
    c := { c with owed := none }
    if c.probe.isNone && n > 0 then c := { c with probe := some (from_ + n, now) }
    c := { c with sent := from_ + n }
  if let some k := exitCode then
    if c.acked ≥ tx.hi && c.exitAt ≤ now then
      enqueue c (msgBytes seq [.exit 0 k])
      c := { c with exitAt := now + outCfg.rto }
  -- An owed input ack with no output to carry it: alone, after a moment.
  if let some (i, k, t) := c.owed then
    if t + 10 ≤ now then
      enqueue c (msgBytes seq [.ack 0 streamIn i k])
      c := { c with owed := none }
  return c

def pumpAll (now : Nat) : Std.AtomicT State IO Unit := do
  let s ← get
  let mut cs := #[]
  for c in s.clients do cs := cs.push (← pump s.tx s.exitCode s.seq now c)
  set { s with clients := cs, seq := s.seq + 1 }

def writeInfo (dir : System.FilePath) (fields : List (String × Json)) : IO Unit := do
  let tmp := dir / "info.json.tmp"
  IO.FS.writeFile tmp (Json.compress (Json.mkObj fields) ++ "\n")
  IO.FS.rename tmp (dir / "info.json")

/-- The session's program: on a pty (a terminal), or a TCP connection
(`tcp`: a byte stream, a forwarded connection). -/
structure Prog where
  pid : Nat
  read : IO ByteArray
  write : ByteArray → IO Unit
  closeIn : IO Unit
  resize : UInt16 → UInt16 → IO Unit
  wait : IO (Option Nat)

def ptyProg (p : Pty) : Prog :=
  { pid := p.pid.toNat, read := fdRead p.fd 8192, write := fun b => fdWrite p.fd b, closeIn := pure (),
    resize := fun r c => ptyResize p.fd r c, wait := ptyWait p (block := true) }

def parseHostPort (t : String) : Option (Std.Net.IPv4Addr × UInt16) :=
  match t.splitOn ":" with
  | [h, p] => match Std.Net.IPv4Addr.ofString h, p.toNat? with
    | some a, some n => if n < 65536 then some (a, n.toUInt16) else none
    | _, _ => none
  | _ => none

/-- A TCP connection as the program (`mosshi forward`): its output is what
the connection sends, its input goes to the connection, the end of the input
is a half-close, and it exits (0) when the connection ends. -/
def tcpProg (target : String) : IO Prog := do
  let some (a, p) := parseHostPort target | throw (IO.userError s!"bad address {target}")
  let c ← Std.Async.TCP.Socket.Client.mk
  (c.connect (.v4 ⟨a, p⟩)).block
  let ended ← IO.Promise.new
  let read : IO ByteArray := do
    let b ← try (c.recv? 65536).block catch _ => pure none
    match b with
    | some b =>
      if b.isEmpty then ended.resolve 0
      return b
    | none =>
      ended.resolve 0
      return .empty
  let wait : IO (Option Nat) := do return some ((← IO.wait ended.result?).getD 0)
  return { pid := 0, read, write := fun b => (c.send b).block, closeIn := try (c.shutdown).block catch _ => pure (),
           resize := fun _ _ => pure (), wait }

def hold (sess : String) (cwd : String) (rows cols : UInt16) (argv : Array String) (env : List (String × String) := [])
    (tcp : Option String := none) : IO UInt32 := do
  let pipe := tcp.isSome
  let dir ← sessDir sess
  IO.FS.createDirAll dir
  let sockPath := (dir / "sock").toString
  -- One holder per session: a socket that answers means it is taken.
  if (← (unixConnect sockPath).toBaseIO) matches .ok _ then
    IO.eprintln s!"mosshi: session {sess} is already held"; return 2
  -- The ring: what an earlier holder of this session left, if anything.
  let (disk, held, hi) ← Disk.load (dir / "ring") outCfg.cap
  let tx0 := recover outCfg.cap (← IO.monoMsNow) held hi
  -- A new run of the session: the scrollback continues after a marker.
  let mark := if hi > 0 && !pipe then "\r\n[mosshi: session restarted]\r\n".toUTF8 else .empty
  -- The first reservation now, before the program runs or a client can come:
  -- taken on the first output instead, it held that output (a keystroke's echo)
  -- behind a durable sync, and syncs queue across the machine (40 sessions
  -- started together: first echoes 50-220 ms late, locally).
  disk.reserve (tx0.hi + mark.size + 1)
  let envAll := env.filter (fun (k, _) => k != "COVE_SESSION") ++ [("COVE_SESSION", sess), ("COVE", "1")]
  let prog ← match tcp with
    | some t => try tcpProg t catch e => do IO.eprintln s!"mosshi: {t}: {e}"; return 1
    | none => ptyProg <$> ptySpawnEnv argv cwd envAll rows cols
  -- A pipe's output is a byte stream that must arrive whole: the ring holds the program back instead of dropping.
  let ocfg : Cfg := if pipe then { outCfg with policy := .reliable } else outCfg
  let info := fun (status : String) (code : Option Nat) =>
    writeInfo dir ([("session", toJson sess), ("pid", toJson prog.pid), ("cmd", toJson argv), ("cwd", toJson cwd),
      ("status", toJson status)] ++ (match code with | some c => [("code", toJson c)] | none => []))
  info "running" none
  let lfd ← unixListen sockPath
  let me ← getUid
  let st ← Std.Mutex.new ({ tx := tx0 } : State)
  let run := (← IO.monoNanosNow) / 1000 + 1
  -- Tests only: a given run id (a reboot restarts the monotonic clock, so a new run's id can be lower).
  let run ← if (← IO.getEnv "COVE_LINK_TEST") == some "1" then
      pure (((← IO.getEnv "COVE_LINK_TEST_RUN").bind String.toNat?).getD run) else pure run
  -- The pty: output into the ring (and its files), then out to the clients; EOF is the exit.
  let _ ← IO.asTask (prio := .dedicated) do
    let mut first := true
    repeat
      let b ← if first then pure mark else try prog.read catch _ => pure ByteArray.empty
      trace "H.pty" b.size
      if b.isEmpty && !first then break
      first := false
      let mut pending := b
      while pending.size > 0 do
        let now ← IO.monoMsNow
        disk.reserve ((← st.atomically (return (← get).tx.hi)) + pending.size)
        let (hi0, taken, lo) ← st.atomically do
          let s ← get
          let hi0 := s.tx.hi
          let mut tx := s.tx
          let mut taken := 0
          for i in [0:pending.size] do
            let (t, ok) := tx.write' ocfg now pending[i]!
            tx := t
            if ok then taken := taken + 1 else break
          set { s with tx := tx }
          if taken > 0 then pumpAll now
          return (hi0, taken, tx.lo)
        if taken == 0 then IO.sleep 20   -- the ring is full and a client is acking: hold the program back
        else
          disk.append hi0 (pending.extract 0 taken)
          disk.reserveAhead (hi0 + taken)
          disk.trim lo
          pending := pending.extract taken pending.size
    let code ← prog.wait
    info "exited" code
    st.atomically do
      modify fun s => { s with exitCode := code }
      pumpAll (← IO.monoMsNow)
  -- The timers: retransmissions and the exit, for every client.
  let stop ← IO.mkRef false
  let debug := (← IO.getEnv "COVE_LINK_DEBUG") == some "1"
  let _ ← IO.asTask (prio := .dedicated) do
    let mut dumpAt := 0
    while !(← stop.get) do
      IO.sleep 50
      let now ← IO.monoMsNow
      st.atomically do pumpAll now
      if debug && dumpAt ≤ now then
        dumpAt := now + 1000
        let s ← st.atomically get
        let mut cs := []
        for c in s.clients do
          cs := cs ++ [s!"[{c.id} inc={c.inc} acked={c.acked} sent={c.sent} cwnd={c.cwnd} ss={c.ssthresh} srtt={c.srtt} rec={c.recover} dups={c.dups} rtxIn={c.rtxAt - min c.rtxAt now} alive={← c.alive.get} q={← c.queued.get}]"]
        IO.FS.withFile (dir / "debug.log") .append fun h =>
          h.putStrLn s!"{now} lo={s.tx.lo} hi={s.tx.hi} {cs}"
  -- Clients.
  let _ ← IO.asTask (prio := .dedicated) do
    repeat
      let (fd, uid) ← try unixAccept lfd catch _ => break
      if uid != me then fdClose fd; continue
      let c : Client := { id := 0, fd, queue := ← IO.mkRef #[], queued := ← IO.mkRef 0, alive := ← IO.mkRef true,
                          stopped := ← IO.mkRef false, wake := ← Signal.new,
                          writing := ← IO.mkRef false, wlock := ← Std.Mutex.new (), backedOff := ← IO.mkRef false, heardAt := ← IO.mkRef 0 }
      let c ← st.atomically do
        let s ← get
        let c := { c with id := s.nextClient }
        set { s with clients := s.clients.push c, nextClient := s.nextClient + 1 }
        return c
      let _ ← IO.asTask (prio := .dedicated) (writerLoop c)
      -- Pipe mode: close the program's stdin once its input has arrived up to the `eof`.
      let maybeEof : IO Unit := do
        let close ← st.atomically do
          let s0 ← get
          let some n := s0.eofAt | return false
          let some x := s0.clients.find? (·.id == c.id) | return false
          if s0.inClosed || !x.ready || (s0.inRxs.getD x.inc { rx := { inc := run } }).rx.next < n then return false
          set { s0 with inClosed := true }
          return true
        if close then prog.closeIn
      let _ ← IO.asTask (prio := .dedicated) do
        let mut buf := ByteArray.empty
        repeat
          let b ← try fdRead c.fd 65536 catch _ => pure ByteArray.empty
          if b.isEmpty then break
          let (msgs, rest) := drain (buf ++ b)
          buf := rest
          -- Heard from a client whose timer backed off, after a silence of a
          -- second or more: its path is back (resend at once).
          let now ← IO.monoMsNow
          let quiet := now - (← c.heardAt.get) > 1000
          c.heardAt.set now
          if quiet && (← c.backedOff.get) then
            c.backedOff.set false
            st.atomically do modify fun s0 =>
              { s0 with clients := s0.clients.map fun y => if y.id == c.id then { y with backoff := 1, rtxAt := 0 } else y }
          for d in msgs do
            for f in d.frames do
              match f with
              | .ack _ s inc next =>
                if s == streamOut then
                  let now ← IO.monoMsNow
                  st.atomically do
                    let s0 ← get
                    let tx := s0.tx.recvAck now inc next
                    let mut cs := #[]
                    for x in s0.clients do
                      if x.id != c.id then cs := cs.push x; continue
                      let mut x := x
                      if !x.ready || x.inc < inc then
                        -- A new incarnation: start from where it is (a gap first if it is behind `lo`).
                        x := { x with ready := true, inc, acked := next, sent := next, rtxAt := now, exitAt := 0 }
                        -- And tell it this run's input position at once: an attach that
                        -- typed into an earlier run (before a reboot) starts its input
                        -- afresh now, not at its first keystroke here, which it would
                        -- take for the old run's and drop (tools/cove_link_reboot_sim.sh).
                        let r := s0.inRxs.getD inc { rx := { inc := run } }
                        x := { x with owed := some (r.rx.inc, r.rx.next, now) }
                      else if x.inc == inc && x.acked < next && next ≤ tx.hi then
                        -- A round-trip sample, if this ack covers the timed offset.
                        if let some (o, t) := x.probe then
                          if next ≥ o then x := { x with srtt := (7 * x.srtt + (now - t)) / 8, probe := none, backoff := 1 }
                        let d := next - x.acked
                        let cw := if x.cwnd < x.ssthresh then x.cwnd + d else x.cwnd + max 1 (chunk * d / x.cwnd)
                        x := { x with adv := next - x.acked }
                        x := { x with acked := next, sent := max x.sent next, rtxAt := now + x.rtx, dups := 0,
                                      cwnd := min window cw, holeNow := next < x.recover }
                      else if x.inc == inc && x.acked == next && x.acked < x.sent then
                        x := { x with dups := x.dups + 1 }
                      cs := cs.push (← pump tx s0.exitCode s0.seq now x)
                    set { s0 with tx := tx, clients := cs, seq := s0.seq + 1 }
              | .data _ s lo off bs =>
                if s == streamIn then
                  -- Whose keystrokes: the attach incarnation its out acks named (until then, dropped and resent).
                  let got ← st.atomically do
                    let s0 ← get
                    let some x := s0.clients.find? (·.id == c.id) | return none
                    if !x.ready then return none
                    let r0 := s0.inRxs.getD x.inc { rx := { inc := run } }
                    let (r, evs) := r0.push (lo, off, bs)
                    -- Terminal sessions: the ack is owed (before the bytes reach
                    -- the program, so its echo finds it); pipes ack at once.
                    let now ← IO.monoMsNow
                    let cs := if pipe then s0.clients else
                      s0.clients.map fun y => if y.id == c.id then { y with owed := some (r.rx.inc, r.rx.next, now) } else y
                    set { s0 with inRxs := s0.inRxs.insert x.inc r, clients := cs }
                    return some (r.rx, evs)
                  trace "H.in" bs.length
                  if let some (r, evs) := got then
                    let bytes := evs.filterMap fun e => match e with | .data x => some x | .gap _ => none
                    unless bytes.isEmpty do
                      try prog.write ⟨bytes.toArray⟩ catch _ => pure ()
                      trace "H.wr" bytes.length
                    if pipe then
                      enqueue c (msgBytes 0 [.ack 0 streamIn r.inc r.next])
                      maybeEof
              | .eof _ n =>
                if pipe then
                  st.atomically (modify fun s0 => { s0 with eofAt := some (s0.eofAt.getD n) })
                  maybeEof
              | .resize _ r k => try prog.resize r.toUInt16 k.toUInt16 catch _ => pure ()
              | _ => pure ()
        c.alive.set false
        c.wake.notify
        st.atomically do modify fun s => { s with clients := s.clients.filter (·.id != c.id) }
        try fdShutdown c.fd catch _ => pure ()
        for _ in [0:500] do
          if ← c.stopped.get then break
          IO.sleep 10
        try fdClose c.fd catch _ => pure ()
  -- Stay while the program runs, or while anyone is attached after it exits.
  -- A pipe also stays until its output is acked (its client may be
  -- reconnecting), for up to ten minutes with nobody attached.
  let mut aloneAt := 0
  repeat
    IO.sleep 200
    let s ← st.atomically get
    if s.exitCode.isSome && s.clients.isEmpty && (!pipe || s.tx.acked ≥ s.tx.hi) then break
    if pipe && s.exitCode.isSome && s.clients.isEmpty then
      let now ← IO.monoMsNow
      if aloneAt == 0 then aloneAt := now
      else if now - aloneAt > 600000 then break
    else aloneAt := 0
  stop.set true
  try IO.FS.removeFile sockPath catch _ => pure ()
  -- A pipe session is one connection: nothing of it is kept.
  if pipe then try IO.FS.removeDirAll dir catch _ => pure ()
  -- Wake the accept task first: on Linux a `close` does not end a blocked
  -- `accept`, and the process lasts as long as its tasks (it never exited).
  try fdShutdown lfd catch _ => pure ()
  fdClose lfd
  return 0

/-! ## The client -/

def inCfg : Cfg := { policy := .reliable, cap := 64 * 1024, grace := 30000, rto := 300 }

/-- The client's side: its socket, the seq of the next message, the input
ring, the out stream's `next`, and the holder run its input ring is for. -/
structure AState where
  fd : UInt32
  seq : Nat := 0
  inTx : BTx := {}
  next : Nat := 0
  run : Nat := 0

/-- Attach through `connect` (the session's own socket, or a channel of the
link daemon, which `first` opens). If the connection drops, it connects again
for up to `persistMs` and carries on: the out stream from where it is, the
input ring from the holder's ack.

Pipe mode (`pipe`, a forwarded connection): the input is `rd` and the output
`wr`, both byte streams; no terminal, no escape key, no notices in the
stream. The end of the input is sent as an `eof` at its offset, a gap in
the output is an error, and the result is the program's exit code.
`again`, if given, replaces `first` when connecting again (a forwarded
connection must not be opened twice: its reconnects do not create). -/
def attachWith (sess : String) (connect : IO UInt32) (first : List Wire.Frame := []) (persistMs : Nat := 3000)
    (pipe : Bool := false) (again : Option (List Wire.Frame) := none) (rd : IO ByteArray := fdRead 0 1024) (wr : ByteArray → IO Unit := fun b => fdWrite 1 b)
    (predict : String := "off") :
    IO UInt32 := do
  let fd0 ← try connect catch e => do IO.eprintln s!"mosshi: {e}"; return 2
  let inc := (← IO.monoNanosNow) / 1000 % (2 ^ 48) + 1
  let note : String → IO Unit := fun m =>
    if pipe then IO.eprintln s!"mosshi: {m}" else try fdWrite 1 s!"\r\n[mosshi: {m}]\r\n".toUTF8 catch _ => pure ()
  let inEnd ← IO.mkRef false
  -- Pipe mode: a host that never answers ends the connection after 30 s
  -- (once it has answered, drops are waited out for `persistMs`).
  let heard ← IO.mkRef false
  let start ← IO.monoMsNow
  let saved ← (if pipe then throw (IO.userError "pipe") else termRaw 0).toBaseIO
  -- Local echo prediction (`CoveLink.Predict`): on once the terminal says it
  -- has the overlay (or `force`). `predOn` is read first, so with it off
  -- nothing more runs per keystroke or per output chunk.
  let pm ← Std.Mutex.new ({ always := predict == "on" || predict == "force", enabled := predict == "force" } : Predict.P)
  let predOn ← IO.mkRef (predict == "force")
  if !pipe && (predict == "auto" || predict == "on") && saved matches .ok _ then
    if ((← IO.getEnv "TERM").getD "").startsWith "xterm-kitty" then
      try fdWrite 1 ⟨Predict.probeL.toArray⟩ catch _ => pure ()
  let predWrite : (Predict.P → Predict.P × List UInt8) → IO Unit := fun f => do
    if ← predOn.get then
      pm.atomically do
        let (p, b) := f (← get)
        set p
        unless b.isEmpty do try fdWrite 1 ⟨b.toArray⟩ catch _ => pure ()
  let restore := do
    predWrite (·.clear)
    if let .ok sv := saved then try termRestore 0 sv catch _ => pure ()
  let done ← IO.mkRef (none : Option Nat)
  let st ← Std.Mutex.new ({ fd := fd0 } : AState)
  let sendRaw : List Wire.Frame → Std.AtomicT AState IO Unit := fun fs => do
    let a ← get
    set { a with seq := a.seq + 1 }
    fdWrite a.fd (msgBytes a.seq fs)
  let connected ← IO.mkRef false
  let hello : IO (List Wire.Frame) := do
    let size ← (termSize 1).toBaseIO
    let n ← st.atomically (return (← get).next)
    let first := if ← connected.get then again.getD first else first
    connected.set true
    return first ++ [.ack 0 streamOut inc n] ++ (match size with | .ok (r, c) => if pipe then [] else [.resize 0 r.toNat c.toNat] | .error _ => [])
  let h0 ← hello
  st.atomically (sendRaw h0)
  -- Keystrokes: into the in ring (reliable: typing waits while it is full), then sent.
  let _ ← IO.asTask (prio := .dedicated) do
    let mut esc := false
    repeat
      let b ← try rd catch _ => pure ByteArray.empty
      trace "A.in" b.size
      if b.isEmpty then
        if pipe then
          inEnd.set true
          try st.atomically (do sendRaw [.eof 0 (← get).inTx.hi]) catch _ => pure ()
        break
      -- The terminal's answer to the overlay probe is not input.
      let b ← if pipe || predict == "off" then pure b else
        match Predict.takeReply b.toList with
        | some (rest, has) =>
          predOn.set has
          pm.atomically (modify fun p => { p with enabled := has })
          pure ⟨rest.toArray⟩
        | none => pure b
      if b.isEmpty then continue
      let mut out : ByteArray := if pipe then b else .empty
      let mut detach := false
      for x in (if pipe then [] else b.toList) do
        if esc then
          esc := false
          if x == 0x64 then detach := true; break   -- Ctrl-] d
          else out := out.push x
        else if x == 0x1d then esc := true
        else out := out.push x
      let mut i := 0
      while i < out.size do
        let now ← IO.monoMsNow
        let took ← st.atomically do
          let a ← get
          let t0 := a.inTx
          let hi0 := t0.hi
          let mut t := t0
          let mut k := 0
          for j in [i:out.size] do
            let (t', ok) := t.write' inCfg now out[j]!
            t := t'
            if ok then k := k + 1 else break
          if k > 0 then
            if t0.acked ≥ hi0 then t := { t with rtxAt := now + inCfg.rto }
            set { a with inTx := t }
            try sendRaw (sliceFrames streamIn t hi0 k) catch _ => pure ()
            trace "A.sent" k
          return k
        if took == 0 then IO.sleep 20 else i := i + took
      -- Sent first, then predicted: the prediction never holds up a keystroke.
      let now ← IO.monoMsNow
      predWrite fun p => (p.onInput now out.toList).refresh false
      if detach then done.set (some 0); break
  -- Resizes: poll the terminal's size.
  let _ ← IO.asTask (prio := .dedicated) do
    if pipe then return
    let mut last := (← (termSize 1).toBaseIO).toOption
    while (← done.get).isNone do
      IO.sleep 300
      let now := (← (termSize 1).toBaseIO).toOption
      if now != last then
        if let some (r, c) := now then try st.atomically (sendRaw [.resize 0 r.toNat c.toNat]) catch _ => pure ()
        last := now
  -- Timers: resend unacked keystrokes; ack the out stream (also the keepalive).
  let _ ← IO.asTask (prio := .dedicated) do
    let mut ackAt := 0
    while (← done.get).isNone do
      IO.sleep 50
      let now ← IO.monoMsNow
      st.atomically do
        let a ← get
        let t := a.inTx
        if t.acked < t.hi && t.rtxAt ≤ now then
          let from_ := max t.lo t.acked
          set { a with inTx := { t with rtxAt := now + inCfg.rto } }
          try sendRaw (sliceFrames streamIn t from_ (t.hi - from_)) catch _ => pure ()
      predWrite fun p => (p.expire now).refresh false
      if pipe && !(← heard.get) && now - start > 30000 && (← done.get).isNone then
        note s!"{sess}: no answer from the host"
        done.set (some 254)
      if ackAt ≤ now then
        let ended ← inEnd.get
        st.atomically do
          let a ← get
          try sendRaw ([.ack 0 streamOut inc a.next] ++ (if ended then [.eof 0 a.inTx.hi] else [])) catch _ => pure ()
        ackAt := now + 500
  -- Output, and reconnecting when the connection drops.
  let reader ← IO.asTask (prio := .dedicated) do
    let mut rx : Reasm.RS := { rx := { inc } }
    let mut buf := ByteArray.empty
    repeat
      let fd ← st.atomically (return (← get).fd)
      let b ← try fdRead fd 65536 catch _ => pure ByteArray.empty
      if b.isEmpty then
        if (← done.get).isSome then break
        -- Connect again, for up to `persistMs`.
        try fdClose fd catch _ => pure ()
        let t0 ← IO.monoMsNow
        let mut nfd : Option UInt32 := none
        let mut wait := 100
        while nfd.isNone && (← IO.monoMsNow) - t0 < persistMs && (← done.get).isNone do
          match ← connect.toBaseIO with
          | .ok f => nfd := some f
          | .error _ => IO.sleep wait.toUInt32; wait := min 2000 (wait * 2)
        match nfd with
        | none =>
          if (← done.get).isNone then
            note s!"lost {sess}"
            done.set (some 255)
          break
        | some f =>
          buf := .empty
          st.atomically do modify fun a => { a with fd := f }
          let h ← hello
          try st.atomically (sendRaw h) catch _ => pure ()
          continue
      let (msgs, rest) := drain (buf ++ b)
      buf := rest
      unless msgs.isEmpty do heard.set true
      for d in msgs do
        for f in d.frames do
          match f with
          | .data _ s lo off bs =>
            if s == streamOut then
              trace "A.rx" bs.length
              let (r, evs) := rx.push (lo, off, bs)
              rx := r
              let mut out : Array UInt8 := #[]
              let mut gap := false
              for e in evs do
                match e with
                | .data x => out := out.push x
                | .gap n =>
                  if pipe then gap := true
                  else out := out ++ s!"\r\n[mosshi: {n} bytes of earlier output were dropped]\r\n".toUTF8.toList.toArray
              unless out.isEmpty do
                trace "A.out" out.size
                let now ← IO.monoMsNow
                try
                  if ← predOn.get then
                    pm.atomically do
                      let (p, b) := (← get).wrap now out.toList
                      set p
                      wr ⟨b.toArray⟩
                  else wr ⟨out⟩
                catch _ =>
                  if pipe && (← done.get).isNone then note s!"{sess}: the output could not be written"; done.set (some 252)
              if gap && (← done.get).isNone then note s!"{sess}: output was dropped"; done.set (some 253)
          | .ack _ s i n =>
            if s == streamIn then
              let now ← IO.monoMsNow
              st.atomically do
                let a ← get
                -- A new holder run is a new program: its input starts afresh
                -- (what was typed for the old run is not replayed into it).
                let a := if a.run != 0 && i != a.run then { a with inTx := {}, run := i } else { a with run := i }
                let t := a.inTx
                let t' := t.recvAck now i n
                set { a with inTx := if t'.acked > t.acked then { t' with rtxAt := now + inCfg.rto } else t' }
          | .exit _ code =>
            if (← done.get).isNone then
              unless pipe do note s!"{sess} exited ({code})"
              done.set (some code)
          | .cls _ why =>
            if (← done.get).isNone then
              note s!"{sess}: {String.fromUTF8! ⟨why.toArray⟩}"
              done.set (some 254)
          | _ => pure ()
      let n := rx.rx.next
      try st.atomically do
          modify fun a => { a with next := n }
          sendRaw [.ack 0 streamOut rx.rx.inc n]
        catch _ => pure ()
  repeat
    IO.sleep 20
    if (← done.get).isSome then break
  restore
  -- Wake the output task (on Linux a `close` does not end a blocked `read`,
  -- and the process lasts as long as its tasks), then close.
  let fd ← st.atomically (return (← get).fd)
  try fdShutdown fd catch _ => pure ()
  for _ in [0:200] do
    if ← IO.hasFinished reader then break
    IO.sleep 10
  try fdClose (← st.atomically (return (← get).fd)) catch _ => pure ()
  return ((← done.get).getD 0).toUInt32

def attach (sess : String) : IO UInt32 := do
  let dir ← sessDir sess
  unless ← (dir / "sock").pathExists do
    IO.eprintln s!"mosshi: no session {sess} here (mosshi ls)"; return 2
  attachWith sess (unixConnect (dir / "sock").toString)

/-- The sessions held on this host. -/
def ls : IO Unit := do
  let base ← baseDir
  unless ← base.pathExists do return
  for e in ← base.readDir do
    let info := e.path / "info.json"
    if ← info.pathExists then
      let j := (Json.parse (← IO.FS.readFile info)).toOption.getD Json.null
      let st := (j.getObjValAs? String "status").toOption.getD "?"
      let live ← (unixConnect (e.path / "sock").toString).toBaseIO
      if let .ok fd := live then fdClose fd
      let st := if st == "running" && !(live matches .ok _) then "lost (holder gone)" else st
      IO.println s!"{e.fileName}\t{st}\t{(j.getObjVal? "cmd").toOption.map Json.compress |>.getD ""}"

end CoveLink.Hold
