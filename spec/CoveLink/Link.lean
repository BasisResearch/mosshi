import CoveLink.Hold
import CoveLink.Udp
import Std.Async.UDP
import Std.Async.TCP
import Std.Data.HashMap

/-!
# The link (L3): one UDP flow per host pair, many sessions on it

`docs/link-protocol.md` §3. Two programs:

* `mosshi daemon` on the host: one UDP socket on the host's tailnet
  address. A peer is authorized by `tailscale whois` and an allowlist
  (`~/.config/mosshi/allow`, else `~/.config/cove-link/allow`: lines `user LOGIN` or `node NAME`; without the
  file, only this node's own user). A channel opened by `opn` is a connection to
  the session's holder (`mosshi hold`, started if the spec asks for it).
* `mosshi linkd HOST` on the Mac: the link to one host, started on demand by
  `mosshi attach --host HOST`. Each `attach` is a channel: its connection to
  `linkd`'s Unix socket (`~/.cache/cove-link/l/HOST.sock`, 0600, same uid).

**The daemons only relay.** Each frame of a channel crosses with its `sess`
field set to the channel, and each side hands it on to its local socket.
They hold no stream state: they may drop, duplicate, reorder or delay frames,
which is the network of the model. The streams' sender and receiver are the
holder and `attach` (`CoveLink.Hold`), so every statement of `Spec` §1 is
about them, end to end, whatever the daemons do, crash and restart included.

**Many sessions on one link** (`Spec` §2). Every turn of the sender takes one
frame from the channel `Mux.pick` chooses among the ready ones (a channel is
ready when it has a frame and credit), and the pointer moves past it, exactly
`Mux.schedule`: so `rr_wait` holds of it. A channel's credit is the model's
`Credit`: a frame goes only when `sent - acked < win` (`credit_bounded`); the
peer grants credit (`credit chan n`: `n` frames of the channel received) as its
local writer keeps up, so a viewer that stops reading holds up only its own
channel. A frame lost on the way is never granted; after `2 rtt + 200 ms`
without progress the sender takes the window back (`acked := sent`, a step
`CStep.ack` allows).

**Pacing** is AIMD on the datagram rate: the receiver reports
(`rpt hi count`) every 100 ms; more than 5% lost halves the rate, otherwise it
grows. It only delays turns.

**Roaming.** The host answers the newest authorized address of the link (its
id is in every datagram), so a client on a new address needs nothing more.
A daemon restart is seen in `hello` (a new daemon incarnation): `linkd` opens
its channels again, and the streams carry on from their acks.
-/

namespace CoveLink.Link

open Std.Async Std.Net Lean Mochi.Link CoveLink.Sys CoveLink.Hold

abbrev Frame := Wire.Frame

instance : Inhabited Wire.Frame := ⟨.ping 0⟩

initialize debugLink : Bool ← return (← IO.getEnv "COVE_LINK_DEBUG") == some "1"

def defaultPort : Nat := 7767
/-- Frame bytes per datagram (1200 less the 12-byte header). -/
def room : Nat := 1188
/-- Frames of one channel in flight. -/
def credWin : Nat := 512
/-- Frames a channel's local writer may hold before credit stops. -/
def localMax : Nat := 256

/-- The wall clock in milliseconds since 1970 (for logs set beside another program's). -/
def epochMs : IO Nat := do
  return (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.toInt.toNat

def tailscaleBin : IO String := do
  -- Tests only: a stand-in that answers `whois` for made-up peers.
  if (← IO.getEnv "COVE_LINK_TEST") == some "1" then
    if let some t ← IO.getEnv "COVE_LINK_TAILSCALE" then return t
  for p in ["/Applications/Tailscale.app/Contents/MacOS/Tailscale", "/usr/bin/tailscale", "/usr/local/bin/tailscale",
            "/opt/homebrew/bin/tailscale"] do
    if ← System.FilePath.pathExists p then return p
  return "tailscale"

def tailscale (args : Array String) : IO String := do
  let o ← IO.Process.output { cmd := ← tailscaleBin, args }
  if o.exitCode != 0 then throw (IO.userError s!"tailscale {args}: {o.stderr.trimAscii}")
  return o.stdout

def ip4 (s : String) : Option IPv4Addr := IPv4Addr.ofString s

def addrIp : SocketAddress → String
  | .v4 a => toString a.addr
  | .v6 a => toString a.addr

/-! ## Frames and channels -/

/-- The channel a frame belongs to, if any. -/
def chanOf : Frame → Option Nat
  | .data s .. | .ack s .. | .resize s .. | .exit s .. | .opn s .. | .cls s .. | .mark s .. | .eof s .. => some s
  | _ => none

def withChan (c : Nat) : Frame → Frame
  | .data _ a b d e => .data c a b d e
  | .ack _ a b d => .ack c a b d
  | .resize _ a b => .resize c a b
  | .exit _ a => .exit c a
  | .opn _ a => .opn c a
  | .cls _ a => .cls c a
  | .eof _ a => .eof c a
  | f => f

def frameLen (f : Frame) : Nat := Wire.frameSize f   -- `= (Wire.encode f).length`: `Wire.frameSize_eq`

def utf8 (s : String) : List UInt8 := s.toUTF8.toList
def ofUtf8 (b : List UInt8) : String := String.fromUTF8! ⟨b.toArray⟩

/-- The local end of a channel: a socket and its writer task, so a slow
reader holds up only itself. `written` counts the frames handed on. -/
structure Local where
  fd : UInt32
  queue : IO.Ref (Array (ByteArray × Nat))
  queued : IO.Ref Nat
  alive : IO.Ref Bool
  written : IO.Ref Nat
  /-- The writer task has stopped (it no longer touches `fd`). -/
  stopped : IO.Ref Bool
  /-- Wakes the writer (frames queued, or stopping). -/
  wake : Signal
  /-- The writer owns the socket's output: set whenever anything is queued,
  cleared by the writer (under `lock`) once the queue is empty. While it is
  clear, `push` writes directly; `lock` orders those writes and the queue. -/
  writing : IO.Ref Bool
  lock : Std.Mutex Unit

def Local.new (fd : UInt32) : IO Local :=
  return { fd, queue := ← IO.mkRef #[], queued := ← IO.mkRef 0, alive := ← IO.mkRef true, written := ← IO.mkRef 0,
           stopped := ← IO.mkRef false, wake := ← Signal.new, writing := ← IO.mkRef false,
           lock := ← Std.Mutex.new () }

/-- End a channel's local end from anywhere: its reader wakes with end of file
and closes the descriptor (`Reader.finish`). Nothing else closes it, so its number
is never reused while a task of this channel still uses it. -/
def Local.stop (l : Local) : IO Unit := do
  l.alive.set false
  l.wake.notify
  try fdShutdown l.fd catch _ => pure ()

/-- Hand frames on (as one message, `sess` 0). A writer that has fallen far
behind loses them, as the network may. -/
def Local.push (l : Local) (fs : List Frame) (direct : Bool := true) : IO Unit := do
  if fs.isEmpty || !(← l.alive.get) then return
  if (← l.queued.get) > localMax * 4 then return
  let b := msgBytes 0 (fs.map (withChan 0))
  let k := fs.length
  -- Written here when the writer is idle (no hand-off to its thread); what the
  -- socket does not take at once is queued behind it, in order.
  let direct ← l.lock.atomically do
    let off ← if !direct || (← l.writing.get) then pure 0 else
      (do return (← fdWriteSome l.fd b 0).toNat) <|> pure 0
    if off == b.size then return true
    l.writing.set true
    let _ ← l.queued.modifyGet fun n => ((), n + k)
    l.queue.modify (·.push (b.extract off b.size, k))
    return false
  if direct then
    trace "L.wr" b.size
    let _ ← l.written.modifyGet fun n => ((), n + k)
  else l.wake.notify

def Local.loop (l : Local) : IO Unit := do
  while ← l.alive.get do
    -- A push or stop after this look is remembered by `wake` (the wait below
    -- returns at once).
    let batch ← l.queue.modifyGet fun q => (q, #[])
    if batch.isEmpty then
      -- Nothing left: hand the socket back to direct writes (under the lock, so
      -- nothing is queued between the look and the hand-back).
      let idle ← l.lock.atomically do
        if (← l.queue.get).isEmpty then l.writing.set false; return true else return false
      if idle then l.wake.wait
      continue
    for (b, k) in batch do
      try fdWrite l.fd b catch e => do
        if debugLink then IO.eprintln s!"local write failed: {e}"
        l.alive.set false
      trace "L.wr" b.size
      let _ ← l.queued.modifyGet fun n => ((), n - k)
      let _ ← l.written.modifyGet fun n => ((), n + k)
  l.stopped.set true

structure Chan where
  id : Nat
  loc : Local
  /-- Frames toward the peer, from `head`. -/
  q : Array Frame := #[]
  head : Nat := 0
  /-- Frames read from the local end, and those dropped for a full queue (debug). -/
  fromLocal : Nat := 0
  dropped : Nat := 0
  cr : Credit := { win := credWin }
  /-- When credit last moved (or the window last filled). -/
  crAt : Nat := 0
  /-- `loc.written` when this channel (re)opened: credit counts from it. -/
  base : Nat := 0
  granted : Nat := 0
  grantAt : Nat := 0
  /-- Frames of the channel received from the peer (credit to grant). -/
  recvd : Nat := 0
  /-- Mac side: the spec, repeated as `opn` until the host answers. -/
  spec : List UInt8 := []
  heard : Bool := true
  opnAt : Nat := 0

def Chan.pending (c : Chan) : Nat := c.q.size - c.head

def Chan.ready (c : Chan) : Bool := c.pending > 0 && c.cr.sent - c.cr.acked < c.cr.win

/-- Frames a channel may queue at rate `rate`: about 100 ms of sending, as a
network's buffer would hold; past it a frame is dropped (the streams resend).
A deep queue would only delay every retransmission behind it. -/
def queueMax (rate : Nat) : Nat := max 128 (rate / 10 / 1100)

def Chan.enqueue (c : Chan) (f : Frame) (rate : Nat := 4000000) : Chan :=
  let c := { c with fromLocal := c.fromLocal + 1 }
  if c.pending > queueMax rate then { c with dropped := c.dropped + 1 } else
  let c := if c.head > 1024 && c.head * 2 > c.q.size then { c with q := c.q.extract c.head c.q.size, head := 0 } else c
  { c with q := c.q.push (withChan c.id f) }

structure LinkSt where
  id : Nat
  myInc : Nat
  peerInc : Nat := 0
  peer : Option SocketAddress := none
  chans : Array Chan := #[]
  rr : Nat := 0
  seq : Nat := 0
  ctl : Array Frame := #[]
  -- receiving: for `rpt`
  rxHi : Nat := 0
  rxCount : Nat := 0
  lastRx : Nat := 0
  -- sending: AIMD pacing in bytes per second
  rate : Nat := 4000000
  tokens : Int := 64000
  fillAt : Nat := 0
  limited : Bool := false
  rptHi : Nat := 0
  rptCount : Nat := 0
  rtt : Nat := 200
  /-- The last round trip measured, and the least lately (it creeps up toward
  later samples, so a longer path is learnt): their gap is the queue the link
  is building in the network. -/
  lastRtt : Nat := 0
  minRtt : Nat := 0
  /-- The sequence number when the rate was last cut. -/
  cutSeq : Nat := 0
  pingAt : Nat := 0
  rptAt : Nat := 0
  helloAt : Nat := 0
  dumpAt : Nat := 0

def LinkSt.find (L : LinkSt) (c : Nat) : Option Chan := L.chans.find? (·.id == c)
def LinkSt.update (L : LinkSt) (c : Nat) (f : Chan → Chan) : LinkSt :=
  { L with chans := L.chans.map fun x => if x.id == c then f x else x }

/-- The link's state taken out of its mutex (a placeholder there until `set`),
so the updates that follow happen in place. Read with `get` it stays shared,
and every update copies its arrays (the channels, and a channel's whole queue,
each element's count bumped atomically): measured as most of a burst's cost.
Nothing between a take and its `set` may throw. -/
def takeSt : Std.AtomicT LinkSt IO LinkSt := modifyGet fun L => (L, { id := L.id, myInc := L.myInc })

def datagram (link seq : Nat) (fs : List Frame) : ByteArray :=
  Wire.packB { link, seq, frames := fs }   -- `= ⟨(Wire.pack _).toArray⟩`: `Wire.packB_eq`

/-- The sender's turns, until no channel is ready or the pacing budget is
spent: link frames first, then one frame per turn from the channel `Mux.pick`
chooses, packed into datagrams of at most `room` bytes. -/
def LinkSt.turns (L : LinkSt) (now : Nat) : LinkSt × Array ByteArray := Id.run do
  let mut L := L
  -- Refill the token bucket.
  let dt := now - L.fillAt
  L := { L with tokens := min (L.tokens + (L.rate * dt / 1000 : Nat)) (max 4000 (L.rate / 20) : Nat), fillAt := now }
  let mut out : Array ByteArray := #[]
  let mut cur : Array Frame := #[]
  let mut curLen := 0
  let mut flush := fun (L : LinkSt) (cur : Array Frame) (out : Array ByteArray) =>
    if cur.isEmpty then (L, out) else
    ({ L with seq := L.seq + 1 }, out.push (datagram L.id (L.seq % 2 ^ 32) cur.toList))
  for f in L.ctl do
    let n := frameLen f
    if curLen + n > room then
      (L, out) := flush L cur out; cur := #[]; curLen := 0
    cur := cur.push f; curLen := curLen + n
  L := { L with ctl := #[] }
  let mut limited := false
  -- The channel whose frames the current datagram ends with (a `mark` starts each run).
  let mut runOf : Option Nat := none
  for _ in [0:100000] do
    if L.tokens ≤ 0 then limited := true; break
    let n := L.chans.size
    let chans := L.chans
    match pick n L.rr (fun i => (chans[i]?.map Chan.ready).getD false) with
    | none => break
    | some j =>
      let some c := chans[j]? | break
      let some f := c.q[c.head]? | break
      let idx := c.cr.sent
      let c := { c with head := c.head + 1, cr := { c.cr with sent := c.cr.sent + 1 } }
      L := { L with chans := L.chans.set! j c, rr := j + 1 }
      let mk : Frame := .mark c.id idx
      let k := frameLen f
      if curLen + k + frameLen mk > room then
        (L, out) := flush L cur out; cur := #[]; curLen := 0; runOf := none
      if runOf != some c.id then
        cur := cur.push mk; curLen := curLen + frameLen mk; runOf := some c.id
      cur := cur.push f; curLen := curLen + k
      L := { L with tokens := L.tokens - k }
  (L, out) := flush L cur out
  return ({ L with limited := limited || L.limited }, out)

/-- The least pacing rate, bytes per second (32 kbit/s): below any link a
terminal is used over. (It was 250000, 2 Mbit/s: on a 1 Mbit/s or 256 kbit/s
link the sender overflowed the network's queue for good, and most of a burst
was lost and resent.) -/
def rateMin : Nat := 4000

/-- AIMD on a report from the peer, and a back-off on a queue building. -/
def LinkSt.onReport (L : LinkSt) (hi count : Nat) : LinkSt :=
  let sent := hi - L.rptHi
  let got := count - L.rptCount
  -- Judged over at least 10 datagrams: fewer are left to add up with the
  -- next report (judging and forgetting them, a slow link's rate never moved).
  if sent < 10 then L else
  let L := { L with rptHi := max L.rptHi hi, rptCount := max L.rptCount count }
  -- One cut per window: none again until the reports cover datagrams sent
  -- after it (a queue drains slowly, and every report meanwhile would cut).
  let canCut := hi ≥ L.cutSeq
  -- Loss is taken for congestion only with a queue building (the round trip
  -- past its least): an overflowing queue is full first. Random loss on a
  -- lossy path is not (cut for it, 10% loss held the rate at its floor).
  let queued := L.minRtt == 0 || L.lastRtt > L.minRtt * 3 / 2 + 30
  if canCut && queued && got * 100 < sent * 95 then { L with rate := max rateMin (L.rate * 6 / 10), limited := false, cutSeq := L.seq }
  -- A queue building in the network (the round trip well past its least):
  -- back off before the queue overflows. A slow link's queue holds seconds.
  else if canCut && L.minRtt > 0 && L.lastRtt > 2 * L.minRtt + 100 then
    { L with rate := max rateMin (L.rate * 8 / 10), limited := false, cutSeq := L.seq }
  else if !canCut then { L with limited := false }
  else if L.limited && (L.minRtt == 0 || L.lastRtt ≤ L.minRtt * 3 / 2 + 30) then
    { L with rate := min 200000000 (L.rate + max rateMin (L.rate / 8)), limited := false }
  else { L with limited := false }


def LinkSt.dump (L : LinkSt) (who : String) : IO Unit := do
  let mut cs := []
  for c in L.chans do
    cs := cs ++ [s!"[{c.id} q={c.pending} in={c.fromLocal} drop={c.dropped} sent={c.cr.sent} acked={c.cr.acked} recvd={c.recvd} granted={c.granted} local={← c.loc.alive.get}/{← c.loc.queued.get}/{← c.loc.written.get}]"]
  IO.eprintln s!"{who} rate={L.rate} tok={L.tokens} rtt={L.rtt} last={L.lastRtt} min={L.minRtt} seq={L.seq} rx={L.rxCount}/{L.rxHi} {cs}"

/-- Timers: hello, pings, reports, credit grants, the credit timeout, `opn`
repeats. -/
def LinkSt.tick (L : LinkSt) (now : Nat) (mac : Bool) : IO LinkSt := do
  let mut L := L
  if debugLink && L.dumpAt ≤ now then
    L.dump (if mac then "linkd" else "daemon")
    L := { L with dumpAt := now + 1000 }
  if L.helloAt ≤ now then
    L := { L with ctl := if mac then L.ctl.push (.hello L.peerInc L.myInc) else L.ctl, helloAt := now + 1000 }
  -- Pings every 250 ms: pacing watches the round trip for a queue building.
  if L.pingAt ≤ now then
    L := { L with ctl := L.ctl.push (.ping now), pingAt := now + 250 }
  if L.rptAt ≤ now then
    L := { L with ctl := L.ctl.push (.rpt L.rxHi L.rxCount), rptAt := now + 100 }
  let mut cs := #[]
  for c in L.chans do
    let mut c := c
    let w := (← c.loc.written.get) - c.base
    let q ← c.loc.queued.get
    -- Grant what arrived, while the local writer keeps up.
    let g := if q ≤ localMax then c.recvd else min c.recvd w
    if g > c.granted || (c.grantAt ≤ now && g > 0) then
      L := { L with ctl := L.ctl.push (.credit c.id g) }
      c := { c with granted := max c.granted g, grantAt := now + 500 }
    -- A window that has not moved: frames were lost on the way; take it back.
    if c.cr.sent - c.cr.acked ≥ c.cr.win && c.crAt + 2 * L.rtt + 200 ≤ now then
      c := { c with cr := { c.cr with acked := c.cr.sent }, crAt := now }
    if mac && !c.heard && c.opnAt ≤ now then
      L := { L with ctl := L.ctl.push (.opn c.id c.spec) }
      c := { c with opnAt := now + max 200 (2 * L.rtt) }
    cs := cs.push c
  return { L with chans := cs }

/-- A link frame (not of a channel). Returns the new state. -/
def LinkSt.onLink (L : LinkSt) (now : Nat) (f : Frame) : LinkSt :=
  match f with
  | .ping t => { L with ctl := L.ctl.push (.pong t) }
  | .pong t =>
    if now < t then L else
    let r := max 1 (now - t)
    let m := if L.minRtt == 0 || r < L.minRtt then r else L.minRtt + (r - L.minRtt) / 64
    { L with rtt := max 1 ((L.rtt * 7 + r) / 8), lastRtt := r, minRtt := m }
  | .rpt h c => L.onReport h c
  | .credit c n => L.update c fun x =>
      if n ≤ x.cr.sent && n > x.cr.acked then { x with cr := { x.cr with acked := n }, crAt := now } else x
  | _ => L

/-- Count a datagram received (for `rpt`). -/
def LinkSt.counted (L : LinkSt) (seq now : Nat) : LinkSt :=
  { L with rxHi := max L.rxHi seq, rxCount := L.rxCount + 1, lastRx := now }

/-- Frames of channel `c` from the peer: on to the local socket. A `mark n`
says the frames after it are the channel's `n`th, `n+1`th, ...: `recvd`
counts by index, so a frame lost on the way is counted too (it was sent and
is gone), and the grant tracks what the sender sent. Returns the state and
what to hand to the local end (by `writeOut`, after the link's lock is released). -/
def deliver (L : LinkSt) (c : Nat) (fs : List Frame) : LinkSt × Option (Local × List Frame) := Id.run do
  match L.find c with
  | none => return (L, none)
  | some ch =>
    let data := fs.filter fun f => !(f matches .mark ..)
    let mut idx := ch.recvd
    for f in fs do
      match f with
      | .mark _ n => idx := max idx n
      | _ => idx := idx + 1
    let idx' := idx
    return (L.update c fun x => { x with recvd := max x.recvd idx', heard := true }, some (ch.loc, data))

/-- Ways a daemon's local reads and writes are split (by descriptor), so a
burst of many sessions is spread over cores as ssh's per-session processes are,
at one wake-up per way rather than one per session. -/
def ways : Nat := 4

/-- Write workers for ways `1 .. ways-1` (way 0 is the receiving thread itself). -/
structure WritePool where
  qs : Array (IO.Ref (Array (Local × List Frame)))
  wakes : Array Signal

def WritePool.new : IO WritePool := do
  let mut qs := #[]
  let mut wakes := #[]
  for _ in [1:ways] do
    let q ← IO.mkRef #[]
    let w ← Signal.new
    qs := qs.push q; wakes := wakes.push w
    let _ ← IO.asTask (prio := .dedicated) do
      repeat
        -- A hand-off after this look is remembered by `w`.
        let batch ← q.modifyGet fun b => (b, #[])
        if batch.isEmpty then w.wait; continue
        for (l, fs) in batch do try l.push fs catch _ => pure ()
  return { qs, wakes }

/-- Hand a datagram's frames to their local ends, outside the link's lock (so
the senders are not held up meanwhile): way 0 written here, the others by
their workers. (The daemons relay; the ends reassemble, so order across
channels is free; a channel always takes the same way, so its own order holds.) -/
def WritePool.out (P : WritePool) (outs : Array (Local × List Frame)) : IO Unit := do
  let mut buckets : Array (Array (Local × List Frame)) := Array.replicate ways #[]
  for o in outs do
    let w := o.1.fd.toNat % ways
    buckets := buckets.modify w (·.push o)
  for j in [1:ways] do
    let b := buckets[j]?.getD #[]
    unless b.isEmpty do
      if let some q := P.qs[j - 1]? then
        q.modify (· ++ b)
        if let some w := P.wakes[j - 1]? then w.notify
  for (l, fs) in buckets[0]?.getD #[] do l.push fs

/-- Group a datagram's channel frames by channel, keeping their order. -/
def byChan (fs : List Frame) : List (Nat × List Frame) :=
  fs.foldl (fun acc f =>
    match chanOf f with
    | none => acc
    | some c =>
      match acc.findIdx? (·.1 == c) with
      | some i => acc.modify i fun (k, l) => (k, l ++ [f])
      | none => acc ++ [(c, [f])]) []

/-- Tests only (`COVE_LINK_TEST=1`, `COVE_LINK_TEST_LOSS=N`): drop `N`% of
datagrams sent and duplicate half that again, as a lossy network would. -/
initialize testLoss : Nat ← do
  if (← IO.getEnv "COVE_LINK_TEST") != some "1" then return 0
  return ((← IO.getEnv "COVE_LINK_TEST_LOSS").bind String.toNat?).getD 0

/-! ## UDP on the shim

The daemons' sockets: each call blocks in the calling thread (`cove_udp_*`), so
a datagram costs one system call and no hand-off to an event loop thread, which
under a burst of keystrokes from many sessions was most of a datagram's cost.
(`reach`, a one-off probe with a timeout, stays on `Std.Async.UDP`.) -/

structure USock where
  fd : UInt32

def ipU32 (a : IPv4Addr) : UInt32 :=
  (a.octets[0].toUInt32 <<< 24) ||| (a.octets[1].toUInt32 <<< 16) ||| (a.octets[2].toUInt32 <<< 8) ||| a.octets[3].toUInt32

def USock.bind (a : IPv4Addr) (port : UInt16) : IO USock := return ⟨← udpBindRaw (ipU32 a) port⟩

def USock.send (s : USock) (d : ByteArray) (to : SocketAddress) : IO Unit :=
  match to with
  | .v4 v => udpSendRaw s.fd (ipU32 v.addr) v.port d
  | .v6 _ => throw (IO.userError "mosshi: IPv6 is not supported")

/-- The next datagram (up to `n` bytes) and its sender. -/
def USock.recv (s : USock) (n : Nat) : IO (ByteArray × Option SocketAddress) := do
  let b ← udpRecvRaw s.fd n.toUInt32
  if b.size < 6 then throw (IO.userError "mosshi: short datagram record")
  let ip := IPv4Addr.ofParts b[0]! b[1]! b[2]! b[3]!
  let port := (b[4]!.toUInt16 <<< 8) ||| b[5]!.toUInt16
  return (b.extract 6 b.size, some (.v4 ⟨ip, port⟩))

/-- Tests only (`COVE_LINK_TEST=1`, `COVE_LINK_TEST_CUT=FILE`): while FILE
exists every datagram sent is dropped, as in a network outage (a stopped
process instead answers late, which no outage does). -/
initialize testCut : Option String ← do
  if (← IO.getEnv "COVE_LINK_TEST") != some "1" then return none
  return (← IO.getEnv "COVE_LINK_TEST_CUT")

def sendAll (sock : USock) (to : SocketAddress) (ds : Array ByteArray) : IO Unit := do
  if let some f := testCut then
    if ← System.FilePath.pathExists f then return
  for d in ds do
    if testLoss > 0 && (← IO.rand 0 99) < testLoss then continue
    trace "L.tx0" d.size
    try sock.send d to catch _ => pure ()
    trace "L.tx" d.size
    if testLoss > 0 && (← IO.rand 0 199) < testLoss then try sock.send d to catch _ => pure ()

/-- Wakes a sender loop at once (frames to send) instead of at its next tick. -/
structure Kick where
  sig : Signal

def Kick.new : IO Kick := return { sig := ← Signal.new }
def Kick.wake (k : Kick) : IO Unit := k.sig.notify
/-- Until a wake (or the ticker's) since the last return: one made while the
sender was busy is not lost. -/
def Kick.wait (k : Kick) : IO Unit := k.sig.wait

/-- A ticker that wakes `k` every `ms` (the timers' clock). -/
def Kick.ticker (k : Kick) (ms : UInt32) : IO Unit := do
  let _ ← IO.asTask (prio := .dedicated) do
    repeat
      IO.sleep ms
      k.wake
  pure ()

/-! ## Reading the local ends

A few threads per process (`ways`, a channel to one by its descriptor) each
wait for their channels' sockets at once (`poll`), read every one that is
ready, put the messages on their links under each link's lock once, and send
what is ready after a small read. A burst of keystrokes from many sessions
costs a wake-up per thread and a lock per link, not one per session (which,
with the link's lock between them, was most of a burst's cost: measured). A
pipe wakes a thread when a channel is added. -/

/-- A channel's local end, as the poller holds it. -/
structure Reader where
  fd : UInt32
  /-- Which link (one send per link per round). -/
  link : Nat
  st : Std.Mutex LinkSt
  c : Nat
  loc : Local
  buf : IO.Ref ByteArray
  /-- The link's socket, and its peer (else the link's own `peer`). -/
  sock : USock
  to : Option SocketAddress
  /-- The local end is gone (after its last messages were taken). -/
  onEnd : IO Unit
  /-- Not read while its channel's queue is full: the local end waits (its
  socket's buffer fills, its writes block) instead of its frames being dropped.
  Dropped, a slow link lost most of a burst, retransmissions with it, and the
  stream stalled behind its first hole. -/
  paused : IO.Ref Bool

/-- A channel's queue past half its limit: its reader pauses (the next read,
at most 64 KB, still fits); under a quarter: it reads again. -/
def Chan.full (c : Chan) (rate : Nat) : Bool := c.pending * 2 ≥ queueMax rate
def Chan.roomy (c : Chan) (rate : Nat) : Bool := c.pending * 4 < queueMax rate

structure Poller where
  readers : IO.Ref (Array Reader)
  wakeR : UInt32
  wakeW : UInt32

def Poller.new : IO Poller := do
  let p ← pipeRaw
  return { readers := ← IO.mkRef #[], wakeR := (p >>> 32).toUInt32, wakeW := p.toUInt32 }

def Poller.add (P : Poller) (r : Reader) : IO Unit := do
  P.readers.modify (·.push r)
  try fdWrite P.wakeW (ByteArray.mk #[1]) catch _ => pure ()

/-- A channel's end: its last messages were taken; tell the link, then close.
The descriptor's only closer, after the writer has stopped (the shutdown makes
a write blocked on it fail at once). -/
def Reader.finish (r : Reader) : IO Unit := do
  r.onEnd
  r.loc.stop
  for _ in [0:500] do
    if ← r.loc.stopped.get then break
    IO.sleep 10
  try fdClose r.fd catch _ => pure ()

def le32 (xs : Array UInt32) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity (4 * xs.size)
  for x in xs do
    b := b.push x.toUInt8 |>.push (x >>> 8).toUInt8 |>.push (x >>> 16).toUInt8 |>.push (x >>> 24).toUInt8
  return b

def Poller.run (P : Poller) : IO Unit := do
  repeat
    let all ← P.readers.get
    -- Paused readers whose queue has drained read again.
    let mut rs := #[]
    for r in all do
      if ← r.paused.get then
        let roomy ← r.st.atomically do
          let L ← get
          return (L.find r.c).all (·.roomy L.rate)
        if roomy then r.paused.set false; rs := rs.push r
      else rs := rs.push r
    let ready ← try pollRaw (le32 (#[P.wakeR] ++ rs.map (·.fd))) (if rs.size < all.size then 20 else 0xFFFFFFFF)
      catch _ => IO.sleep 5; continue
    if ready[0]?.getD 0 != 0 then
      let _ ← try fdRead P.wakeR 4096 catch _ => pure ByteArray.empty
    -- Read everything ready first (system calls only, no lock) ...
    let mut got : Array (Reader × Array Frame × Bool) := #[]
    let mut ended : Array UInt32 := #[]
    for h : i in [0:rs.size] do
      if ready[i + 1]?.getD 0 == 0 then continue
      let r := rs[i]'h.upper
      let b ← try fdRead r.fd 65536 catch _ => pure ByteArray.empty
      trace "L.rd" b.size
      if b.isEmpty then
        ended := ended.push r.fd
        let _ ← IO.asTask (prio := .dedicated) r.finish
        continue
      let (msgs, rest) := drain ((← r.buf.get) ++ b)
      r.buf.set rest
      let fs := msgs.foldl (init := #[]) fun acc d => acc ++ (d.frames.filter (chanOf · |>.isSome)).toArray
      got := got.push (r, fs, b.size ≤ 2048)
    unless ended.isEmpty do
      P.readers.modify (·.filter fun r => !ended.contains r.fd)
    -- ... then each link's lock once: all its frames queued, and, after a small
    -- read (a keystroke, its echo, an ack), what is ready sent now, outside the
    -- lock. Bulk waits for the sender's tick, which packs datagrams fuller.
    let mut done : Array Nat := #[]
    for (r0, _, _) in got do
      if done.contains r0.link then continue
      done := done.push r0.link
      let mine := got.filter (·.1.link == r0.link)
      let now ← IO.monoMsNow
      let (to, ds, full) ← r0.st.atomically do
        let mut L ← takeSt
        for (r, fs, _) in mine do
          for f in fs do L := L.update r.c (·.enqueue f L.rate)
        let full := mine.filterMap fun (r, _, _) => if (L.find r.c).any (·.full L.rate) then some r.fd else none
        if mine.any (·.2.2) then
          let (L', ds) := L.turns now
          set L'
          return (r0.to.orElse fun _ => L'.peer, ds, full)
        set L
        return (none, #[], full)
      for (r, _, _) in mine do
        if full.contains r.fd then r.paused.set true
      if let some to := to then sendAll r0.sock to ds

/-- `ways` pollers, each with its own thread; a channel goes to one by its descriptor. -/
structure Pollers where
  ps : Array Poller

def Pollers.new : IO Pollers := do
  let mut ps := #[]
  for _ in [0:ways] do
    let p ← Poller.new
    let _ ← IO.asTask (prio := .dedicated) p.run
    ps := ps.push p
  return { ps }

def Pollers.add (P : Pollers) (r : Reader) : IO Unit := do
  if let some p := P.ps[r.fd.toNat % ways]? then p.add r

/-! ## Authorization (host) -/

structure Allow where
  users : List String
  nodes : List String

/-- The allowlist file: `~/.config/mosshi/allow`, else the name it had before
the rename, `~/.config/cove-link/allow` (an install from then keeps working). -/
def allowPath (home : System.FilePath) : IO System.FilePath := do
  let p := home / ".config" / "mosshi" / "allow"
  if ← p.pathExists then return p
  return home / ".config" / "cove-link" / "allow"

def loadAllow : IO Allow := do
  let home := (← IO.getEnv "HOME").getD "/root"
  let p ← allowPath home
  if ← p.pathExists then
    let mut a : Allow := { users := [], nodes := [] }
    for l in (← IO.FS.readFile p).splitOn "\n" do
      match (l.trimAscii.toString.splitOn " ").filter (· ≠ "") with
      | ["user", u] => a := { a with users := u :: a.users }
      | ["node", n] => a := { a with nodes := n :: a.nodes }
      | _ => pure ()
    return a
  -- No file: this node's own user only.
  let me ← (tailscale #["ip", "-4"]).toBaseIO
  match me with
  | .ok ip =>
    let j ← (tailscale #["whois", "--json", ip.trimAscii.toString]).toBaseIO
    let u := match j with
      | .ok s => ((Json.parse s).toOption.bind fun j => (j.getObjValD "UserProfile").getObjValAs? String "LoginName" |>.toOption)
      | .error _ => none
    return { users := u.toList, nodes := [] }
  | .error _ => return { users := [], nodes := [] }

def authorize (a : Allow) (ip : String) : IO Bool := do
  let some s := (← (tailscale #["whois", "--json", ip]).toBaseIO).toOption | return false
  let some j := (Json.parse s).toOption | return false
  let user := ((j.getObjValD "UserProfile").getObjValAs? String "LoginName").toOption
  let node := ((j.getObjValD "Node").getObjValAs? String "ComputedName").toOption
  let tagged := match (j.getObjValD "Node").getObjVal? "Tags" with | .ok (.arr t) => !t.isEmpty | _ => false
  -- A node by its short name, exactly. (Not by its full name: a prefix test,
  -- `m.`, admitted `m.evil.…`, tools/cove_link_allow_test.sh.)
  return (user.any (a.users.contains ·) && !tagged) || node.any (a.nodes.contains ·)

/-! ## The host daemon -/

/-- The environment an attach passes on to a session it starts. -/
def envKeys : List String := ["TERM", "LANG", "LC_ALL", "LC_CTYPE", "COLORTERM", "COVE", "COVE_PARENT", "KITTY_WINDOW_ID"]

def validSess (s : String) : Bool :=
  0 < s.length && s.length ≤ 64 && s.all fun c => c.isAlphanum || c == '-' || c == '_' || c == '.'

/-- Connect to the session's holder, starting it if the spec says `create`. -/
def openHolder (spec : Json) : IO UInt32 := do
  let some sess := (spec.getObjValAs? String "session").toOption | throw (IO.userError "no session")
  unless validSess sess do throw (IO.userError s!"bad session name {sess}")
  let sock := ((← sessDir sess) / "sock").toString
  if let .ok fd ← (unixConnect sock).toBaseIO then return fd
  unless (spec.getObjValAs? Bool "create").toOption.getD false do throw (IO.userError s!"no session {sess}")
  let home := (← IO.getEnv "HOME").getD "/"
  let shell := (← IO.getEnv "SHELL").getD "/bin/sh"
  let mut cwd := (spec.getObjValAs? String "cwd").toOption.getD ""
  unless cwd != "" && (← System.FilePath.isDir cwd) do cwd := home
  let me ← IO.appPath
  -- `tcp`: a forwarded connection (`mosshi forward`): the holder connects to it.
  let tcp := (spec.getObjValAs? String "tcp").toOption
  let cmd := (spec.getObjValAs? (Array String) "cmd").toOption.getD #[]
  let cmd := match tcp with
    | some t => #["tcp", t]   -- what `ls` shows; the holder connects itself
    | none => if cmd.isEmpty then #[shell, "-l"] else cmd
  let rows := (spec.getObjValAs? Nat "rows").toOption.getD 24
  let cols := (spec.getObjValAs? Nat "cols").toOption.getD 80
  let env := envKeys.filterMap fun k => ((spec.getObjValD "env").getObjValAs? String k).toOption.map (s!"{k}={·}")
  let args := #["hold", sess, "--cwd", cwd, "--size", s!"{rows}x{cols}"] ++ (match tcp with | some t => #["--tcp", t] | none => #[]) ++
    (env.foldl (fun a e => a ++ #["--env", e]) #[]) ++ #["--"] ++ cmd
  -- Detached: the holder outlives this daemon (a restart of it, an upgrade).
  let sdir ← sessDir sess
  IO.FS.createDirAll sdir
  let errTo := if debugLink then (sdir / "holder.err").toString else "/dev/null"
  let _ ← IO.Process.spawn { cmd := "/bin/sh", args := #["-c", s!"nohup \"$0\" \"$@\" </dev/null >/dev/null 2>>'{errTo}' &", me.toString] ++ args,
                             stdin := .null, stdout := .null, stderr := .null, setsid := true }
  for _ in [0:100] do
    IO.sleep 30
    if let .ok fd ← (unixConnect sock).toBaseIO then return fd
  throw (IO.userError s!"session {sess} did not start")

def daemon (bind : String) (port : Nat) (allowAny : Bool) : IO UInt32 := do
  let some a := ip4 bind | IO.eprintln s!"mosshi daemon: bad address {bind}"; return 2
  let sock ← USock.bind a port.toUInt16
  let poller ← Pollers.new
  let wpool ← WritePool.new
  let allow ← loadAllow
  let inc := (← IO.monoNanosNow) / 1000 + (← IO.rand 0 1000000)
  -- A link silent this long is closed (two minutes; tests may set it lower).
  let idleMs ← if (← IO.getEnv "COVE_LINK_TEST") == some "1" then
      pure (((← IO.getEnv "COVE_LINK_TEST_IDLE_MS").bind String.toNat?).getD 120000) else pure 120000
  IO.eprintln s!"mosshi daemon: {bind}:{port}, incarnation {inc}, allow users {allow.users} nodes {allow.nodes}"
  let links ← Std.Mutex.new (({} : Std.HashMap Nat (Std.Mutex LinkSt)))
  let authz ← IO.mkRef (({} : Std.HashMap String (Bool × Nat)))
  let checking ← IO.mkRef (({} : Std.HashSet String))
  let opening ← IO.mkRef (({} : Std.HashSet (Nat × Nat)))
  -- The sender: every link's turns, when woken (frames queued) or every 2 ms.
  let kick ← Kick.new
  kick.ticker 2
  let _ ← IO.asTask (prio := .dedicated) do
    repeat
      trace "L.pass0" 0
      let now ← IO.monoMsNow
      let ls ← links.atomically (return (← get).toList)
      for (lid, m) in ls do
        let (to, ds, idle) ← m.atomically do
          let L ← takeSt
          let L ← L.tick now false
          let (L, ds) := L.turns now
          set L
          -- A silent link with no channels holds nothing (a `reach` probe,
          -- answered, is one): gone after 10 s, not left pinging for two minutes.
          let limit := if L.chans.isEmpty then min idleMs 10000 else idleMs
          return (L.peer, ds, decide (now - L.lastRx > limit))
        if let some to := to then sendAll sock to ds
        if idle then
          -- A link silent for two minutes is gone (its client restarted elsewhere): close its channels.
          let L ← m.atomically get
          for c in L.chans do
            if debugLink then IO.eprintln s!"daemon: link {lid} idle: closing"
            c.loc.stop
          links.atomically (modify (·.erase lid))
          IO.eprintln s!"mosshi daemon: link {lid} idle: dropped ({L.chans.size} channels)"
      trace "L.pass1" 0
      kick.wait
  -- The receiver.
  repeat
    trace "L.rxw" 0
    let (d, from_) ← try sock.recv 2048 catch _ => continue
    trace "L.rx" d.size
    let some from_ := from_ | continue
    let ip := addrIp from_
    let now ← IO.monoMsNow
    -- Authorized?
    let ok ← if allowAny then pure true else do
      match (← authz.get).get? ip with
      | some (v, t) => if now - t < 600000 then pure v else do authz.modify (·.erase ip); pure false
      | none =>
        unless (← checking.get).contains ip do
          checking.modify (·.insert ip)
          let _ ← IO.asTask (prio := .dedicated) do
            let v ← try authorize allow ip catch _ => pure false
            unless v do IO.eprintln s!"mosshi daemon: refused {ip}"
            authz.modify (·.insert ip (v, ← IO.monoMsNow))
            checking.modify (·.erase ip)
        pure false
    unless ok do continue
    let some dg := Wire.unpackB d | continue
    let m ← links.atomically do
      match (← get).get? dg.link with
      | some m => return m
      | none =>
        -- Its own incarnation, new for every link state: a link closed while
        -- silent (a Mac asleep over two minutes) and set up again on its next
        -- datagram has none of its channels, and linkd learns that from the
        -- changed incarnation, as after a daemon restart, and opens them again.
        let linc := (← IO.monoNanosNow) / 1000 + (← IO.rand 0 1000000)
        let m ← Std.Mutex.new ({ id := dg.link, myInc := linc, fillAt := now, lastRx := now } : LinkSt)
        modify (·.insert dg.link m)
        -- The link's one setup (the counterpart of an ssh handshake): logged.
        IO.eprintln s!"mosshi daemon: new link {dg.link} from {ip}"
        return m
    let (opens, outs) ← m.atomically do
      let mut L ← takeSt
      L := { L.counted dg.seq now with peer := some from_ }
      let mut opens := #[]
      let mut chanFs := #[]
      for f in dg.frames do
        match f with
        | .hello _ c =>
          if L.peerInc == 0 then L := { L with peerInc := c }
          else if c != L.peerInc then
            -- A new client incarnation on this link (not the first one heard): its channels are gone.
            if debugLink then IO.eprintln s!"daemon: new client incarnation {c} (was {L.peerInc}): closing {L.chans.size} channels"
            for ch in L.chans do ch.loc.stop
            L := { L with chans := #[], peerInc := c }
          L := { L with ctl := L.ctl.push (.hello L.myInc c) }
        | .opn c spec =>
          match L.find c with
          | some ch =>
            -- Already open: say so (any frame of the channel will do).
            L := { L with ctl := L.ctl.push (.credit c ch.granted) }
          | none => opens := opens.push (c, spec)
        | .cls c _ =>
          if let some ch := L.find c then
            if debugLink then IO.eprintln s!"daemon: cls from the peer for channel {c}"
            ch.loc.stop
            L := { L with chans := L.chans.filter (·.id != c) }
        | _ =>
          if (chanOf f).isSome then chanFs := chanFs.push f else L := L.onLink now f
      let mut outs := #[]
      for (c, fs) in byChan chanFs.toList do
        let (L', o) := deliver L c fs
        L := L'
        if let some o := o then outs := outs.push o
      set L
      return (opens, outs)
    wpool.out outs
    for (c, spec) in opens do
      if (← opening.get).contains (dg.link, c) then continue
      opening.modify (·.insert (dg.link, c))
      let _ ← IO.asTask (prio := .dedicated) do
        let r ← (do
          let some j := (Json.parse (ofUtf8 spec)).toOption | throw (IO.userError "bad spec")
          openHolder j).toBaseIO
        match r with
        | .ok fd =>
          let loc ← Local.new fd
          m.atomically do
            modify fun L => { L with chans := L.chans.push { id := c, loc, crAt := now }, ctl := L.ctl.push (.credit c 0) }
          let _ ← IO.asTask (prio := .dedicated) loc.loop
          -- This channel only (by its descriptor, still open here): after a
          -- client restart the same id may name a new channel.
          let onEnd : IO Unit := m.atomically do
            modify fun L =>
              if L.chans.any (·.loc.fd == fd) then
                { L with chans := L.chans.filter (·.loc.fd != fd), ctl := L.ctl.push (.cls c (utf8 "the session's holder went away")) }
              else L
          let buf ← IO.mkRef ByteArray.empty
          let link := dg.link
          poller.add { fd, link, st := m, c, loc, buf, sock, to := none, onEnd, paused := ← IO.mkRef false }
        | .error e =>
          m.atomically (modify fun L => { L with ctl := L.ctl.push (.cls c (utf8 (toString e))) })
        opening.modify (·.erase (dg.link, c))
  return 0

/-! ## The Mac side: `linkd` -/

def linkSock (host : String) : IO System.FilePath := do
  let home := (← IO.getEnv "HOME").getD "/tmp"
  return (home : System.FilePath) / ".cache" / "cove-link" / "l" / s!"{host}.sock"

def resolveHost (host : String) : IO IPv4Addr := do
  if let some a := ip4 host then return a
  let s ← tailscale #["ip", "-4", host]
  match ip4 s.trimAscii.toString with
  | some a => return a
  | none => throw (IO.userError s!"no tailnet address for {host}")

/-- Whether HOST's daemon answers (and lets this node in) within `ms`: a
`hello` from a fresh socket, again every 300 ms, until a `hello` comes back.
For a caller choosing between the link and another carrier (`cove-remote`). -/
def reach (host : String) (addr : Option String) (port ms : Nat) : IO UInt32 := do
  let ip ← match addr with
    | some a => match ip4 a with | some a => pure a | none => throw (IO.userError s!"bad address {a}")
    | none => resolveHost host
  let to : SocketAddress := .v4 ⟨ip, port.toUInt16⟩
  let sock ← UDP.Socket.mk
  sock.bind (.v4 ⟨IPv4Addr.ofParts 0 0 0 0, 0⟩)
  let lid := (← IO.rand 1 (2 ^ 30)) * (2 ^ 32) + (← IO.rand 0 (2 ^ 30))
  let deadline := (← IO.monoMsNow) + ms
  let mut seq := 0
  while (← IO.monoMsNow) < deadline do
    try sock.send (datagram lid seq [.hello 0 (lid % 1000000007 + 1)]) to |>.block catch _ => pure ()
    seq := seq + 1
    let upto := min deadline ((← IO.monoMsNow) + 300)
    while (← IO.monoMsNow) < upto do
      match ← Udp.recvBy sock upto with
      | some d =>
        if let some dg := Wire.unpackB d then
          if dg.link == lid && dg.frames.any (fun f => match f with | .hello .. => true | _ => false) then
            return 0
      | none => pure ()
  return 1

/-- `linkd`'s lock on its host (see `linkd`), held until the process ends. -/
initialize linkdLock : IO.Ref (Option IO.FS.Handle) ← IO.mkRef none

def linkd (host : String) (addr : Option String) (port : Nat) : IO UInt32 := do
  let ip ← match addr with
    | some a => match ip4 a with | some a => pure a | none => throw (IO.userError s!"bad address {a}")
    | none => resolveHost host
  let to : SocketAddress := .v4 ⟨ip, port.toUInt16⟩
  let path ← linkSock host
  IO.FS.createDirAll path.parent.get!
  -- One linkd per host: an exclusive lock, held for the process's life, says
  -- one is running (or starting). Without it, attaches started together each
  -- found no socket and each started a linkd, which listened in turn on the
  -- same path (40 at once: 3 linkds, the sessions split over 3 links).
  let lockH ← IO.FS.Handle.mk (path.withExtension "lock") .append
  unless ← lockH.tryLock (exclusive := true) do
    IO.eprintln s!"mosshi linkd: {host} already has a link"; return 2
  linkdLock.set (some lockH)   -- kept, so never closed (and unlocked) before exit
  if (← (unixConnect path.toString).toBaseIO) matches .ok _ then
    IO.eprintln s!"mosshi linkd: {host} already has a link"; return 2
  -- Under the lock, a socket file no one answers on is a dead linkd's.
  try IO.FS.removeFile path catch _ => pure ()
  let lfd ← unixListen path.toString
  let me ← getUid
  let sock ← USock.bind (IPv4Addr.ofParts 0 0 0 0) 0
  let poller ← Pollers.new
  let wpool ← WritePool.new
  let lid := (← IO.rand 1 (2 ^ 30)) * (2 ^ 32) + (← IO.rand 0 (2 ^ 30))
  let now0 ← IO.monoMsNow
  let st ← Std.Mutex.new ({ id := lid, myInc := lid % 1000000007 + 1, peer := some to, fillAt := now0, lastRx := now0 } : LinkSt)
  let nextChan ← IO.mkRef 1
  let lastUse ← IO.mkRef now0
  -- The sender, when woken (frames queued) or every 2 ms.
  let kick ← Kick.new
  kick.ticker 2
  let _ ← IO.asTask (prio := .dedicated) do
    repeat
      trace "L.pass0" 0
      let now ← IO.monoMsNow
      let ds ← st.atomically do
        let L ← takeSt
        let L ← L.tick now true
        let (L, ds) := L.turns now
        set L
        return ds
      sendAll sock to ds
      trace "L.pass1" 0
      kick.wait
  -- The receiver.
  let lastHeard ← IO.mkRef (0 : Nat)
  let _ ← IO.asTask (prio := .dedicated) do
    repeat
      trace "L.rxw" 0
      let (d, from_) ← try sock.recv 2048 catch _ => continue
      trace "L.rx" d.size
      -- Only the host answers.
      unless from_.map addrIp == some (addrIp to) do continue
      let some dg := Wire.unpackB d | continue
      if dg.link != lid then continue
      let now ← IO.monoMsNow
      -- After a silence (pings go every 250 ms): when the path came back, in
      -- wall-clock time, to set against when the sessions echo again.
      let heard ← lastHeard.modifyGet fun t => (t, now)
      if heard != 0 && now - heard ≥ 1000 then
        IO.eprintln s!"mosshi linkd: heard from the host again after {now - heard} ms, at epoch ms {← epochMs}"
      let outs ← st.atomically do
        let mut L ← takeSt
        L := L.counted dg.seq now
        let mut chanFs := #[]
        for f in dg.frames do
          match f with
          | .hello di _ =>
            if di != L.peerInc then
              if L.peerInc != 0 then
                -- The host daemon restarted: open every channel again; the streams resume from their acks.
                let mut cs := #[]
                for c in L.chans do
                  cs := cs.push { c with heard := false, opnAt := 0, cr := { win := credWin }, base := ← c.loc.written.get,
                                         granted := 0, recvd := 0, crAt := now }
                L := { L with chans := cs }
              L := { L with peerInc := di }
          | .cls c why =>
            if let some ch := L.find c then
              ch.loc.push [.cls 0 why]
              L := L.update c fun x => { x with heard := true }
          | .credit c n =>
            L := L.update c (fun x => { x with heard := true })
            L := L.onLink now (.credit c n)
          | _ => if (chanOf f).isSome then chanFs := chanFs.push f else L := L.onLink now f
        let mut outs := #[]
        for (c, fs) in byChan chanFs.toList do
          let (L', o) := deliver L c fs
          L := L'
          if let some o := o then outs := outs.push o
        set L
        return outs
      wpool.out outs
  -- Attaches: each connection is a channel, opened by its first frame (`opn`).
  let _ ← IO.asTask (prio := .dedicated) do
    repeat
      let (fd, uid) ← try unixAccept lfd catch _ => break
      if uid != me then fdClose fd; continue
      lastUse.set (← IO.monoMsNow)
      let c ← nextChan.modifyGet fun n => (n, n + 1)
      let _ ← IO.asTask (prio := .dedicated) do
        -- The first message carries `opn`.
        let mut buf := ByteArray.empty
        let mut spec : Option (List UInt8) := none
        let mut early : Array Frame := #[]
        while spec.isNone do
          let b ← try fdRead fd 65536 catch _ => pure ByteArray.empty
          if b.isEmpty then break
          let (msgs, rest) := drain (buf ++ b)
          buf := rest
          for d in msgs do
            for f in d.frames do
              match f with
              | .opn _ s => spec := some s
              | _ => early := early.push f
        match spec with
        | none => fdClose fd
        | some s =>
          let loc ← Local.new fd
          let now ← IO.monoMsNow
          st.atomically do
            let mut ch : Chan := { id := c, loc, spec := s, heard := false, crAt := now }
            for f in early do ch := ch.enqueue f
            modify fun L => { L with chans := L.chans.push ch }
          let _ ← IO.asTask (prio := .dedicated) loc.loop
          -- Leftover bytes after the `opn` message: whole messages now, a partial
          -- one carried into the reader (dropping it would put every later message out of step).
          let (msgs, rest) := drain buf
          st.atomically do
            for d in msgs do
              for f in d.frames do
                if (chanOf f).isSome then modify fun L => L.update c (·.enqueue f L.rate)
          let onEnd : IO Unit := do
            lastUse.set (← IO.monoMsNow)
            st.atomically do
              modify fun L => { L with chans := L.chans.filter (·.id != c), ctl := L.ctl.push (.cls c (utf8 "detached")) }
          let bufR ← IO.mkRef rest
          poller.add { fd, link := 0, st, c, loc, buf := bufR, sock, to := some to, onEnd, paused := ← IO.mkRef false }
  -- Stay while anything is attached, and a minute after.
  repeat
    IO.sleep 1000
    let n ← st.atomically (return (← get).chans.size)
    if n > 0 then lastUse.set (← IO.monoMsNow)
    if (← IO.monoMsNow) - (← lastUse.get) > 60000 then break
  -- Let the last `cls` go out.
  IO.sleep 300
  try IO.FS.removeFile path catch _ => pure ()
  fdClose lfd
  return 0

/-! ## `attach --host` -/

/-- Connect to the host's link daemon, starting `linkd` if it is not running. -/
def connectLinkd (host : String) (addr : Option String) (port : Nat) : IO UInt32 := do
  let path ← linkSock host
  if let .ok fd ← (unixConnect path.toString).toBaseIO then return fd
  let me ← IO.appPath
  let log := (path.parent.get! / s!"{host}.log").toString
  IO.FS.createDirAll path.parent.get!
  let args := #["linkd", host, "--port", toString port] ++ (match addr with | some a => #["--addr", a] | none => #[])
  let _ ← IO.Process.spawn { cmd := "/bin/sh", args := #["-c", s!"nohup \"$0\" \"$@\" </dev/null >>'{log}' 2>&1 &", me.toString] ++ args,
                             stdin := .null, stdout := .null, stderr := .null, setsid := true }
  for _ in [0:100] do
    IO.sleep 30
    if let .ok fd ← (unixConnect path.toString).toBaseIO then return fd
  throw (IO.userError s!"cannot start the link to {host} (log: {log})")

def attachRemote (host : String) (addr : Option String) (port : Nat) (sess cwd : String) (create : Bool)
    (cmd : Array String) (predict : String := "auto") : IO UInt32 := do
  let (rows, cols) ← match ← (termSize 1).toBaseIO with | .ok rc => pure rc | .error _ => pure (24, 80)
  let mut env : List (String × Json) := []
  for k in envKeys do
    if let some v := (← IO.getEnv k) then env := (k, toJson v) :: env
  let spec := Json.mkObj [("session", toJson sess), ("cwd", toJson cwd), ("cmd", toJson cmd), ("rows", toJson rows.toNat),
    ("cols", toJson cols.toNat), ("create", toJson create), ("env", Json.mkObj env)]
  -- Keep trying for a day: the link reconnects through sleeps and network changes.
  attachWith sess (connectLinkd host addr port) [.opn 0 (utf8 spec.compress)] (persistMs := 86400000) (predict := predict)

/-! ## Forwarded connections (L4: `mochi land --remote` over the link)

`mosshi forward` listens on a local TCP port; each connection to it is a
session on the host (`tcp` in its spec) whose holder connects to that address
there. The connection's bytes go both ways on the session's reliable streams,
so a request survives the network dropping and coming back, as a terminal
does. -/

/-- `mosshi forward --host H --listen PORT --to ADDR:PORT`. -/
def forward (host : String) (addr : Option String) (port : Nat) (lport : Nat) (target : String) : IO UInt32 := do
  let some _ := parseHostPort target | IO.eprintln s!"mosshi forward: bad address {target}"; return 2
  let srv ← TCP.Socket.Server.mk
  srv.bind (.v4 ⟨(ip4 "127.0.0.1").get!, lport.toUInt16⟩)
  srv.listen 64
  repeat
    let c ← (srv.accept).block
    let _ ← IO.asTask (prio := .dedicated) do
      let sess := s!"fwd-{(← IO.monoNanosNow) % 1000000000000}-{← IO.rand 0 999999}"
      let spec := fun (create : Bool) => Json.mkObj [("session", toJson sess), ("create", toJson create), ("tcp", toJson target)]
      let rd : IO ByteArray := do
        match ← (c.recv? 65536).block with
        | some b => pure b
        | none => pure .empty
      let wr : ByteArray → IO Unit := fun b => (c.send b).block
      let code ← attachWith sess (connectLinkd host addr port) [.opn 0 (utf8 (spec true).compress)] (persistMs := 600000)
        (pipe := true) (again := some [.opn 0 (utf8 (spec false).compress)]) (rd := rd) (wr := wr)
      if code != 0 then IO.eprintln s!"mosshi forward: {sess} ended ({code})"
      try (c.shutdown).block catch _ => pure ()
  return 0

end CoveLink.Link
