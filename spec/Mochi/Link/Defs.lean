/-!
# The Cove link: definitions

The model that `Mochi.Link.Spec` states its theorems about; read the
section comments here with `docs/link-protocol.md`. No theorems live here.
-/

namespace Mochi.Link

/-- Reflexive-transitive closure. -/
inductive Star {σ : Type} (r : σ → σ → Prop) : σ → σ → Prop
  | refl (s : σ) : Star r s s
  | step {s t u : σ} : r s t → Star r t u → Star r s u

/-! ## 1. One stream, in time

The sender keeps a retained buffer `[lo, hi)` of what the application wrote
(for terminal output, the replay ring; it is a file in the page cache, so it
survives a crash of the daemon process). Acks do not shrink the buffer: they
say what may be *trimmed* once the buffer is full. A full buffer whose
oldest byte is unacked either blocks the writer (`reliable`: input and
control streams) or, for terminal output (`graced`), drops that byte, but
only when the receiver has been silent for at least `grace`. A client that
keeps acking never loses a byte (`good_no_loss`), and a sleeping laptop
never stalls an agent's program for longer than `grace` (`no_stall`).

Every data frame carries the sender's `lo`, so a receiver that is behind
`lo` learns of the gap from the same frame that carries the next bytes.

Time: `now` is the shared clock. Each frame on the wire has an optional
deadline (`due`). The endpoints' timers (`rtxAt`, `ackAt`) are urgent: time
may not pass them, and frames with a deadline must be delivered first. The
adversary (`D = none`) chooses deadlines freely, drops and duplicates frames,
freezes time (the laptop sleeps, the host hibernates: time passes, nothing
runs, deadlines are missed), and restarts the client or the host daemon.
A *good* period (`D = some d`) has no adversary steps, and every frame sent
in it is delivered within `d`. -/

/-- `reliable`: never drop an unacked byte; a full buffer blocks the writer.
`graced`: a full buffer may drop its oldest unacked byte once the receiver
has been silent for `grace`. -/
inductive Policy | reliable | graced
  deriving DecidableEq, Repr

structure Cfg where
  policy : Policy
  /-- Retained bytes. -/
  cap : Nat
  /-- Receiver silence after which a `graced` stream may drop. -/
  grace : Nat
  /-- Retransmit and keepalive period. -/
  rto : Nat
  deriving DecidableEq, Repr

/-- What the receiving application sees: bytes, or "`n` bytes are gone". -/
inductive Ev (α : Type) | data (a : α) | gap (n : Nat)
  deriving DecidableEq, Repr

/-- `data lo off bs`: bytes from offset `off`, and "nothing before `lo` is
buffered any more". `ack inc n`: receiver incarnation `inc` has every byte
before `n`; also the resume request after a (re)connect. -/
inductive Frame (α : Type)
  | data (lo off : Nat) (bs : List α)
  | ack (inc n : Nat)
  deriving DecidableEq, Repr

structure Pkt (α : Type) where
  f : Frame α
  due : Option Nat
  deriving DecidableEq, Repr

/-- Ghost record of one dropped, unacked byte. -/
structure Drop where
  off : Nat
  /-- When it was dropped. -/
  time : Nat
  /-- How long the receiver had been silent then. -/
  quiet : Nat
  deriving DecidableEq, Repr

structure Tx (α : Type) where
  /-- Ghost: everything the application wrote. The implementation keeps
  `written.drop lo`. -/
  written : List α := []
  lo : Nat := 0
  -- Volatile: reset by a daemon restart.
  acked : Nat := 0
  /-- The receiver incarnation `acked` is from. -/
  peer : Nat := 0
  /-- When an ack last arrived. -/
  heard : Nat := 0
  rtxAt : Nat := 0
  /-- Ghost. -/
  lost : List Drop := []
  deriving Repr

def Tx.hi {α} (t : Tx α) : Nat := t.written.length

structure Rx (α : Type) where
  /-- Incarnation: a restarted client is a new receiver. -/
  inc : Nat := 0
  next : Nat := 0
  out : List (Ev α) := []
  ackAt : Nat := 0
  /-- Ghost: the furthest any earlier incarnation got. -/
  prev : Nat := 0
  deriving Repr

structure Stream (α : Type) where
  cfg : Cfg
  now : Nat := 0
  tx : Tx α := {}
  rx : Rx α := {}
  wire : List (Pkt α) := []
  deriving Repr

def Stream.init {α} (cfg : Cfg) : Stream α := { cfg }

/-- A write, or `none`: the writer blocks. -/
def Tx.write {α} (c : Cfg) (now : Nat) (t : Tx α) (a : α) : Option (Tx α) :=
  if t.hi - t.lo < c.cap then some { t with written := t.written ++ [a] }
  else if t.lo < t.acked then some { t with written := t.written ++ [a], lo := t.lo + 1 }
  else if c.policy = .graced ∧ c.grace ≤ now - t.heard then
    some { t with written := t.written ++ [a], lo := t.lo + 1,
                  lost := t.lost ++ [⟨t.lo, now, now - t.heard⟩] }
  else none

/-- The receiver first skips to `lo` (announcing the gap), then takes the
bytes if they cover `next`; the part before `next` is a duplicate and is
skipped. A frame past `next` is dropped (the implementation reassembles a
burst's datagrams first; see the design doc). -/
def Rx.recvData {α} (r : Rx α) (lo off : Nat) (bs : List α) : Rx α :=
  let r := if r.next < lo then { r with next := lo, out := r.out ++ [Ev.gap (lo - r.next)] } else r
  if off ≤ r.next ∧ r.next < off + bs.length then
    { r with next := off + bs.length, out := r.out ++ (bs.drop (r.next - off)).map Ev.data }
  else r

/-- Acks from an older incarnation than the newest heard are ignored; the
first ack of a newer one replaces `acked`. -/
def Tx.recvAck {α} (now : Nat) (t : Tx α) (inc n : Nat) : Tx α :=
  if n ≤ t.hi ∧ t.peer ≤ inc then
    { t with acked := if t.peer < inc then n else max t.acked n, peer := inc, heard := now }
  else t

def Stream.recv {α} (s : Stream α) : Frame α → Stream α
  | .data lo off bs => { s with rx := s.rx.recvData lo off bs }
  | .ack inc n => { s with tx := s.tx.recvAck s.now inc n }

/-- The retransmission: everything from the last ack, with `lo`. -/
def Tx.resend {α} (t : Tx α) : Frame α :=
  let from_ := max t.lo t.acked
  .data t.lo from_ (t.written.drop from_)

/-- `none`: the adversary picks deadlines. `some d`: a good period. -/
def DueOk (D : Option Nat) (now : Nat) (due : Option Nat) : Prop :=
  match D with
  | none => True
  | some d => due = some (now + d)

def Stream.post {α} (s : Stream α) (f : Frame α) (due : Option Nat) : Stream α :=
  { s with wire := s.wire ++ [⟨f, due⟩] }

/-- Time may pass by `t`: no deadline or timer is passed. -/
def Stream.canWait {α} (s : Stream α) (t : Nat) : Prop :=
  (∀ p ∈ s.wire, ∀ d, p.due = some d → s.now + t ≤ d) ∧
    s.now + t ≤ s.tx.rtxAt ∧ s.now + t ≤ s.rx.ackAt

inductive Step {α} (D : Option Nat) (s : Stream α) : Stream α → Prop
  | write (a : α) (t : Tx α) (h : Tx.write s.cfg s.now s.tx a = some t) :
      Step D s { s with tx := t }
  /-- Send any retained range, any time (eager sending of new bytes). -/
  | send (off len : Nat) (due : Option Nat) (h1 : s.tx.lo ≤ off) (h2 : off + len ≤ s.tx.hi)
      (hd : DueOk D s.now due) :
      Step D s (s.post (.data s.tx.lo off ((s.tx.written.drop off).take len)) due)
  /-- The retransmit timer (also a keepalive). -/
  | fire (due : Option Nat) (hd : DueOk D s.now due) :
      Step D s { s.post s.tx.resend due with tx := { s.tx with rtxAt := s.now + s.cfg.rto } }
  /-- The receiver's ack timer. -/
  | ack (due : Option Nat) (hd : DueOk D s.now due) :
      Step D s { s.post (.ack s.rx.inc s.rx.next) due with rx := { s.rx with ackAt := s.now + s.cfg.rto } }
  | deliver (i : Nat) (h : i < s.wire.length) :
      Step D s { s.recv (s.wire[i]'h).f with wire := s.wire.eraseIdx i }
  | tick (t : Nat) (h : s.canWait t) : Step D s { s with now := s.now + t }
  -- The adversary only:
  | drop (i : Nat) (h : i < s.wire.length) (hD : D = none) :
      Step D s { s with wire := s.wire.eraseIdx i }
  | dup (i : Nat) (h : i < s.wire.length) (hD : D = none) :
      Step D s { s with wire := s.wire ++ [s.wire[i]'h] }
  /-- Sleep or hibernation: time passes and nothing runs. -/
  | freeze (t : Nat) (hD : D = none) : Step D s { s with now := s.now + t }
  /-- Cove (the client) crashes or restarts: a new receiver incarnation. -/
  | clientRestart (hD : D = none) :
      Step D s { s with rx := { inc := s.rx.inc + 1, prev := max s.rx.prev s.rx.next, ackAt := s.now } }
  /-- The host daemon crashes or is upgraded: its volatile state is gone;
  the ring (`written`, `lo`) is in the page cache and survives. -/
  | daemonRestart (hD : D = none) :
      Step D s { s with tx := { s.tx with acked := 0, peer := 0, heard := s.now, rtxAt := s.now } }

def Reachable {α} (s : Stream α) : Prop :=
  0 < s.cfg.cap ∧ 0 < s.cfg.rto ∧ Star (Step none) (Stream.init s.cfg) s

/-- A good period of length-`d` delivery. -/
def Good {α} (d : Nat) : Stream α → Stream α → Prop := Star (Step (some d))

/-- The receiver's view, one entry per offset: `none` for a gapped byte. -/
def expand {α} : List (Ev α) → List (Option α)
  | [] => []
  | .data a :: r => some a :: expand r
  | .gap n :: r => List.replicate n none ++ expand r

/-- Position by position from offset `i`: every byte received is the byte
written there, and every gapped position satisfies `ok`. -/
def Agrees {α} (ok : Nat → Prop) : Nat → List (Option α) → List α → Prop
  | _, [], _ => True
  | i, some a :: r, b :: w => a = b ∧ Agrees ok (i + 1) r w
  | i, none :: r, _ :: w => ok i ∧ Agrees ok (i + 1) r w
  | _, _ :: _, [] => False

/-! ## 2. Many sessions on one link

One UDP socket per link carries every session's streams. Each session has a
credit window (frames the receiver will buffer), granted with its acks; a
session is *ready* when it has data and credit. The link sends one datagram
per turn, round-robin, input and control first. Congestion control (a
link-wide window) only delays turns, so it changes none of these
statements. -/

/-- The first ready session at or after `rr`, cyclically. -/
def pick (n rr : Nat) (ready : Nat → Bool) : Option Nat :=
  ((List.range n).map (fun k => (rr + k) % n)).find? ready

/-- The scheduler's choices over successive turns; `rs` is what is ready at
each turn (chosen by the environment). The pointer moves past the session served. -/
def schedule (n : Nat) : Nat → List (Nat → Bool) → List (Option Nat)
  | _, [] => []
  | rr, r :: rs =>
    match pick n rr r with
    | some j => some j :: schedule n (j + 1) rs
    | none => none :: schedule n rr rs

/-- Per-session credit: frames sent but not yet acked stay within the window. -/
structure Credit where
  win : Nat
  sent : Nat := 0
  acked : Nat := 0
  deriving Repr

inductive CStep (c : Credit) : Credit → Prop
  | send (h : c.sent - c.acked < c.win) : CStep c { c with sent := c.sent + 1 }
  | ack (n : Nat) (h : n ≤ c.sent) : CStep c { c with acked := max c.acked n }

/-! ## 3. Typed send with a submission acknowledgement

The Mac sends `Send id text` on the session's reliable control stream. The
host's adapter types it into the harness (or calls the harness's API). The
commit point is the harness's own submit hook (Claude Code's
`UserPromptSubmit`): under the lock of the adapter's table (a file on disk,
fsynced before the hook answers), the hook marks the message `submitted` and
lets it through, or blocks it if it already timed out as `failed`. So
`failed` is final and true. A host crash loses the harness's input box and
the frames in flight, not the table. -/

inductive St | queued | injected | submitted | failed
  deriving DecidableEq, Repr

abbrev Tbl := List (Nat × St)

def lookup (m : Tbl) (id : Nat) : Option St := (m.find? (·.1 == id)).map (·.2)
def setSt (m : Tbl) (id : Nat) (st : St) : Tbl := (id, st) :: m.filter (·.1 != id)

structure Agent where
  /-- The status the Mac shows. -/
  client : Tbl := []
  /-- `Send` frames in flight (any order, duplicated by retries). -/
  chan : List Nat := []
  /-- The adapter's table (durable). -/
  adapter : Tbl := []
  /-- Typed into the harness, not yet submitted. -/
  box : List Nat := []
  /-- Submissions the harness accepted: its own log. -/
  accepted : List Nat := []
  /-- Submissions the hook blocked (the message had already failed). -/
  blocked : List Nat := []
  deriving Repr

/-- Steps that make progress (the endpoints and the adapter's timeout). -/
inductive ABenign (s : Agent) : Agent → Prop
  | retry (id : Nat) (h : lookup s.client id = some .queued) : ABenign s { s with chan := s.chan ++ [id] }
  | deliver (i : Nat) (h : i < s.chan.length) :
      ABenign s (let id := s.chan[i]'h
        if lookup s.adapter id = none then
          { s with chan := s.chan.eraseIdx i, adapter := setSt s.adapter id .injected, box := s.box ++ [id] }
        else { s with chan := s.chan.eraseIdx i })
  | timeout (id : Nat) (h : lookup s.adapter id = some .injected) :
      ABenign s { s with adapter := setSt s.adapter id .failed }
  | report (id : Nat) (st : St) (h : lookup s.adapter id = some st) :
      ABenign s { s with client := setSt s.client id st }

inductive AStep (s : Agent) : Agent → Prop
  | send (id : Nat) (h : lookup s.client id = none) :
      AStep s { s with client := setSt s.client id .queued, chan := s.chan ++ [id] }
  | benign {s' : Agent} : ABenign s s' → AStep s s'
  | drop (i : Nat) (h : i < s.chan.length) : AStep s { s with chan := s.chan.eraseIdx i }
  /-- The harness submits typed text; the hook decides. -/
  | submit (i : Nat) (h : i < s.box.length) :
      AStep s (let id := s.box[i]'h
        if lookup s.adapter id = some .injected then
          { s with box := s.box.eraseIdx i, adapter := setSt s.adapter id .submitted, accepted := s.accepted ++ [id] }
        else { s with box := s.box.eraseIdx i, blocked := s.blocked ++ [id] })
  /-- The harness loses typed text (today's "message sat unsubmitted or vanished"). -/
  | lose (i : Nat) (h : i < s.box.length) : AStep s { s with box := s.box.eraseIdx i }
  /-- The host crashes or the harness restarts: its input box and the frames
  in flight are gone; the table is on disk. -/
  | crash : AStep s { s with box := [], chan := [] }

def AReachable (s : Agent) : Prop := Star AStep {} s

/-! ## 4. The shared core: idempotent requests

A request carries its idempotency key; the server records the key with the
request's effect, atomically. `mochid`'s landing is the store's instance
(`Remote.land_twice`); the adapter's table is the `Send` instance. -/

structure Idem (K S R : Type) where
  find : S → K → Option R
  run : K → S → S × R

def Idem.handle {K S R} (I : Idem K S R) (k : K) (s : S) : S × R :=
  match I.find s k with
  | some r => (s, r)
  | none => I.run k s

/-- Running a request records its reply under its key. -/
def Idem.Lawful {K S R} (I : Idem K S R) : Prop :=
  ∀ k s, I.find s k = none → I.find (I.run k s).1 k = some (I.run k s).2

/-! ## 5. Session lifecycle

The host's session table is durable. A session keeps its id, its streams
and their offsets for its whole life; each start of its program is a new
`run`, and the output of every run goes on the same stream (Cove shows a
"restarted" marker between runs). An agent session records its
conversation id (Claude Code's `SessionStart`), so a restart resumes the
conversation (`claude --resume`).

* The program exits or is killed (`pkill`) while the host is up: `exited`.
  It restarts when Kiran (or the census) asks: one click in Cove, or
  `cove restart` on the host.
* The host goes down (reboot, power, an AWS stop): every `running` session
  becomes `stopped`. At boot, those with `auto` set restart, resuming the
  conversation; agents are `auto` by default.
* Hibernation (an AWS hibernate, a Mac sleep) keeps processes alive: no
  lifecycle step at all, only `freeze` in section 1.
* A session Kiran starts herself on the host (`cove new` in her own shell)
  is `adopt`ed: it joins the table and appears on the board. An agent
  started inside an existing shell session changes that session's `agent`
  (`SessionStart` with `COVE_SESSION` set), not its id. -/

inductive Life | running | exited | stopped
  deriving DecidableEq, Repr

structure Sess where
  id : Nat
  run : Nat
  life : Life
  auto : Bool
  deriving DecidableEq, Repr

inductive LStep (t : List Sess) : List Sess → Prop
  /-- Cove creates a session, or Kiran starts one on the host (adoption). -/
  | create (id : Nat) (auto : Bool) (h : ∀ x ∈ t, x.id ≠ id) :
      LStep t (t ++ [⟨id, 0, .running, auto⟩])
  | exit (id : Nat) :
      LStep t (t.map fun x => if x.id = id ∧ x.life = .running then { x with life := .exited } else x)
  | restart (id : Nat) :
      LStep t (t.map fun x => if x.id = id ∧ x.life ≠ .running then { x with life := .running, run := x.run + 1 } else x)
  | hostDown :
      LStep t (t.map fun x => if x.life = .running then { x with life := .stopped } else x)
  | boot :
      LStep t (t.map fun x => if x.life = .stopped ∧ x.auto then { x with life := .running, run := x.run + 1 } else x)
  | forget (id : Nat) : LStep t (t.filter fun x => !(x.id = id ∧ x.life ≠ .running))

end Mochi.Link
