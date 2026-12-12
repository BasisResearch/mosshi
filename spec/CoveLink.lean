import Mochi.Link.Adapter
import CoveLink.Rpc
import CoveLink.Udp
import CoveLink.Hold
import CoveLink.TestRelay
import CoveLink.Link
import Lean.Data.Json
import Std.Time

/-!
# `mosshi`: the I/O shell (L2: the Claude Code adapter)

L2 ships the agent layer over today's carrier (ssh and `cove-remote`); the
link daemon, `hold` and `attach` come in L3. Subcommands:

* `mosshi hook <Event>`: a Claude Code hook. Reads the hook's JSON on
  stdin and appends a typed event `{session, seq, harness, kind, at, payload}`
  to `$COVE/link/events/<session>.jsonl`. For `UserPromptSubmit` it is the
  commit point of the typed send (`Adapter.hook`): it may answer
  `{"decision":"block",...}`.
* `mosshi send <session> <text> [--id N]`: record a typed send as
  `injected` (`Adapter.deliver`) and print `<id> new` or `<id> known`. The
  caller then types the text into the pty. If the session's probe says the
  typed path is off, it records nothing and prints `<id> pty <reason>`: the
  caller types the text and reports it `typed`, not `submitted`.
* `mosshi probe <session>`: `typed`, or `pty <reason>`.
* `mosshi status <session> <id>`: print the message's status.
* `mosshi fail <session> <id>`: give up on one message (`injected` becomes
  `failed`; `Adapter.fail`) and print its status, which is final.
* `mosshi expire <session> <seconds>`: mark `injected` messages older than
  that `failed` (`Adapter.expire`) and print the ids that changed.

`$COVE` is `$KITTY_COVE_DIR`, else `/tmp/cove`. The session is the argument,
else `$COVE_SESSION`, else the hook's `session_id`.

Every change to a table happens under the table's `flock`, and the table is
written durably (temporary file, `fsync`, `rename`, `fsync` of the
directory) before anything is answered: a hook's `allow` is only printed once
`submitted` is on disk. The pure functions are in `Mochi.Link.Adapter`, with
lemmas that each is the corresponding step of the model in `Spec` §3.
-/

open Lean Mochi.Link Mochi.Link.Adapter

namespace CoveLink

@[extern "mochi_lock_path"] opaque lockPath (p : @& String) (block : UInt8) : IO UInt32
@[extern "mochi_unlock_fd"] opaque unlockFd (fd : UInt32) : IO Unit
@[extern "mochi_write_path"] opaque writePath (p : @& String) (b : @& ByteArray) (how : UInt8) : IO UInt32
@[extern "mochi_fsync_path"] opaque fsyncPath (p : @& String) : IO Bool

def coveDir : IO System.FilePath := do
  match ← IO.getEnv "KITTY_COVE_DIR" with
  | some d => if d.isEmpty then return "/tmp/cove" else return d
  | none => return "/tmp/cove"

def nowSec : IO Nat := return (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.toInt.toNat / 1000

/-- A session name becomes a file name: only `[A-Za-z0-9._-]`, never `..`. -/
def safeName (s : String) : Option String :=
  if s.isEmpty || s == "." || s == ".." || s.length > 128 then none
  else if s.all (fun c => c.isAlphanum || c == '-' || c == '_' || c == '.') then some s else none

/-- Run `act` holding the lock on `p`. -/
def withLock {β} (p : System.FilePath) (act : IO β) : IO β := do
  if let some dir := p.parent then IO.FS.createDirAll dir
  let fd ← lockPath p.toString 1
  if fd == 0xFFFFFFFF || fd == 0xFFFFFFFE then throw (IO.userError s!"cannot lock {p}")
  try act finally unlockFd fd

/-- Replace `p` durably: write a temporary file, fsync it, rename, fsync the directory. -/
def writeDurable (p : System.FilePath) (b : ByteArray) : IO Unit := do
  let tmp := p.toString ++ ".tmp"
  let e ← writePath tmp b 2
  if e != 0 then throw (IO.userError s!"cannot write {tmp} (errno {e})")
  unless ← fsyncPath tmp do throw (IO.userError s!"cannot fsync {tmp}")
  IO.FS.rename tmp p
  let dir := (p.parent.getD ".").toString
  unless ← fsyncPath dir do throw (IO.userError s!"cannot fsync {dir}")

/-- Append one line (the lock is held by the caller). -/
def appendLine (p : System.FilePath) (line : String) : IO Unit := do
  let e ← writePath p.toString (line ++ "\n").toUTF8 3
  if e != 0 then throw (IO.userError s!"cannot append to {p} (errno {e})")

/-! ## The table on disk -/

def stName : St → String
  | .queued => "queued" | .injected => "injected" | .submitted => "submitted" | .failed => "failed"

def stOf : String → Option St
  | "queued" => some .queued | "injected" => some .injected
  | "submitted" => some .submitted | "failed" => some .failed | _ => none

def msgJson (m : Msg) : Json :=
  Json.mkObj [("id", toJson m.id), ("st", toJson (stName m.st)), ("text", toJson m.text),
    ("since", toJson m.since), ("inBox", toJson m.inBox)]

def msgOf (j : Json) : Except String Msg := do
  let st ← (stOf (← j.getObjValAs? String "st")).elim (.error "bad status") .ok
  return { id := ← j.getObjValAs? Nat "id", st, text := ← j.getObjValAs? String "text",
           since := ← j.getObjValAs? Nat "since", inBox := ← j.getObjValAs? Bool "inBox" }

structure Paths where
  table : System.FilePath
  lock : System.FilePath
  events : System.FilePath

def paths (sess : String) : IO Paths := do
  let d ← coveDir
  return { table := d / "link" / "msgs" / (sess ++ ".json"), lock := d / "link" / "msgs" / (sess ++ ".lock"),
           events := d / "link" / "events" / (sess ++ ".jsonl") }

/-- Read the table. A missing file is empty; a corrupt one is an error (never silently reset). -/
def readTable (p : System.FilePath) : IO Table := do
  unless ← p.pathExists do return []
  let s ← IO.FS.readFile p
  match Json.parse s >>= fun j => j.getArr? >>= fun a => a.toList.mapM msgOf with
  | .ok t => return t
  | .error e => throw (IO.userError s!"corrupt message table {p}: {e}")

def writeTable (p : System.FilePath) (t : Table) : IO Unit :=
  writeDurable p (Json.compress (Json.arr (t.map msgJson).toArray) ++ "\n").toUTF8

/-- Prompts are compared without surrounding whitespace (the pty may add a newline). -/
def norm (s : String) : String := s.trimAscii.toString

/-! ## The JSON mapping: tolerant by design (`docs/link-protocol.md` §4)

Nothing a harness sends is fatal. An event this version doesn't know is kind
`unknown` with its raw name; the payload is always kept whole; input that
isn't JSON is kept as a string. Only the proved core blocks a prompt. -/

/-- The typed kind of a Claude Code hook event, or `none` if this version doesn't know it. -/
def kindOf : String → Option String
  | "SessionStart" => some "session/started"
  | "SessionEnd" => some "session/ended"
  | "UserPromptSubmit" => some "turn/started"
  | "Stop" => some "turn/completed"
  | "StopFailure" => some "turn/failed"
  | "SubagentStop" => some "subagent/completed"
  | "Notification" => some "waiting"
  | "PermissionRequest" => some "permission/asked"
  | "PreCompact" => some "compaction/started"
  | "PostCompact" => some "compaction/completed"
  | "PreToolUse" => some "tool/started"
  | "PostToolUse" => some "tool/completed"
  | _ => none

def countLines (p : System.FilePath) : IO Nat := do
  unless ← p.pathExists do return 0
  return ((← IO.FS.readFile p).splitOn "\n").filter (· ≠ "") |>.length

/-- Append a typed event (the caller holds the session's lock). -/
def emit (ps : Paths) (sess kind : String) (fields : List (String × Json)) (harness := "claude") : IO Unit := do
  if let some dir := ps.events.parent then IO.FS.createDirAll dir
  let seq ← countLines ps.events
  let base : List (String × Json) := [("session", toJson sess), ("seq", toJson seq),
    ("harness", toJson harness), ("kind", toJson kind), ("at", toJson (← nowSec))]
  appendLine ps.events (Json.compress (Json.mkObj (base ++ fields)))

/-! ## The probe: which path a session is on

`$COVE/link/probe/<session>.json` says whether the session's typed path works:
`{harness, version, typed, reason, at}`. The `SessionStart` hook writes it
(the hooks are installed and firing, so the typed path is on). A hook that
finds the shape it needs missing turns it off and says why
(`adapter/degraded`). `send` uses the typed path only when the probe says so;
otherwise the caller types into the pty and the send's status is `typed`,
not `submitted`. -/

def probePath (sess : String) : IO System.FilePath := return (← coveDir) / "link" / "probe" / (sess ++ ".json")

def harnessVersion (harness := "claude") : IO String := do
  try
    let o ← IO.Process.output { cmd := harness, args := #["--version"] }
    return if o.exitCode == 0 then o.stdout.trimAscii.toString else "unknown"
  catch _ => return "unknown"

def writeProbe (sess version : String) (typed : Bool) (reason : String) (harness := "claude") : IO Unit := do
  let p ← probePath sess
  if let some dir := p.parent then IO.FS.createDirAll dir
  writeDurable p (Json.compress (Json.mkObj [("harness", toJson harness), ("version", toJson version),
    ("typed", toJson typed), ("reason", toJson reason), ("at", toJson (← nowSec))]) ++ "\n").toUTF8

/-- `(typed, reason)`: the typed path is on only with a probe that says so. -/
def readProbe (sess : String) : IO (Bool × String) := do
  let p ← probePath sess
  unless ← p.pathExists do return (false, "no probe: the session's mosshi hooks have not fired")
  match Json.parse (← IO.FS.readFile p) with
  | .ok j =>
    let typed := (j.getObjValAs? Bool "typed").toOption.getD false
    return (typed, (j.getObjValAs? String "reason").toOption.getD "")
  | .error _ => return (false, "unreadable probe")

def degrade (ps : Paths) (sess version reason : String) (harness := "claude") : IO Unit := do
  writeProbe sess version false reason harness
  emit ps sess "adapter/degraded" [("version", toJson version), ("reason", toJson reason)] harness

/-! ## Subcommands -/

def die {β} (msg : String) : IO β := do
  IO.eprintln s!"mosshi: {msg}"; IO.Process.exit 2

def needSess (s : Option String) : IO String := do
  match s.bind safeName with
  | some s => return s
  | none => die "no valid session (argument, $COVE_SESSION or the hook's session_id)"

def cmdStatus (sess : String) (id : Nat) : IO Unit := do
  let ps ← paths sess
  let t ← withLock ps.lock (readTable ps.table)
  IO.println ((status t id).elim "unknown" stName)

def cmdFail (sess : String) (id : Nat) : IO Unit := do
  let ps ← paths sess
  let st ← withLock ps.lock do
    let t ← readTable ps.table
    let t' := fail t id
    if t' != t then writeTable ps.table t'
    return status t' id
  IO.println (st.elim "unknown" stName)

def cmdExpire (sess : String) (limit : Nat) : IO Unit := do
  let ps ← paths sess
  let now ← nowSec
  let changed ← withLock ps.lock do
    let t ← readTable ps.table
    let t' := expire t now limit
    let changed := (t.zip t').filterMap fun (a, b) => if a.st != b.st then some a.id else none
    unless changed.isEmpty do writeTable ps.table t'
    return changed
  for id in changed do IO.println id

def hookBody (event input : String) (sess : String) (ps : Paths) (harness := "claude") : IO Verdict := withLock ps.lock do
  let (j, parsed) := match Json.parse input with
    | .ok j => (j, true)
    | .error _ => (Json.str input, false)
  let raw : List (String × Json) := [("event", toJson event), ("payload", j)] ++
    (if parsed then [] else [("parse", toJson "failed")])
  let kind := (kindOf event).getD "unknown"
  if event == "SessionStart" then
    writeProbe sess (← harnessVersion harness) true "" harness
  if event != "UserPromptSubmit" then
    emit ps sess kind raw harness
    return .allow none
  match j.getObjValAs? String "prompt" with
  | .error _ =>
    -- This version's hook doesn't carry the prompt: the typed path can't commit.
    -- Say so and let the prompt through; sends go by the pty from now on.
    degrade ps sess (← harnessVersion harness) "UserPromptSubmit payload has no string field prompt" harness
    emit ps sess kind raw harness
    return .allow none
  | .ok p =>
    let t ← readTable ps.table
    let (t', v) := hook t (norm p)
    if t' != t then writeTable ps.table t'
    let extra : List (String × Json) := match v with
      | .allow (some id) => [("msg_id", toJson id), ("send", toJson "submitted")]
      | .block id => [("msg_id", toJson id), ("send", toJson "blocked")]
      | .allow none => []
    emit ps sess kind (raw ++ extra) harness
    return v

def cmdHook (event : String) (harness := "claude") : IO Unit := do
  let input ← (try (← IO.getStdin).readToEnd catch _ => pure "")
  let envSess ← IO.getEnv "COVE_SESSION"
  let jsess := match Json.parse input with
    | .ok j => (j.getObjValAs? String "session_id").toOption
    | .error _ => none
  let sess := (envSess.filter (· ≠ "")).orElse fun _ => jsess
  -- A hook must never break the harness: with no usable session, record nothing and allow.
  let some sess := sess.bind safeName | return
  let ps ← paths sess
  let verdict ← try hookBody event input sess ps harness catch e => do
    -- Never fatal: record why (best effort, without the lock) and allow.
    try degrade ps sess "unknown" s!"hook {event} failed: {e}" harness catch _ => pure ()
    pure (.allow none)
  match verdict with
  | .block id =>
    IO.println (Json.compress (Json.mkObj [("decision", toJson "block"),
      ("reason", toJson s!"cove: message {id} was already reported as not sent; it was not resubmitted")]))
  | .allow _ => pure ()

def cmdProbe (sess : String) : IO Unit := do
  let (typed, reason) ← readProbe sess
  IO.println (if typed then "typed" else s!"pty {reason}")

/-! ## Codex (L6): the app-server path (`docs/link-protocol.md` §4)

The session's thread lives in the Codex daemon of its `CODEX_HOME`;
`mosshi codex start` creates it and records `{thread, home}` in
`$COVE/link/codex/<session>.json`, and the terminal runs `codex resume
<thread>`. A send records `injected` (`deliver`), then `turn/start` with
`clientUserMessageId = cove:<session>:<id>`; the reply commits it (`commit`).
A retry, or a call that broke, reads the thread's history for that id first,
so a message is never started twice, and is `failed` only once the history
says it never arrived. -/

structure CodexSess where
  thread : String
  home : Option String

def codexPath (sess : String) : IO System.FilePath := return (← coveDir) / "link" / "codex" / (sess ++ ".json")

def readCodex (sess : String) : IO (Option CodexSess) := do
  let p ← codexPath sess
  unless ← p.pathExists do return none
  match Json.parse (← IO.FS.readFile p) with
  | .ok j =>
    match j.getObjValAs? String "thread" with
    | .ok thread => return some { thread, home := (j.getObjValAs? String "home").toOption }
    | .error _ => return none
  | .error _ => return none

def writeCodex (sess : String) (c : CodexSess) : IO Unit := do
  let p ← codexPath sess
  if let some dir := p.parent then IO.FS.createDirAll dir
  writeDurable p (Json.compress (Json.mkObj ([("thread", toJson c.thread)] ++
    (match c.home with | some h => [("home", toJson h)] | none => []))) ++ "\n").toUTF8

def envCodexHome : IO (Option String) := return (← IO.getEnv "CODEX_HOME").filter (· ≠ "")

/-- Connect and initialize; the connection and the app-server's user agent. -/
def openCodex (home : Option String) : IO (Except String (Rpc.Conn × String)) := do
  try
    let c ← Rpc.connect home
    match ← Rpc.handshake c with
    | .ok v => return .ok (c, v)
    | .error e => Rpc.close c; return .error e
  catch e => return .error s!"{e}"

/-- How long after a `turn/start` the history is trusted to show it (seconds):
the one assumption of the Codex path without hooks (`docs/link-protocol.md` §4). -/
def settleSec : Nat := 5

def codexClientId (sess : String) (id : Nat) : String := s!"cove:{sess}:{id}"

/-- Is a user message with this `clientId` in the thread's recent history?
Tolerant of where the field sits: `.item.clientId` (0.174) or `.clientId`. -/
def historyHas (c : Rpc.Conn) (thread cid : String) : IO (Except String Bool) := do
  let r ← Rpc.call c "thread/items/list" (Json.mkObj [("threadId", toJson thread), ("limit", toJson 200),
    ("sortDirection", toJson "desc")])
  let r ← match r with
    | .ok r => pure (.ok r)
    | .error _ => Rpc.call c "thread/items/list" (Json.mkObj [("threadId", toJson thread)])
  match r with
  | .error e => return .error e
  | .ok j =>
    let items := (j.getObjValAs? (Array Json) "data").toOption.getD #[]
    return .ok (items.any fun it =>
      let inner := (it.getObjVal? "item").toOption.getD it
      (inner.getObjValAs? String "clientId").toOption == some cid ||
        (it.getObjValAs? String "clientId").toOption == some cid)

def commitMsg (ps : Paths) (id : Nat) : IO (Option St) := withLock ps.lock do
  let t ← readTable ps.table
  let t' := commit t id
  if t' != t then writeTable ps.table t'
  return status t' id

def failMsg (ps : Paths) (id : Nat) : IO (Option St) := withLock ps.lock do
  let t ← readTable ps.table
  let t' := fail t id
  if t' != t then writeTable ps.table t'
  return status t' id

def cmdCodexStart (sess cwd : String) : IO Unit := do
  let ps ← paths sess
  let home ← envCodexHome
  let pty := fun (why : String) => do
    try withLock ps.lock (degrade ps sess (← harnessVersion "codex") why "codex") catch _ => pure ()
    IO.println s!"pty {why}"
  match ← openCodex home with
  | .error e => pty s!"no Codex app-server: {e}"
  | .ok (c, v) =>
    let r ← Rpc.call c "thread/start" (Json.mkObj [("cwd", toJson cwd)])
    let tid := r.toOption.bind fun j => ((j.getObjVal? "thread").toOption.bind fun t => (t.getObjValAs? String "id").toOption)
    -- A thread has no rollout (so `codex resume` can't find it) until something
    -- is written to it: naming it writes one, and labels it in Codex's picker.
    let named ← match tid with
      | some t => Rpc.call c "thread/name/set" (Json.mkObj [("threadId", toJson t), ("name", toJson s!"cove {sess}")])
      | none => pure (.error "")
    Rpc.close c
    match tid, named with
    | none, _ => pty s!"thread/start: {match r with | .error e => e | .ok j => Json.compress j}"
    | some _, .error e => pty s!"thread/name/set (needed so the thread can be resumed): {e}"
    | some thread, .ok _ =>
      writeCodex sess { thread, home }
      writeProbe sess v true "" "codex"
      withLock ps.lock (emit ps sess "session/started" [("thread", toJson thread), ("version", toJson v)] "codex")
      IO.println s!"thread {thread}"

/-- Delete the thread `codex start` made for this session, and forget it (for
scratch sessions: the contract test). -/
def cmdCodexDelete (sess : String) : IO Unit := do
  let some cs ← readCodex sess | die s!"{sess} has no Codex thread"
  match ← openCodex cs.home with
  | .error e => die s!"no Codex app-server: {e}"
  | .ok (c, _) =>
    let r ← Rpc.call c "thread/delete" (Json.mkObj [("threadId", toJson cs.thread)])
    Rpc.close c
    match r with
    | .ok _ => IO.FS.removeFile (← codexPath sess); IO.println s!"deleted {cs.thread}"
    | .error e => die s!"thread/delete: {e}"

/-- The Codex typed send. Prints `<id> submitted`, `<id> failed`, `<id> unknown <why>`
(left `injected`: a later retry with the same id settles it), or `0 pty <why>`
when the app-server can't be reached (nothing recorded: type it instead). -/
def codexSend (sess text : String) (id? : Option Nat) (cs : CodexSess) : IO Unit := do
  let ps ← paths sess
  let now ← nowSec
  match ← openCodex cs.home with
  | .error e => IO.println s!"{id?.getD 0} pty no Codex app-server: {e}"
  | .ok (c, _) =>
    -- Rejoin the thread (loads it if the TUI isn't running), without its history.
    if let .error e ← Rpc.call c "thread/resume" (Json.mkObj [("threadId", toJson cs.thread), ("excludeTurns", toJson true)]) then
      Rpc.close c; IO.println s!"{id?.getD 0} pty thread/resume: {e}"; return
    let (id, fresh, st, since) ← withLock ps.lock do
      let t ← readTable ps.table
      let id := id?.getD (nextId t)
      let (t', fresh) := deliver t id (norm text) now
      if fresh then writeTable ps.table t'
      return (id, fresh, status t' id, ((t'.find? (·.id == id)).map (·.since)).getD now)
    if st != some .injected then
      Rpc.close c; IO.println s!"{id} {(st.elim "unknown" stName)}"; return
    let cid := codexClientId sess id
    let done := fun (st : Option St) => IO.println s!"{id} {st.elim "unknown" stName}"
    -- A retry of one that may already have arrived: the history decides, once
    -- the settle window has passed since it was recorded (a started message
    -- reaches the history in about 0.3 s, measured on 0.174, idle or mid-tool).
    if !fresh then
      let age := (← nowSec) - since
      if age < settleSec then IO.sleep ((settleSec - age) * 1000).toUInt32
      if let .ok true ← historyHas c cs.thread cid then
        Rpc.close c; done (← commitMsg ps id); return
    let r ← Rpc.call c "turn/start" (Json.mkObj [("threadId", toJson cs.thread),
      ("input", Json.arr #[Json.mkObj [("type", toJson "text"), ("text", toJson text)]]),
      ("clientUserMessageId", toJson cid)])
    Rpc.close c
    match r with
    | .ok _ => done (← commitMsg ps id)
    | .error e =>
      -- Unknown whether it arrived: reconnect, wait, and let the history decide.
      IO.sleep (settleSec * 1000).toUInt32
      match ← openCodex cs.home with
      | .error e2 => IO.println s!"{id} unknown turn/start: {e}; reconnect: {e2}"
      | .ok (c2, _) =>
        let h ← historyHas c2 cs.thread cid
        Rpc.close c2
        match h with
        | .ok true => done (← commitMsg ps id)
        | .ok false => done (← failMsg ps id)
        | .error e2 => IO.println s!"{id} unknown turn/start: {e}; history: {e2}"

/-- The typed kind of an app-server notification or server request, or `none`
to skip it (streaming deltas: one per token). Anything else is `unknown`. -/
def codexKind (method : String) : Option String :=
  if method.endsWith "Delta" || method.endsWith "/delta" || method.endsWith "delta" then none else
  some <| match method with
  | "turn/started" => "turn/started"
  | "turn/completed" => "turn/completed"
  | "thread/status/changed" => "thread/status"
  | "account/rateLimits/updated" => "usage/limits"
  | "thread/tokenUsage/updated" => "usage/tokens"
  | "thread/compacted" => "compaction/completed"
  | "item/started" => "item/started"
  | "item/completed" => "item/completed"
  | "item/commandExecution/requestApproval" | "item/fileChange/requestApproval"
  | "item/permissions/requestApproval" | "applyPatchApproval" | "execCommandApproval" => "permission/asked"
  | "item/tool/requestUserInput" => "waiting"
  | "error" => "turn/failed"
  | "hook/started" => "hook/started"
  | "hook/completed" => "hook/completed"
  | "account/updated" => "account/updated"
  | _ => "unknown"

/-- Follow the session's thread and append its notifications as typed events,
until the daemon goes away. Never answers a server request (the TUI does). -/
def cmdWatch (sess : String) : IO Unit := do
  let ps ← paths sess
  let some cs ← readCodex sess | die s!"{sess} has no Codex thread (mosshi codex start)"
  match ← openCodex cs.home with
  | .error e => die s!"no Codex app-server: {e}"
  | .ok (c, _) =>
    if let .error e ← Rpc.call c "thread/resume" (Json.mkObj [("threadId", toJson cs.thread), ("excludeTurns", toJson true)]) then
      Rpc.close c; die s!"thread/resume: {e}"
    let mine := fun (j : Json) =>
      match (j.getObjVal? "params").toOption.bind fun p => (p.getObjValAs? String "threadId").toOption with
      | some t => t == cs.thread
      | none => true   -- account-level (rate limits): every session on the account
    repeat
      let got ← Rpc.take c fun j => (j.getObjValAs? String "method").isOk
      let evs := got.filter mine |>.filterMap fun j =>
        let m := (j.getObjValAs? String "method").toOption.getD ""
        (codexKind m).map fun k => (k, m, (j.getObjVal? "params").toOption.getD Json.null)
      unless evs.isEmpty do
        withLock ps.lock do
          for (k, m, p) in evs do
            emit ps sess k [("event", toJson m), ("payload", p)] "codex"
      if (← c.closed.get).isSome then break
      IO.sleep 50
    Rpc.close c

/-! ## opencode (L7)

opencode runs as a server per account (`opencode serve` on 127.0.0.1; the
account is `XDG_DATA_HOME`, where opencode keeps its credentials), recorded in
`$COVE/link/opencode/server-<n>.json`. `mosshi opencode start` creates the
session's opencode session there (`POST /session?directory=<cwd>`, titled
`cove <session>`) and records
`{id, url}`; the terminal runs `opencode attach <url> --session <id>`, so the
TUI shows every turn, whoever started it.

The send records `injected`, then `POST /api/session/{id}/prompt` with the
message's own id; the reply (the admission, `admittedSeq`) is the
acknowledgement: `submitted`. The id is a function of the session, the msg id
and when it was recorded, so a retry posts the same id. opencode answers a
repeated id with its first admission (checked on 1.18.18 by the contract
test), and a retry first asks for the message (`GET …/message/{id}`: 200 taken,
404 not). -/

structure OcSess where
  id : String
  url : String
  /-- The session's directory: requests name it (`?directory=`), as the TUI's do. -/
  dir : String

def ocDir : IO System.FilePath := return (← coveDir) / "link" / "opencode"
def ocPath (sess : String) : IO System.FilePath := return (← ocDir) / (sess ++ ".json")

def readOc (sess : String) : IO (Option OcSess) := do
  let p ← ocPath sess
  unless ← p.pathExists do return none
  match Json.parse (← IO.FS.readFile p) with
  | .ok j =>
    match j.getObjValAs? String "id", j.getObjValAs? String "url" with
    | .ok id, .ok url => return some { id, url, dir := (j.getObjValAs? String "dir").toOption.getD "" }
    | _, _ => return none
  | .error _ => return none

def writeOc (sess : String) (o : OcSess) : IO Unit := do
  let p ← ocPath sess
  IO.FS.createDirAll (← ocDir)
  writeDurable p (Json.compress (Json.mkObj [("id", toJson o.id), ("url", toJson o.url), ("dir", toJson o.dir)]) ++ "\n").toUTF8

/-- An HTTP request through `curl`: `(status, body)`, status 0 when the
server can't be reached. A body goes through a private file, not argv. -/
def http (method url : String) (body : Option Json := none) (maxSec : Nat := 30) : IO (Nat × String) := do
  let mut args := #["-s", "-m", toString maxSec, "-X", method, "-w", "\n%{http_code}", url]
  let mut tmp : Option System.FilePath := none
  if let some b := body then
    let dir := (← ocDir) / "req"
    IO.FS.createDirAll dir
    let f := dir / s!"{← IO.monoNanosNow}-{← IO.rand 0 1000000}.json"
    IO.FS.writeFile f (Json.compress b)
    tmp := some f
    args := args ++ #["-H", "content-type: application/json", "--data-binary", s!"@{f}"]
  let o ← try IO.Process.output { cmd := "curl", args } catch _ => pure { exitCode := 1, stdout := "", stderr := "" }
  if let some f := tmp then try IO.FS.removeFile f catch _ => pure ()
  let ls := o.stdout.splitOn "\n"
  return ((ls.getLast?.getD "").trimAscii.toString.toNat?.getD 0, "\n".intercalate ls.dropLast)

/-- Percent-encoding for a query value (all but unreserved ASCII). -/
def pctEncode (v : String) : String :=
  v.toUTF8.foldl (init := "") fun acc b =>
    let c := Char.ofNat b.toNat
    if c.isAlphanum || c == '-' || c == '_' || c == '.' || c == '~' || c == '/' then acc.push c
    else
      let h := String.ofList (Nat.toDigits 16 b.toNat)
      acc ++ "%" ++ (if h.length < 2 then "0" ++ h else h)

def ocAccount : IO String := return ((← IO.getEnv "XDG_DATA_HOME").filter (· ≠ "")).getD "default"

def ocAlive (url : String) : IO Bool := return (← http "GET" (url ++ "/api/session") (maxSec := 3)).1 == 200

/-- The account's server, started if it isn't running (under a lock, so
concurrent starts share one). -/
def ensureOcServer : IO (Except String String) := do
  let acct ← ocAccount
  IO.FS.createDirAll (← ocDir)
  let p := (← ocDir) / s!"server-{hash acct}.json"
  withLock ((← ocDir) / s!"server-{hash acct}.lock") do
    if ← p.pathExists then
      if let .ok j := Json.parse (← IO.FS.readFile p) then
        if let .ok url := j.getObjValAs? String "url" then
          if ← ocAlive url then return .ok url
    for _ in [0:3] do
      let port := 40000 + (← IO.rand 0 9999)
      let url := s!"http://127.0.0.1:{port}"
      let log := (← ocDir) / s!"server-{hash acct}.log"
      let sh := s!"nohup opencode serve --port {port} --hostname 127.0.0.1 >>'{log}' 2>&1 </dev/null &"
      let _ ← IO.Process.spawn { cmd := "/bin/sh", args := #["-c", sh] }
      for _ in [0:60] do
        IO.sleep 250
        if ← ocAlive url then
          writeDurable p (Json.compress (Json.mkObj [("url", toJson url), ("account", toJson acct)]) ++ "\n").toUTF8
          return .ok url
    return .error "opencode serve did not answer"

def b62 (n : Nat) (len : Nat) : String := Id.run do
  let cs := "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz".toList.toArray
  let mut n := n
  let mut out := ""
  for _ in [0:len] do
    out := out.push cs[n % 62]!
    n := n / 62
  return out

/-- The message's id, in opencode's ascending form (`msg_`, 12 hex digits of
time, 14 more): time from when it was recorded, so it sorts after what came
before; the rest from the session and the msg id, so a retry has the same id. -/
def ocMsgId (sess : String) (id since : Nat) : String :=
  let t := ((since * 1000 + id % 1000) * 4096) % (2 ^ 48)
  let hex := String.ofList (Nat.toDigits 16 t)
  let hex := String.ofList (List.replicate (12 - hex.length) '0') ++ hex
  let h1 := (hash s!"{sess}:{id}").toNat
  let h2 := (hash s!"{id}:{sess}:cove").toNat
  s!"msg_{hex}{b62 h1 7}{b62 h2 7}"

/-- Does the session hold this message? `none`: couldn't tell. -/
def ocHas (o : OcSess) (mid : String) : IO (Option Bool) := do
  let (code, _) ← http "GET" s!"{o.url}/session/{o.id}/message/{mid}?directory={pctEncode o.dir}" (maxSec := 10)
  return if code == 200 then some true else if code == 404 then some false else none

def cmdOcStart (sess cwd : String) : IO Unit := do
  let ps ← paths sess
  let v ← harnessVersion "opencode"
  let pty := fun (why : String) => do
    try withLock ps.lock (degrade ps sess v why "opencode") catch _ => pure ()
    IO.println s!"pty {why}"
  match ← ensureOcServer with
  | .error e => pty e
  | .ok url =>
    -- In the project of `cwd` (so `opencode attach --dir cwd` finds it), named for Cove.
    let (code, out) ← http "POST" s!"{url}/session?directory={pctEncode cwd}"
      (some (Json.mkObj [("title", toJson s!"cove {sess}")]))
    let id := (Json.parse out).toOption.bind fun j =>
      ((j.getObjVal? "data").toOption.getD j).getObjValAs? String "id" |>.toOption
    match code, id with
    | 200, some id =>
      writeOc sess { id, url, dir := cwd }
      writeProbe sess v true "" "opencode"
      withLock ps.lock (emit ps sess "session/started" [("opencode", toJson id), ("version", toJson v)] "opencode")
      IO.println s!"session {id} {url}"
    | _, _ => pty s!"POST /api/session: {code} {out.take 200}"

/-- Delete the session `opencode start` made, and forget it (scratch sessions). -/
def cmdOcDelete (sess : String) : IO Unit := do
  let some o ← readOc sess | die s!"{sess} has no opencode session"
  let (code, out) ← http "DELETE" s!"{o.url}/session/{o.id}"
  if code == 200 then IO.FS.removeFile (← ocPath sess); IO.println s!"deleted {o.id}"
  else die s!"DELETE session: {code} {out.take 200}"

/-- The opencode typed send; prints as `codexSend` does. -/
def ocSend (sess text : String) (id? : Option Nat) (o : OcSess) : IO Unit := do
  let ps ← paths sess
  let now ← nowSec
  unless ← ocAlive o.url do
    IO.println s!"{id?.getD 0} pty no opencode server at {o.url}"; return
  let (id, fresh, st, since) ← withLock ps.lock do
    let t ← readTable ps.table
    let id := id?.getD (nextId t)
    let (t', fresh) := deliver t id (norm text) now
    if fresh then writeTable ps.table t'
    return (id, fresh, status t' id, ((t'.find? (·.id == id)).map (·.since)).getD now)
  if st != some .injected then
    IO.println s!"{id} {(st.elim "unknown" stName)}"; return
  let mid := ocMsgId sess id since
  let done := fun (st : Option St) => IO.println s!"{id} {st.elim "unknown" stName}"
  -- A retry: if the session has it, it was taken.
  if !fresh then
    if let some true ← ocHas o mid then done (← commitMsg ps id); return
  -- `prompt_async`: the TUI (1.18) shows these turns; 204 is the admission.
  -- COVE_OPENCODE_MODEL=provider/model picks the model, else the session's.
  let model : List (String × Json) := match (← IO.getEnv "COVE_OPENCODE_MODEL").bind fun m =>
      match m.splitOn "/" with | p :: rest@(_ :: _) => some (p, "/".intercalate rest) | _ => none with
    | some (p, m) => [("model", Json.mkObj [("providerID", toJson p), ("modelID", toJson m)])]
    | none => []
  let (code, out) ← http "POST" s!"{o.url}/session/{o.id}/prompt_async?directory={pctEncode o.dir}"
    (some (Json.mkObj ([("messageID", toJson mid),
      ("parts", Json.arr #[Json.mkObj [("type", toJson "text"), ("text", toJson text)]])] ++ model)))
  if code == 200 || code == 204 then done (← commitMsg ps id); return
  -- Unknown whether it arrived: wait, and let the session decide.
  IO.sleep (settleSec * 1000).toUInt32
  match ← ocHas o mid with
  | some true => done (← commitMsg ps id)
  | some false => done (← failMsg ps id)
  | none => IO.println s!"{id} unknown prompt: {code} {out.take 120}"

/-- The typed kind of an opencode event of the session, or `none` to skip it
(streamed text, the session's metadata). Tool and step parts by their state. -/
def ocKind (j : Json) : Option String :=
  let t := (j.getObjValAs? String "type").toOption.getD ""
  let pr := (j.getObjVal? "properties").toOption.getD Json.null
  let partTy := ((pr.getObjVal? "part").toOption.bind fun p => (p.getObjValAs? String "type").toOption).getD ""
  let toolSt := ((pr.getObjVal? "part").toOption.bind fun p => (p.getObjVal? "state").toOption.bind fun s =>
    (s.getObjValAs? String "status").toOption).getD ""
  match t with
  | "session.status" =>
    match ((pr.getObjVal? "status").toOption.bind fun s => (s.getObjValAs? String "type").toOption) with
    | some "busy" => some "turn/started"
    | some "retry" => some "turn/retrying"
    | _ => none
  | "session.idle" => some "turn/completed"
  | "session.error" => some "turn/failed"
  | "session.compacted" => some "compaction/completed"
  | "permission.asked" | "permission.updated" => some "permission/asked"
  | "permission.replied" => some "permission/answered"
  | "question.asked" => some "waiting"
  | "message.part.updated" =>
    match partTy with
    | "tool" => if toolSt == "running" then some "item/started"
                else if toolSt == "completed" || toolSt == "error" then some "item/completed" else none
    | "step-start" => some "step/started"
    | "step-finish" => some "step/completed"
    | "compaction" => some "compaction/started"
    | _ => none
  | "message.part.delta" | "message.updated" | "session.updated" | "session.diff" | "message.removed"
  | "message.part.removed" => none
  | _ => some "unknown"

/-- Follow the server's events for the session's directory (`GET /event`),
keep the session's, and append typed events, until the server goes away. -/
def ocWatch (sess : String) (o : OcSess) : IO Unit := do
  let ps ← paths sess
  let evUrl := s!"{o.url}/event?directory={pctEncode o.dir}"
  let child ← IO.Process.spawn { cmd := "curl", args := #["-s", "-N", evUrl], stdout := .piped, stderr := .null, stdin := .null }
  repeat
    let line ← child.stdout.getLine
    if line.isEmpty then break
    let line := line.trimAscii.toString
    unless line.startsWith "data:" do continue
    let some j := (Json.parse ((line.drop 5).trimAscii.toString)).toOption | continue
    let pr := (j.getObjVal? "properties").toOption.getD Json.null
    let sid := (pr.getObjValAs? String "sessionID").toOption <|>
      ((pr.getObjVal? "info").toOption.bind fun i => (i.getObjValAs? String "sessionID").toOption)
    unless sid == some o.id do continue
    if let some k := ocKind j then
      withLock ps.lock (emit ps sess k [("event", toJson ((j.getObjValAs? String "type").toOption.getD "")), ("payload", pr)] "opencode")
  let _ ← child.wait

def cmdSend (sess text : String) (id? : Option Nat) : IO Unit := do
  let ps ← paths sess
  if let some cs ← readCodex sess then return ← codexSend sess text id? cs
  if let some o ← readOc sess then return ← ocSend sess text id? o
  let (typed, reason) ← readProbe sess
  unless typed do
    -- The typed path is off: the caller types into the pty, and the status is `typed`.
    IO.println s!"{id?.getD 0} pty {reason}"; return
  let now ← nowSec
  let (id, fresh) ← withLock ps.lock do
    let t ← readTable ps.table
    let id := id?.getD (nextId t)
    let (t', fresh) := deliver t id (norm text) now
    if fresh then writeTable ps.table t'
    return (id, fresh)
  IO.println s!"{id} {if fresh then "new" else "known"}"


def usage : String :=
  "usage: mosshi hook <Event> [--harness codex] | codex start|delete <session> [<cwd>] | opencode start|delete <session> [<cwd>] | watch <session> | probe <session> | send <session> <text> [--id N] | status <session> <id> | fail <session> <id> | expire <session> <seconds> | hold <session> [--cwd D] [--size RxC] [--tcp ADDR:PORT] -- <cmd...> | attach <session> | attach HOST [--session S] [--predict auto|on|off|force] [-- cmd...] | attach --host H [--addr IP] [--port N] [--cwd D] [--create] [--predict auto|on|off|force] <session> [-- cmd...] | daemon [--bind IP] [--port N] | linkd H [--addr IP] [--port N] | allowed <tailnet-ip> | reach --host H [--addr IP] [--port N] [--ms N] | forward --host H [--addr IP] [--port N] --listen PORT --to ADDR:PORT | ls"

end CoveLink

/-- mosshi (the Cove link's user-facing name): a host's `mosshi ADDR[:PORT]` line in
`~/.config/cove-remote/hosts` (`link` is accepted too), as cove-remote reads it. -/
def mosshiAddr (host : String) : IO (Option String × Nat) := do
  let home := (← IO.getEnv "HOME").getD ""
  let txt ← try IO.FS.readFile (System.FilePath.mk home / ".config" / "cove-remote" / "hosts") catch _ => pure ""
  for line in txt.splitOn "\n" do
    match (line.splitOn " ").filter (· != "") |>.map (·.trimAscii.toString) |>.filter (· != "") with
    | h :: k :: v :: _ =>
      if !h.startsWith "#" && h.toLower == host.toLower && (k == "mosshi" || k == "link") then
        match v.splitOn ":" with
        | [a, p] => return (some a, p.toNat?.getD CoveLink.Link.defaultPort)
        | _ => return (some v, CoveLink.Link.defaultPort)
    | _ => pure ()
  return (none, CoveLink.Link.defaultPort)

def mosshiUsage : String :=
  "usage: mosshi attach HOST [--session S] [--predict auto|on|off|force] [-- cmd...]   (a session on HOST over the Cove link; " ++
  "HOST's address from its `mosshi ADDR:PORT` line in ~/.config/cove-remote/hosts, else its name)\n" ++
  "       mosshid [--bind IP] [--port N]   (the host daemon; who may connect: ~/.config/mosshi/allow, else ~/.config/cove-link/allow)"

open CoveLink in
/-- `mosshi attach HOST [--session S] [--predict M] [-- cmd...]`: a session on
HOST over the link, at the address of HOST's `mosshi`/`link` line in
`~/.config/cove-remote/hosts` (else HOST's name); `--session` names the
session (created if it is not there yet), otherwise it is a new one. -/
def userAttach (host : String) (rest : List String) : IO UInt32 := do
  let rec mopts (sess : Option String) (pr : String) : List String → Option (Option String × String × List String)
    | "--session" :: x :: t => mopts (some x) pr t
    | "--predict" :: m :: t => if ["auto", "on", "off", "force"].contains m then mopts sess m t else none
    | [] => some (sess, pr, [])
    | "--" :: cmd => some (sess, pr, cmd)
    | _ => none
  match mopts none "auto" rest with
  | some (sess, pr, cmd) =>
    let (addr, port) ← mosshiAddr host
    let sess := sess.getD s!"mosshi-{host}-{(← IO.monoNanosNow) % 1000000000}"
    let s ← needSess sess
    let cwd := (← IO.currentDir).toString
    let cmd := if cmd.isEmpty then [] else ["/bin/sh", "-c", " ".intercalate cmd]
    return (← CoveLink.Link.attachRemote host addr port s cwd true cmd.toArray pr)
  | none => die mosshiUsage

open CoveLink in
def main (args : List String) : IO UInt32 := do
  CoveLink.Sys.traceRole.set <| match args with
    | "hold" :: s :: _ => s!"hold:{s}"
    | "attach" :: rest => "attach:" ++ (match rest.dropWhile (· != "--create") with | _ :: s :: _ => s | _ => "?")
    | a :: _ => a
    | [] => "?"
  match args with
  | ["hook", ev] => cmdHook ev
  | ["hook", ev, "--harness", h] => cmdHook ev h
  | ["codex", "start", s, cwd] => cmdCodexStart (← needSess s) cwd
  | ["codex", "delete", s] => cmdCodexDelete (← needSess s)
  | ["opencode", "start", s, cwd] => cmdOcStart (← needSess s) cwd
  | ["opencode", "delete", s] => cmdOcDelete (← needSess s)
  | ["watch", s] =>
    let s ← needSess s
    match ← readOc s with
    | some o => ocWatch s o
    | none => cmdWatch s
  | ["probe", s] => cmdProbe (← needSess s)
  | "hold" :: s :: rest =>
    let s ← needSess s
    let rec opts (cwd : String) (r c : UInt16) (env : List (String × String)) :
        List String → Option (String × UInt16 × UInt16 × List (String × String) × List String)
      | "--cwd" :: d :: t => opts d r c env t
      | "--env" :: kv :: t =>
        match kv.splitOn "=" with
        | k :: v => opts cwd r c (env ++ [(k, "=".intercalate v)]) t
        | _ => none
      | "--size" :: z :: t =>
        match z.splitOn "x" with
        | [a, b] => match a.toNat?, b.toNat? with
          | some a, some b => opts cwd a.toUInt16 b.toUInt16 env t
          | _, _ => none
        | _ => none
      | "--" :: cmd => if cmd.isEmpty then none else some (cwd, r, c, env, cmd)
      | _ => none
    let pre := rest.takeWhile (· != "--")
    let tcp := match pre.dropWhile (· != "--tcp") with | _ :: t :: _ => some t | _ => none
    let rest := (match pre.span (· != "--tcp") with | (a, _ :: _ :: b) => a ++ b | (a, _) => a) ++ rest.dropWhile (· != "--")
    match opts "" 24 80 [] rest with
    | some (cwd, r, c, env, cmd) => return (← Hold.hold s cwd r c cmd.toArray env tcp)
    | none => die usage
  | "attach" :: "--host" :: host :: rest =>
    let rec aopts (addr : Option String) (port : Nat) (cwd : String) (create : Bool) (pr : String) :
        List String → Option (Option String × Nat × String × Bool × String × String × List String)
      | "--addr" :: a :: t => aopts (some a) port cwd create pr t
      | "--port" :: p :: t => p.toNat?.bind fun p => aopts addr p cwd create pr t
      | "--cwd" :: d :: t => aopts addr port d create pr t
      | "--create" :: t => aopts addr port cwd true pr t
      | "--predict" :: m :: t => if ["auto", "on", "off", "force"].contains m then aopts addr port cwd create m t else none
      | [s] => some (addr, port, cwd, create, pr, s, [])
      | s :: "--" :: cmd => some (addr, port, cwd, create, pr, s, cmd)
      | _ => none
    match aopts none Link.defaultPort "" false "auto" rest with
    | some (addr, port, cwd, create, pr, s, cmd) =>
      let s ← needSess s
      let here ← IO.currentDir
      let cwd := if cwd == "" then here.toString else cwd
      return (← Link.attachRemote host addr port s cwd create cmd.toArray pr)
    | none => die usage
  -- `mosshi attach HOST [opts]`: a session on HOST. A bare `attach X` is a session
  -- held here when there is one named X (the low-level form), otherwise a host.
  | "attach" :: x :: rest =>
    if x.startsWith "-" then die mosshiUsage
    else if !rest.isEmpty then return (← userAttach x rest)
    else if ← ((← Hold.sessDir x) / "sock").pathExists then return (← Hold.attach (← needSess x))
    else return (← userAttach x [])
  | "mosshi" :: "attach" :: host :: rest =>
    if host.startsWith "-" then die mosshiUsage else return (← userAttach host rest)
  | "mosshi" :: _ => die mosshiUsage
  | "forward" :: rest =>
    let rec fopts (host : Option String) (addr : Option String) (port : Nat) (lp : Option Nat) (to : Option String) :
        List String → Option (String × Option String × Nat × Nat × String)
      | "--host" :: h :: t => fopts (some h) addr port lp to t
      | "--addr" :: a :: t => fopts host (some a) port lp to t
      | "--port" :: p :: t => p.toNat?.bind fun p => fopts host addr p lp to t
      | "--listen" :: p :: t => p.toNat?.bind fun p => fopts host addr port (some p) to t
      | "--to" :: x :: t => fopts host addr port lp (some x) t
      | [] => match host, lp, to with
        | some h, some l, some x => some (h, addr, port, l, x)
        | _, _, _ => none
      | _ => none
    match fopts none none Link.defaultPort none none rest with
    | some (h, a, p, l, x) => return (← Link.forward h a p l x)
    | none => die usage
  | "daemon" :: rest =>
    let rec dopts (bind : Option String) (port : Nat) (any : Bool) : List String → Option (Option String × Nat × Bool)
      | "--bind" :: b :: t => dopts (some b) port any t
      | "--port" :: p :: t => p.toNat?.bind fun p => dopts bind p any t
      | "--allow-any" :: t => dopts bind port true t
      | [] => some (bind, port, any)
      | _ => none
    match dopts none Link.defaultPort false rest with
    | some (bind, port, any) =>
      if any && (← IO.getEnv "COVE_LINK_TEST") != some "1" then
        die "mosshi daemon: --allow-any is for tests only (COVE_LINK_TEST=1)"
      let bind ← match bind with
        | some b => pure b
        | none => do pure (← Link.tailscale #["ip", "-4"]).trimAscii.toString
      return (← Link.daemon bind port any)
    | none => die usage
  | "linkd" :: host :: rest =>
    let rec lopts (addr : Option String) (port : Nat) : List String → Option (Option String × Nat)
      | "--addr" :: a :: t => lopts (some a) port t
      | "--port" :: p :: t => p.toNat?.bind fun p => lopts addr p t
      | [] => some (addr, port)
      | _ => none
    match lopts none Link.defaultPort rest with
    | some (addr, port) => return (← Link.linkd host addr port)
    | none => die usage
  | ["allowed", ip] =>
    -- Would the host daemon admit this peer? (`~/.config/mosshi/allow`, else `~/.config/cove-link/allow`; `tailscale whois`.)
    let ok ← Link.authorize (← Link.loadAllow) ip
    IO.println (if ok then s!"allowed {ip}" else s!"refused {ip}")
    return if ok then 0 else 1
  | "reach" :: "--host" :: host :: rest =>
    let rec ropts (addr : Option String) (port ms : Nat) : List String → Option (Option String × Nat × Nat)
      | "--addr" :: a :: t => ropts (some a) port ms t
      | "--port" :: p :: t => p.toNat?.bind fun p => ropts addr p ms t
      | "--ms" :: m :: t => m.toNat?.bind fun m => ropts addr port m t
      | [] => some (addr, port, ms)
      | _ => none
    match ropts none Link.defaultPort 3000 rest with
    | some (addr, port, ms) => return (← try Link.reach host addr port ms catch _ => pure 1)
    | none => die usage
  | ["ls"] => Hold.ls; return 0
  | ["selftest", "relay", sock, listen, loss] => return (← TestRelay.run sock listen (loss.toNat?.getD 0))
  | ["attach-sock", s, sock] =>
    return (← Hold.attachWith (← needSess s) (Sys.unixConnect sock))
  | "selftest" :: "udp" :: rest =>
    let size := (rest[0]?.bind String.toNat?).getD 200000
    let loss := (rest[1]?.bind String.toNat?).getD 20
    let r ← Udp.run size loss
    IO.println s!"udp selftest: {size} bytes, {loss}% loss (+{loss / 2}% duplicated): {r.detail}; {r.datagrams} datagrams, {r.ms} ms"
    return (if r.ok then 0 else 1)
  | ["send", s, text] => cmdSend (← needSess s) text none
  | ["send", s, text, "--id", n] =>
    match n.toNat? with
    | some n => cmdSend (← needSess s) text (some n)
    | none => die usage
  | ["status", s, n] =>
    match n.toNat? with
    | some n => cmdStatus (← needSess s) n
    | none => die usage
  | ["fail", s, n] =>
    match n.toNat? with
    | some n => cmdFail (← needSess s) n
    | none => die usage
  | ["expire", s, n] =>
    match n.toNat? with
    | some n => cmdExpire (← needSess s) n
    | none => die usage
  | _ => die usage
  return 0
