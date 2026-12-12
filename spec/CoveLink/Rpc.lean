import Lean.Data.Json
import Std.Sync.Mutex

/-!
# JSON-RPC over a WebSocket over a child's stdio (the Codex app-server)

Codex's app-server daemon speaks JSON-RPC over a WebSocket on a Unix socket;
`codex app-server proxy` relays that socket's bytes over its stdio, so this
module needs no socket of its own: it spawns the proxy and speaks the
WebSocket protocol (RFC 6455, client side) over the pipes.

Everything here is outside the proofs (`docs/link-protocol.md` §4: the JSON
mapping is where tolerance lives). A reader thread fills an inbox; calls wait
on it with a deadline, so a silent daemon is a timeout, never a hang.
-/

namespace CoveLink.Rpc

open Lean

structure Conn where
  child : IO.Process.Child { stdin := .null, stdout := .piped, stderr := .null }
  stdin : IO.FS.Handle
  /-- Text messages received, oldest first. -/
  inbox : IO.Ref (Array Json)
  /-- Set when the connection ended (EOF, close frame, or a framing error). -/
  closed : IO.Ref (Option String)
  nextId : IO.Ref Nat
  writeLock : Std.Mutex Unit

/-- Read exactly `n` bytes, or fail at EOF. -/
partial def readExact (h : IO.FS.Handle) (n : Nat) (acc : ByteArray := .empty) : IO ByteArray := do
  if acc.size ≥ n then return acc
  let b ← h.read (n - acc.size).toUSize
  if b.isEmpty then throw (IO.userError "connection closed")
  readExact h n (acc ++ b)

def beNat (b : ByteArray) : Nat := b.foldl (fun a x => a * 256 + x.toNat) 0

def natBytes (n k : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for i in [0:k] do
    out := out.push (UInt8.ofNat (n / 256 ^ (k - 1 - i) % 256))
  return out

/-- A masked client frame (RFC 6455 §5.2). -/
def frame (op : UInt8) (payload : ByteArray) : IO ByteArray := do
  let n := payload.size
  let mut h := ByteArray.empty.push (0x80 ||| op)
  if n < 126 then h := h.push (0x80 ||| UInt8.ofNat n)
  else if n < 65536 then h := (h.push (0x80 ||| 126)) ++ natBytes n 2
  else h := (h.push (0x80 ||| 127)) ++ natBytes n 8
  let mask ← (List.range 4).toArray.mapM fun _ => return UInt8.ofNat (← IO.rand 0 255)
  h := h ++ ⟨mask⟩
  let mut body := ByteArray.emptyWithCapacity n
  for i in [0:n] do
    body := body.push (payload.get! i ^^^ mask[i % 4]!)
  return h ++ body

def sendFrame (c : Conn) (op : UInt8) (payload : ByteArray) : IO Unit := do
  let f ← frame op payload
  c.writeLock.atomically do
    c.stdin.write f
    c.stdin.flush

/-- The reader: frames into the inbox until the connection ends. -/
partial def readLoop (c : Conn) (out : IO.FS.Handle) (frag : ByteArray := .empty) : IO Unit := do
  let h ← readExact out 2
  let fin := h.get! 0 &&& 0x80 != 0
  let op := h.get! 0 &&& 0x0f
  let len7 := (h.get! 1 &&& 0x7f).toNat
  let n ← if len7 == 126 then beNat <$> readExact out 2
    else if len7 == 127 then beNat <$> readExact out 8 else pure len7
  let masked := h.get! 1 &&& 0x80 != 0
  let mask ← if masked then readExact out 4 else pure .empty
  let raw ← readExact out n
  let data := if masked then ⟨(Array.range n).map fun i => raw.get! i ^^^ mask.get! (i % 4)⟩ else raw
  match op with
  | 0x8 => c.closed.set (some "the daemon closed the connection")
  | 0x9 => sendFrame c 0xA data; readLoop c out frag
  | 0xA => readLoop c out frag
  | 0x1 | 0x0 =>
    let msg := frag ++ data
    if fin then
      match String.fromUTF8? msg >>= fun s => (Json.parse s).toOption with
      | some j => c.inbox.modify (·.push j)
      | none => pure ()   -- tolerated: an unparseable message is dropped, never fatal
      readLoop c out
    else readLoop c out msg
  | _ => readLoop c out frag

/-- Spawn `codex app-server proxy` (under `codexHome`, if given) and open the WebSocket. -/
def connect (codexHome : Option String) (timeoutMs : Nat := 10000) : IO Conn := do
  let env : Array (String × Option String) := match codexHome with
    | some h => #[("CODEX_HOME", some h)]
    | none => #[]
  let child ← IO.Process.spawn { cmd := "codex", args := #["app-server", "proxy"], env := env, stdin := .piped, stdout := .piped, stderr := .null }
  let (stdin, child) ← child.takeStdin
  let key := "Y292ZS1saW5rLWtleS0wMQ=="
  stdin.putStr s!"GET / HTTP/1.1\r\nHost: localhost\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Key: {key}\r\nSec-WebSocket-Version: 13\r\n\r\n"
  stdin.flush
  let out := child.stdout
  -- The response headers, byte by byte, on a task so a silent proxy is a timeout.
  let hdr ← IO.asTask (prio := .dedicated) do
    let mut acc := ""
    while !acc.endsWith "\r\n\r\n" do
      let b ← out.read 1
      if b.isEmpty then throw (IO.userError "the proxy closed before the handshake")
      acc := acc.push (Char.ofNat (b.get! 0).toNat)
      if acc.length > 8192 then throw (IO.userError "handshake too long")
    return acc
  let start ← IO.monoMsNow
  while !(← IO.hasFinished hdr) do
    if (← IO.monoMsNow) - start > timeoutMs then
      child.kill; throw (IO.userError "no answer from the Codex app-server (is its daemon running?)")
    IO.sleep 10
  let acc ← IO.ofExcept hdr.get
  unless acc.startsWith "HTTP/1.1 101" do
    child.kill; throw (IO.userError s!"the app-server refused the WebSocket: {acc.takeWhile (· != '\r')}")
  let c : Conn := { child := child, stdin := stdin, inbox := ← IO.mkRef #[], closed := ← IO.mkRef none, nextId := ← IO.mkRef 1, writeLock := ← Std.Mutex.new () }
  let _ ← IO.asTask (prio := .dedicated) do
    try readLoop c out catch e => c.closed.set (some s!"{e}")
    if (← c.closed.get).isNone then c.closed.set (some "connection closed")
  return c

def close (c : Conn) : IO Unit := do
  try sendFrame c 0x8 .empty catch _ => pure ()
  try c.child.kill catch _ => pure ()

def notify (c : Conn) (method : String) (params : Json := Json.mkObj []) : IO Unit :=
  sendFrame c 0x1 (Json.compress (Json.mkObj [("jsonrpc", "2.0"), ("method", method), ("params", params)])).toUTF8

/-- Take the messages that satisfy `p` out of the inbox. -/
def take (c : Conn) (p : Json → Bool) : IO (Array Json) := do
  c.inbox.modifyGet fun a => (a.filter p, a.filter (!p ·))

/-- Call `method`; the `result`, or the error's message. Notifications that
arrive meanwhile stay in the inbox. -/
def call (c : Conn) (method : String) (params : Json) (timeoutMs : Nat := 30000) : IO (Except String Json) := do
  let id ← c.nextId.modifyGet fun n => (n, n + 1)
  sendFrame c 0x1 (Json.compress (Json.mkObj [("jsonrpc", "2.0"), ("id", toJson id), ("method", method),
    ("params", params)])).toUTF8
  let start ← IO.monoMsNow
  let isMine := fun (j : Json) => (j.getObjValAs? Nat "id").toOption == some id
  repeat
    let got ← take c isMine
    if h : 0 < got.size then
      let j := got[0]
      match j.getObjVal? "result" with
      | .ok r => return .ok r
      | .error _ =>
        let m := ((j.getObjVal? "error").toOption.bind fun e => (e.getObjValAs? String "message").toOption)
        return .error (m.getD (Json.compress j))
    if let some why := ← c.closed.get then return .error why
    if (← IO.monoMsNow) - start > timeoutMs then return .error s!"{method}: no reply in {timeoutMs} ms"
    IO.sleep 5
  return .error "unreachable"

/-- `initialize` and `initialized`: the version string, from the user agent. -/
def handshake (c : Conn) : IO (Except String String) := do
  match ← call c "initialize" (Json.mkObj [("clientInfo", Json.mkObj [("name", "mosshi"), ("version", "1")])]) 10000 with
  | .error e => return .error e
  | .ok r =>
    notify c "initialized"
    return .ok ((r.getObjValAs? String "userAgent").toOption.getD "unknown")

end CoveLink.Rpc
