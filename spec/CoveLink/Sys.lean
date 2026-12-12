/-!
# The C shim's Lean side (`c/cove_link.c`, D6)

pty creation, raw termios, Unix sockets, and reading, writing and closing
their descriptors. Contracts: `docs/TCB.md` ("mosshi"). Tests:
`spec/LinkShimTest.lean`.
-/

namespace CoveLink.Sys

@[extern "cove_pty_spawn"] opaque ptySpawnRaw (argv : @& Array String) (cwd : @& String) (env : @& Array String)
  (rows cols : UInt16) : IO UInt64
@[extern "cove_pty_resize"] opaque ptyResize (fd : UInt32) (rows cols : UInt16) : IO Unit
@[extern "cove_pty_wait"] opaque ptyWaitRaw (pid : UInt32) (block : UInt8) : IO UInt32
@[extern "cove_fd_read"] opaque fdRead (fd : UInt32) (n : UInt32) : IO ByteArray
@[extern "cove_fd_write"] opaque fdWrite (fd : UInt32) (data : @& ByteArray) : IO Unit
@[extern "cove_fd_close"] opaque fdClose (fd : UInt32) : IO Unit
/-- Wake a reader blocked on a socket (it reads end of file); the reader's owner closes it. -/
@[extern "cove_fd_shutdown"] opaque fdShutdown (fd : UInt32) : IO Unit
@[extern "cove_term_raw"] opaque termRaw (fd : UInt32) : IO ByteArray
@[extern "cove_term_restore"] opaque termRestore (fd : UInt32) (saved : @& ByteArray) : IO Unit
@[extern "cove_term_size"] opaque termSizeRaw (fd : UInt32) : IO UInt32
@[extern "cove_unix_listen"] opaque unixListen (path : @& String) : IO UInt32
@[extern "cove_unix_accept"] opaque unixAcceptRaw (fd : UInt32) : IO UInt64
@[extern "cove_unix_connect"] opaque unixConnect (path : @& String) : IO UInt32
@[extern "cove_udp_bind"] opaque udpBindRaw (ip : UInt32) (port : UInt16) : IO UInt32
@[extern "cove_udp_send"] opaque udpSendRaw (fd ip : UInt32) (port : UInt16) (data : @& ByteArray) : IO Unit
@[extern "cove_udp_recv"] opaque udpRecvRaw (fd n : UInt32) : IO ByteArray
@[extern "cove_pipe"] opaque pipeRaw : IO UInt64
@[extern "cove_poll"] opaque pollRaw (fds : @& ByteArray) (timeout : UInt32) : IO ByteArray
@[extern "cove_fd_write_some"] opaque fdWriteSome (fd : UInt32) (data : @& ByteArray) (off : UInt32) : IO UInt32

structure Pty where
  fd : UInt32
  pid : UInt32

def ptySpawn (argv : Array String) (cwd : String) (env : Array String) (rows cols : UInt16) : IO Pty := do
  let r ← ptySpawnRaw argv cwd env rows cols
  return { fd := (r >>> 32).toUInt32, pid := (r &&& 0xFFFFFFFF).toUInt32 }

/-- `none` while the child runs (without `block`), else its exit code (128 + signal if killed). -/
def ptyWait (p : Pty) (block : Bool := false) : IO (Option Nat) := do
  let r ← ptyWaitRaw p.pid (if block then 1 else 0)
  return if r == 0xFFFFFFFF then none else some r.toNat

def termSize (fd : UInt32) : IO (UInt16 × UInt16) := do
  let r ← termSizeRaw fd
  return ((r >>> 16).toUInt16, (r &&& 0xFFFF).toUInt16)

/-- An accepted connection and its peer's uid. -/
def unixAccept (fd : UInt32) : IO (UInt32 × UInt32) := do
  let r ← unixAcceptRaw fd
  return ((r >>> 32).toUInt32, (r &&& 0xFFFFFFFF).toUInt32)

/-- Spawn `argv` on a new pty, with the inherited environment plus `extra`
(through `env K=V ...`, so nothing is rebuilt in C or here). -/
def ptySpawnEnv (argv : Array String) (cwd : String) (extra : List (String × String)) (rows cols : UInt16) : IO Pty :=
  let argv := if extra.isEmpty then argv else #["env"] ++ (extra.map fun (k, v) => s!"{k}={v}").toArray ++ argv
  ptySpawn argv cwd #[] rows cols

def getUid : IO UInt32 := do
  let o ← IO.Process.output { cmd := "id", args := #["-u"] }
  return o.stdout.trimAscii.toString.toNat!.toUInt32

/-! ## Latency tracing (tests only: `COVE_LINK_TRACE=DIR`)

Each process appends `<monotonic ns> <role> <tag>` lines to `DIR/<role>-<pid>`,
at its hand-off points, for small messages only (keystrokes and their echo). -/

initialize traceDir : Option String ← do
  return (← IO.getEnv "COVE_LINK_TRACE").filter (· ≠ "")
initialize traceRole : IO.Ref String ← IO.mkRef "?"
initialize traceBuf : IO.Ref (Array String) ← IO.mkRef #[]
initialize traceStarted : IO.Ref Bool ← IO.mkRef false

/-- Opt-in timing trace (`COVE_LINK_TRACE=DIR`): lines kept in memory and
written to `DIR/ROLE-PID` every 200 ms by a task of their own, so tracing
costs little on the path it measures. -/
def trace (tag : String) (size : Nat) : IO Unit := do
  let some d := traceDir | return
  if size > 300 then return
  let t ← IO.monoNanosNow
  let role ← traceRole.get
  traceBuf.modify (·.push s!"{t} {role} {tag} {size}")
  let first ← traceStarted.modifyGet fun b => (!b, true)
  if first then
    let file := s!"{d}/{role}-{← IO.Process.getPID}"
    let _ ← IO.asTask (prio := .dedicated) do
      repeat
        IO.sleep 200
        let ls ← traceBuf.modifyGet fun b => (b, #[])
        unless ls.isEmpty do
          try IO.FS.withFile file .append fun h => h.putStr (String.intercalate "\n" ls.toList ++ "\n")
          catch _ => pure ()

end CoveLink.Sys
