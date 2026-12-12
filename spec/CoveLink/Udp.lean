import Mochi.Link.WireBytes
import Mochi.Link.Impl
import Std.Async.UDP
import Std.Async.Timer
import Std.Async.Select

/-!
# The UDP carrier (L3), and a loopback self-test of the engine over it

`mosshi selftest udp [bytes] [loss%]` runs one stream over two UDP sockets
on 127.0.0.1: the proved engine (`Mochi.Link.Impl`: the sender's ring, the
receiver) and the proved codec (`Mochi.Link.Wire`), with datagrams dropped
and duplicated at random on the way. It checks what the statements promise of
a `reliable` stream: the receiver gets every byte, in order, exactly once, and
no gap.

This is the carrier's first piece: one stream, one link. The daemon (mux,
sessions, rings as files) builds on it.
-/

namespace CoveLink.Udp

open Std.Async Std.Net Mochi.Link Mochi.Link.Impl

/-- Frame payload per datagram: inside the 1200-byte budget with room for the
12-byte header and the data frame's varints. -/
def chunkBytes : Nat := 1100

def loopback (port : UInt16) : SocketAddress := .v4 ⟨IPv4Addr.ofParts 127 0 0 1, port⟩

/-- Receive one datagram, or `none` by the deadline. -/
def recvBy (s : UDP.Socket) (deadline : Nat) : IO (Option ByteArray) := do
  let now ← IO.monoMsNow
  if now ≥ deadline then return none
  let sl ← (Selector.sleep (.ofNat (deadline - now))).block
  (Selectable.one #[.case (s.recvSelector 2048) (fun (b, _) => pure (some b)),
    .case sl (fun _ => pure none)]).block

/-- Send, maybe dropping or duplicating it (the adversary of the model). -/
def lossy (s : UDP.Socket) (to : SocketAddress) (loss : Nat) (b : ByteArray) : IO Unit := do
  if (← IO.rand 0 99) < loss then return
  (s.send b (some to)).block
  if (← IO.rand 0 99) < loss / 2 then (s.send b (some to)).block

def datagram (link seq : Nat) (fs : List Wire.Frame) : ByteArray :=
  Wire.packB { link, seq, frames := fs }

/-- The engine's resend, as data frames of at most `chunkBytes` each, in
order (the burst `recvData_chunks` is about). -/
def chunks (lo off : Nat) (bs : List UInt8) : List Wire.Frame :=
  if h : bs.length ≤ chunkBytes then [.data 0 0 lo off bs]
  else .data 0 0 lo off (bs.take chunkBytes) :: chunks lo (off + chunkBytes) (bs.drop chunkBytes)
termination_by bs.length
decreasing_by simp only [List.length_drop]; have : chunkBytes = 1100 := rfl; omega

structure Result where
  ok : Bool
  detail : String
  datagrams : Nat
  ms : Nat

def run (size loss : Nat) (timeoutMs : Nat := 60000) : IO Result := do
  let a ← UDP.Socket.mk
  let b ← UDP.Socket.mk
  a.bind (loopback 0); b.bind (loopback 0)
  let some aAddr := (some (← a.getSockName)) | throw (IO.userError "no address")
  let bAddr ← b.getSockName
  let link := 0x5eed
  let cfg : Cfg := { policy := .reliable, cap := 64 * 1024, grace := 30000, rto := 50 }
  let data : Array UInt8 := (Array.range size).map fun i => (i * 7 + i / 251).toUInt8
  let t0 ← IO.monoMsNow
  let mut tx : ITx UInt8 := {}
  let mut rx : IRx := { inc := 1 }
  let mut got : Array UInt8 := #[]
  let mut gaps := 0
  let mut written := 0
  let mut seq := 0
  let mut sent := 0
  let mut rtxAt := 0
  let mut ackAt := 0
  while true do
    let now ← IO.monoMsNow
    if now - t0 > timeoutMs then
      return { ok := false, detail := s!"timeout: got {got.size}/{size}", datagrams := sent, ms := now - t0 }
    if got.size == size then break
    -- The writer: as much as the ring takes (a reliable ring blocks when full).
    while written < size do
      let (t, ok) := tx.write' cfg now data[written]!
      tx := t
      if ok then written := written + 1 else break
    -- The sender's timer: retransmit everything from the last ack, as a burst.
    if rtxAt ≤ now then
      match tx.resend with
      | .data lo off bs =>
        for g in Wire.group 1188 (chunks lo off bs) do
          lossy a bAddr loss (datagram link seq g); seq := seq + 1; sent := sent + 1
      | .ack .. => pure ()
      rtxAt := now + cfg.rto
    -- The receiver's ack timer (also on every data datagram, below).
    if ackAt ≤ now then
      lossy b aAddr loss (datagram link seq [.ack 0 0 rx.inc rx.next]); seq := seq + 1; sent := sent + 1
      ackAt := now + cfg.rto
    -- Deliver what has arrived, both ways, without blocking long.
    for _ in [0:64] do
      match ← recvBy b ((← IO.monoMsNow) + 1) with
      | none => break
      | some d =>
        match Wire.unpackB d with
        | some dg =>
          if dg.link == link then
            for f in dg.frames do
              if let .data _ _ lo off bs := f then
                let (r, evs) := rx.recvData lo off bs
                rx := r
                for e in evs do
                  match e with
                  | .data x => got := got.push x
                  | .gap _ => gaps := gaps + 1
            lossy b aAddr loss (datagram link seq [.ack 0 0 rx.inc rx.next]); seq := seq + 1; sent := sent + 1
        | none => pure ()
    for _ in [0:64] do
      match ← recvBy a ((← IO.monoMsNow) + 1) with
      | none => break
      | some d =>
        if let some dg := Wire.unpackB d then
          for f in dg.frames do
            if let .ack _ _ inc n := f then tx := tx.recvAck (← IO.monoMsNow) inc n
  let ms := (← IO.monoMsNow) - t0
  let exact := got == data
  return { ok := exact && gaps == 0,
           detail := if exact then (if gaps == 0 then "every byte, in order, once" else s!"{gaps} gaps") else "bytes differ",
           datagrams := sent, ms }

end CoveLink.Udp
