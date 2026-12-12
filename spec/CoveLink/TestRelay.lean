import CoveLink.Hold

/-!
# A lossy relay, for tests (`mosshi selftest relay`)

`mosshi selftest relay <session-sock> <listen-sock> <loss%>` accepts
clients on `listen-sock` and connects each to `session-sock`, passing whole
messages both ways, but dropping `loss`% of them, duplicating half that again,
and holding one back now and then so it arrives after the next (reordering).
That is the network of the model; `attach` and `hold` must not notice beyond
a delay. Not part of the link itself.
-/

namespace CoveLink.TestRelay

open CoveLink.Sys CoveLink.Hold

/-- Whole messages (length-prefixed) out of a buffer, and the rest. -/
partial def msgs (buf : ByteArray) (acc : Array ByteArray := #[]) : Array ByteArray × ByteArray :=
  if buf.size < 4 then (acc, buf) else
  let n := Mochi.Link.Wire.unle (buf.extract 0 4).data.toList
  if buf.size < 4 + n then (acc, buf) else
  msgs (buf.extract (4 + n) buf.size) (acc.push (buf.extract 0 (4 + n)))

def pass (src dst : UInt32) (loss : Nat) : IO Unit := do
  let mut buf := ByteArray.empty
  let mut held : Option ByteArray := none
  repeat
    let b ← try fdRead src 65536 catch _ => pure ByteArray.empty
    if b.isEmpty then break
    let (ms, rest) := msgs (buf ++ b)
    buf := rest
    for m in ms do
      if (← IO.rand 0 99) < loss then continue
      if held.isNone && (← IO.rand 0 99) < loss then held := some m; continue
      try fdWrite dst m catch _ => return
      if let some h := held then
        held := none
        try fdWrite dst h catch _ => return
      if (← IO.rand 0 199) < loss then try fdWrite dst m catch _ => return
  try fdClose dst catch _ => pure ()

def run (sessSock listen : String) (loss : Nat) : IO UInt32 := do
  let lfd ← unixListen listen
  repeat
    let (c, _) ← unixAccept lfd
    let s ← try unixConnect sessSock catch _ => do fdClose c; continue
    let _ ← IO.asTask (prio := .dedicated) (pass c s loss)
    let _ ← IO.asTask (prio := .dedicated) (pass s c loss)
  return 0

end CoveLink.TestRelay
