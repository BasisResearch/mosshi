import Mochi.Link.Spec
import Mochi.Link.Adapter
import Mochi.Link.Wire
import Mochi.Link.WireBytes
import Mochi.Link.Impl
import Mochi.Link.Ring
import Mochi.Link.Reasm
import CoveLink.Predict
import Lean.Elab.Command

/-!
# The axioms, checked rather than read

`docs/link-protocol.md` §8 promises that everything it lists is proved "with
standard axioms only (`lake build MochiLinkSpec`, `#print axioms`)". Reading
`#print axioms` by hand checks the theorems someone remembered to name, on the
day they remembered to look. This file checks **every theorem** in
`Mochi.Link.*` and `CoveLink.*` on every build, and fails the build if one of
them rests on anything but

* `propext`, `Classical.choice`, `Quot.sound` — the standard three,

which is also how a `sorry` is caught (`sorryAx`), and `native_decide` and
`bv_decide` (`Lean.ofReduceBool`, `Lean.trustCompiler`): none of them is a
standard axiom, so none of them can arrive unnoticed.

It is its own library (`lake build MosshiAxioms`), imported by nothing, so the
program does not carry it.
-/

open Lean

/-- The axioms Lean's logic comes with, and the only ones mosshi admits. -/
private def standardAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

/-- The namespaces whose theorems this checks. -/
private def checkedNamespaces : List Name := [`Mochi.Link, `CoveLink]

run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  let mut offenders : Array (Name × Array Name) := #[]
  for (name, ci) in env.constants.toList do
    if name.isInternal then continue
    unless checkedNamespaces.any (·.isPrefixOf name) do continue
    match ci with
    | .thmInfo _ =>
      checked := checked + 1
      let used ← Lean.collectAxioms name
      let extra := used.filter (fun a => !standardAxioms.contains a)
      unless extra.isEmpty do offenders := offenders.push (name, extra)
    | _ => continue
  if offenders.isEmpty then
    logInfo s!"axioms: {checked} theorems in {checkedNamespaces}, standard axioms only"
  else
    let mut msg := s!"non-standard axioms in {offenders.size} of {checked} theorems:"
    for o in offenders do
      msg := msg ++ s!"\n  {o.1} uses {o.2.toList}"
    throwError msg
