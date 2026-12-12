import Lake
open Lake DSL

package mosshi

/-- The protocol: its model, statements and proofs (`docs/link-protocol.md` §3, §8).
Nothing here does I/O, and nothing here is imported by the program's I/O modules
except through these roots. `lake build MochiLinkSpec` checks the proofs alone. -/
@[default_target]
lean_lib MochiLinkSpec where
  roots := #[`Mochi.Link.Spec, `Mochi.Link.Adapter, `Mochi.Link.Wire, `Mochi.Link.WireBytes, `Mochi.Link.Impl, `Mochi.Link.Ring, `Mochi.Link.Reasm]
  -- The roots' own imports (`Defs`, `Send`, `Life`, `Stream`, `Timed`) are in the
  -- library too. In Mochi they came in through `lean_lib Mochi`, whose root's glob
  -- covers every `Mochi.*` submodule; here `Mochi.Link` is all there is.
  globs := #[.submodules `Mochi.Link]

/-- The shared core, vendored from Mochi: `flock` and `fsync` for the durable
message table (`vendor/README.md`; `docs/TCB.md`, "the vendored `mochi_fs.c`").
The symbols keep their `mochi_` names, because the `@[extern]` declarations that
name them are Mochi's files copied as they are. -/
target mochiFs pkg : System.FilePath := do
  let src ← inputTextFile <| pkg.dir / ".." / "vendor" / "mochi-core" / "c" / "mochi_fs.c"
  let obj ← buildO (pkg.buildDir / "c" / "mochi_fs.o") src
    (weakArgs := #["-I", (← getLeanIncludeDir).toString])
    (traceArgs := #["-O2", "-fPIC", "-Wall"])
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "mochifs") #[obj]

/-- The C shim (D6; `docs/TCB.md`, "the C shim"): pty creation, raw termios,
Unix sockets, the daemons' UDP sockets, a write that never blocks, and `poll`
with a wake pipe. Trusted. -/
target coveLinkC pkg : System.FilePath := do
  let src ← inputTextFile <| pkg.dir / "c" / "cove_link.c"
  let obj ← buildO (pkg.buildDir / "c" / "cove_link.o") src
    (weakArgs := #["-I", (← getLeanIncludeDir).toString])
    (traceArgs := #["-O2", "-fPIC", "-Wall"])
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "covelink") #[obj]

/-- The modules outside the proofs (the Codex app-server client, UDP, the shim's
Lean side). -/
lean_lib CoveLinkIO where
  roots := #[`CoveLink.Rpc, `CoveLink.Udp, `CoveLink.Sys, `CoveLink.Predict, `CoveLink.Hold, `CoveLink.TestRelay, `CoveLink.Link]

/-- The axioms check (`spec/AxiomsCheck.lean`): every theorem in `Mochi.Link.*`
and `CoveLink.*` rests on the standard three, or the build fails. Imported by
nothing, so the program does not carry it. -/
@[default_target]
lean_lib MosshiAxioms where
  roots := #[`AxiomsCheck]

/-- Tests of every function in the C shim (`docs/TCB.md`). -/
lean_exe linkshim_test where
  root := `LinkShimTest
  moreLinkObjs := #[coveLinkC]

/-- The program (`docs/link-protocol.md` §7): L2, the agent layer. -/
@[default_target]
lean_exe mosshi where
  root := `CoveLink
  moreLinkObjs := #[mochiFs, coveLinkC]
