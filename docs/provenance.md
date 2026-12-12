# Where mosshi came from

mosshi was built inside Mochi, Kiran's verified version control
(<https://mochi.kirancodes.me>), under the name **cove-link** — "the link" in
the code and in `docs/link-protocol.md`. It is its own project now because it is
its own thing: a verified replacement for ssh that anyone can clone and build,
which does not need Mochi to be built, installed or understood.

This document records what was copied, from where, and when mosshi's copy
becomes the one that matters.

## The recorded change

Everything mosshi took from Mochi was copied from a Mochi workspace at

> **change 617** of <https://mochi.kirancodes.me> (project `mochi`)

byte for byte, with no edit. `docs/copied-from-mochi.tsv` is the per-file record
— the path here, the path there, and the SHA-256 it came with — and
`tools/sync_check.sh` is how you check it:

```
tools/sync_check.sh                # every copy still has the bytes it was copied with
tools/sync_check.sh MOCHI_WS       # ... and Mochi has not moved them since
```

where `MOCHI_WS` is `ws/<name>` from
`mochi workspace new <name> --base head --remote https://mochi.kirancodes.me`.

43 files were copied: the protocol and its proofs (`spec/Mochi/Link/*`), the
program (`spec/CoveLink.lean`, `spec/CoveLink/*`), the C shim
(`spec/c/cove_link.c`) and its test (`spec/LinkShimTest.lean`), the vendored
`mochi_fs.c`, `docs/link-protocol.md`, and `tools/`.

The directory layout was kept as Mochi had it — `spec/`, `tools/`, `docs/` at
the root — so that every copied file works unchanged. The test scripts find the
binary at `spec/.lake/build/bin/cove-link` relative to their own parent, which
is why that is where it still is.

## The Go client

`go/cove-remote/` is the Cove client. It did not come from Mochi: it came from
Kiran's kitty fork, branch **`link-l2`**, commit **`9a78822c8`**, as the
directory `cove/remote/` with its Go module. Only that directory is here; the
rest of the fork is kitty, and is not mosshi's.

It is the client version 1 replaces (`docs/link-protocol.md` §7, "Go leaves
entirely once version 1 replaces `cove-remote`"). It is here because Cove runs
it today.

## Written here, never Mochi's

`spec/lakefile.lean` (Mochi's link targets, lifted out of Mochi's lakefile and
made a package of their own), `spec/lean-toolchain`, `spec/AxiomsCheck.lean`,
`tools/sync_check.sh`, `tools/tcb_files_check.sh`, `tools/README.md`,
`docs/TCB.md`, `docs/copied-from-mochi.tsv`, this file, `vendor/README.md` and
`.gitignore`.

`docs/TCB.md` is mosshi's own document, but its C shim section
("`cove-link`: the C shim") is Mochi's `docs/TCB.md` section of the same name,
copied at change 617. It is a section rather than a file, so the manifest cannot
hash it; `tools/sync_check.sh` does not cover it.

`LICENSE` is the Apache License 2.0 — Kiran's decision, 2026-12-12, the same
licence Mochi uses — with one line filled in that Mochi leaves blank: the
appendix's `Copyright [yyyy] [name of copyright owner]` reads **Copyright 2026
Kiran Gopinathan** (Kiran's decision, 2026-12-12). `NOTICE` carries the same
line, and records the two pieces of code mosshi moved in from elsewhere.

So `LICENSE` is not byte-identical to Mochi's copy any more; it differs in that
one line and nowhere else. It is deliberately **not** in the manifest, because it
is not a thing mosshi took from Mochi and should keep in step: mosshi's licence
is mosshi's own, and if Mochi's ever changed, mosshi's would not follow it there.
Mochi still names no holder; that is being raised there separately, and is not
mosshi's to change.

## The deliberate divergences

Three, all in `go/cove-remote/`: two portability fixes in its tests and one
comment. None changes what the client does. They are listed here because mosshi's
`go/cove-remote/` is otherwise commit `9a78822c8` as it stands, and because the
first two should go back to the kitty fork.

1. **`send_test.go`, `TestLocalSendTypesTextThenEnter`.** The test ran `od`
   inside the pty and asserted on a real carriage return, which is what the
   shell's own `echo` produces only where `echo` expands backslash escapes:
   macOS's `/bin/sh` (bash with `xpg_echo`) and dash do, bash 5 as `/bin/sh` on
   Linux does not. On Linux the test failed on a difference between two shells.
   The assertion now accepts either reading; both say the Enter arrived as its
   own read.
2. **`daemon_test.go`, `TestMain`.** The test binary is built with
   `-buildvcs=false`. A mosshi workspace checked out of the Mochi store is not a
   git repository, and `go build` fails ("error obtaining VCS status") rather
   than skipping the stamp when it finds git but no repository. A test binary has
   no use for the stamp.
3. **`install-linux.sh`, the header only.** Its usage lines said
   `cove/remote/install-linux.sh HOST`, a path that exists in the kitty fork and
   not here, run in a way a clone cannot (see the executable-bit section below).
   They now say `sh install-linux.sh HOST`. The header also now says the thing
   that matters to a reader of mosshi: **this script does not work from a mosshi
   checkout.** It cross-builds into `../bin` and copies kitty's terminfo from
   `../../terminfo/x/xterm-kitty`, and neither exists beside `go/cove-remote/`.
   It is the fork's installer, kept with the client it installs; run it from the
   fork. Nothing below the header was touched — making it work here would mean
   either carrying kitty's terminfo or changing the script, and the client it
   installs is leaving anyway.

## The shared core

`vendor/README.md` has the whole argument, and `docs/TCB.md` has the contracts.
The short version: mosshi shares exactly one file with Mochi,
`vendor/mochi-core/c/mochi_fs.c`, and uses 4 of its 8 functions. **No Mochi Lean
module is in mosshi's import closure** — every module mosshi builds imports only
Lean core, `Std`, and other modules in mosshi. `Idem.handle_twice` is mosshi's
own theorem, in `spec/Mochi/Link/Spec.lean`; `Remote.land_twice` and
`acked_survives` are Mochi's instances of it, and they are named in prose
(`spec/Mochi/Link/Defs.lean`, `docs/link-protocol.md` §6), not imported.

## The cutover

Until the cutover, **Mochi's copy is the one that matters**: a change to the link
is landed on Mochi and brought over here, and `tools/sync_check.sh MOCHI_WS`
prints what has moved. After it, **mosshi's copy is the one that matters** and
Mochi's link files go.

Kiran started the cutover on 2026-12-12, together with the decisions to publish
as `github.com/BasisResearch/mosshi` under Apache-2.0. What it needs, in order:

1. The user-facing rename in the code — `cove-link` to `mosshi`, the daemon to
   `mosshid`, the nameplate "⇄ mosshi", with the `hosts` keyword `link` kept as
   an alias — applied **here**, in this project, by the agent `link`, along with
   its changes made after change 617. mosshi is the source of truth from that
   point, so the rename happens here once rather than in Mochi and again here.
2. `docs/copied-from-mochi.tsv` regenerated, and this file's record of the
   recorded change rewritten, because after step 1 most of these files are no
   longer copies: they are mosshi's, and the manifest should say so for the ones
   that still match and stop claiming it for the ones that do not.
3. The box project deployed and the GitHub mirror enabled — which is the moment
   mosshi is public, and is Kiran's click. The deploy alone publishes it: clone,
   pull and the forge take no token.
4. Mochi's link files removed from Mochi, in one change that says this file is
   where they went.

**Until step 1 lands, this project still says `cove-link` everywhere**, because
it is change 617 and the rename came after. That is not a bug here, and renaming
it by hand in this project would collide with step 1.

## One wrinkle in the mirror: executable bits

Mochi does not record the executable bit, so `mogi export` writes every file as
mode `100644` and a `git clone` of the mirror has `tools/*.sh` and
`go/cove-remote/install-linux.sh` not executable. Run the scripts as `sh
tools/<name>.sh`, which is how their own usage lines read, rather than
`./tools/<name>.sh`. In a mosshi workspace checked out of the store the bit is
not there either; only a checkout made some other way has it.
