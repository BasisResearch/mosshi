# Where mosshi came from

mosshi was built inside Mochi, Kiran's verified version control
(<https://mochi.kirancodes.me>), under the name **cove-link** — "the link" in
the code and in `docs/link-protocol.md`. It is its own project now because it is
its own thing: a verified replacement for ssh that anyone can clone and build,
which does not need Mochi to be built, installed or understood.

This document records what was copied, from where, and when mosshi's copy
becomes the one that matters.

## The recorded change

mosshi was copied out of a Mochi workspace at

> **change 617** of <https://mochi.kirancodes.me> (project `mochi`)

byte for byte, with no edit. 43 files came over: the protocol and its proofs
(`spec/Mochi/Link/*`), the program (`spec/CoveLink.lean`, `spec/CoveLink/*`), the
C shim (`spec/c/cove_link.c`) and its test (`spec/LinkShimTest.lean`), the
vendored `mochi_fs.c`, `docs/link-protocol.md`, and `tools/`.

**That was the starting point, not the state today.** At the cutover on
2026-12-12 mosshi became the source of truth: the rename from `cove-link` to
`mosshi` was applied here, and the work done on the link after change 617 was
brought over. 25 of those 43 files have been edited here since, and Mochi's
copies are going (step 4 below). So most of them are not copies any more — they
are mosshi's.

`docs/copied-from-mochi.tsv` records all 43 with the bytes they came with, and a
`GUARD` column saying which still have to match Mochi:

| `GUARD` | What it means |
|---|---|
| `keep` | Vendored, not mosshi's to diverge. One file: `vendor/mochi-core/c/mochi_fs.c`. `tools/sync_check.sh` fails on any drift. |
| `origin` | Came from Mochi at change 617 and is mosshi's own now. Recorded, not checked — editing it is the normal thing to do. |

```
tools/sync_check.sh                # the guarded copies still have their bytes
tools/sync_check.sh MOCHI_WS       # ... and Mochi has not moved them either
```

where `MOCHI_WS` is `ws/<name>` from
`mochi workspace new <name> --base head --remote https://mochi.kirancodes.me`.

Before the cutover this script checked all 43. Keeping it that way afterwards
would have meant 25 failures that were all expected and one that was not, which
is a check whose output you learn to skip — so the guard column is what it reads
now, and the one file that genuinely must match is the one it reports on.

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

**It is no longer that commit.** It arrived as one; then the two test
portability fixes and the comment below were made here; then at the cutover the
client's own post-617 development came over — ten new files
(`link.go`, `linkclient.go`, `linkcarrier.go`, `mux.go`, `muxserve.go`,
`fg.go`, `netwatch_linux.go`, `netwatch_darwin.go` and two tests) and nine
changed. mosshi is where the client is developed now; the kitty fork is where it
came from. It is still a standalone Go module that links no code from kitty —
its only dependencies are `github.com/creack/pty` and `golang.org/x/sys` and
`golang.org/x/term`, and `procs_darwin.go`'s `cgo` is macOS-only.

It is also off the delivery path: it execs `mosshi attach`, and `cove-remote
hold` only waits.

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

## The three changes that should go back to the kitty fork

These were made here, before the cutover brought the client's own development
over, and they are the ones the fork still wants: two portability fixes in the
tests and one comment. None changes what the client does. The first two are why
"the Go tests pass" is true on Linux at all — before them the suite failed, or
could not build, on a difference between two shells and on a missing git
repository.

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
as `github.com/BasisResearch/mosshi` under Apache-2.0.

1. **Done.** The user-facing rename — `cove-link` to `mosshi`, the daemon to
   `mosshid`, the nameplate "⇄ mosshi", with the `hosts` keyword `link` kept as
   an alias — applied here rather than in Mochi and again here, along with the
   link's changes made after change 617.
2. **Done.** `docs/copied-from-mochi.tsv` regenerated with its `GUARD` column,
   and this file rewritten, so that nothing claims to be a copy of Mochi that is
   not one.
3. **Partly done.** mosshi is public at
   <https://github.com/BasisResearch/mosshi>, pushed directly as a single
   commit. The box project and the hourly mirror are **on hold**: the mirror
   exports the Mochi store's history, which would not match that commit, and how
   to join the two is undecided. Until that is settled, GitHub is where mosshi
   is, and this project's store is not served.
4. **Not done.** Mochi's link files removed from Mochi, in one change that says
   this file is where they went.

A thing worth knowing about step 3: deploying the project on the Mochi server
would publish it too, with no GitHub involved, because clone, pull and the forge
take no token. It was not the GitHub push that was the decision to publish — it
was publishing at all, and either route is that decision.

## One wrinkle in the mirror: executable bits

Mochi does not record the executable bit, so `mogi export` writes every file as
mode `100644` and a `git clone` of the mirror has `tools/*.sh` and
`go/cove-remote/install-linux.sh` not executable. Run the scripts as `sh
tools/<name>.sh`, which is how their own usage lines read, rather than
`./tools/<name>.sh`. In a mosshi workspace checked out of the store the bit is
not there either; only a checkout made some other way has it.
