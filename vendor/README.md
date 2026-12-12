# Vendored code

## mochi-core: `flock` and `fsync` (`mochi-core/c/mochi_fs.c`)

mosshi grew up inside Mochi (Kiran's verified version control,
<https://mochi.kirancodes.me>), and it shares one piece of Mochi with it: the C
shim Mochi uses for the system calls Lean's runtime does not expose safely.
mosshi's durable message table — the adapter's record of typed sends, which is
what makes exactly-once delivery survive a restart — locks and fsyncs through
four of its functions.

| directory | upstream | change |
|---|---|---|
| `mochi-core/c/mochi_fs.c` | Mochi `spec/c/mochi_fs.c` | change **617** of <https://mochi.kirancodes.me> |

The file is copied **byte for byte**: `tools/sync_check.sh` compares it (and
every other file mosshi took from Mochi) against a Mochi workspace and prints
what differs. Its symbols keep their `mochi_` names, because the `@[extern]`
declarations that name them — in `spec/CoveLink.lean` and
`spec/CoveLink/Hold.lean` — are Mochi's files copied as they are, and renaming
a symbol would mean editing them.

**Used by mosshi** (4 of the file's 8 functions; contracts in `docs/TCB.md`):
`mochi_lock_path`, `mochi_unlock_fd`, `mochi_write_path`, `mochi_fsync_path`.

**Left in** but unused: `mochi_truncate_path`, `mochi_clone_file`,
`mochi_link_file`, `mochi_free_bytes`. They are kept so the file stays a byte
copy — a file that can be diffed against Mochi's is worth more than four
functions in isolation, and the linker drops what nothing calls.

**Changed**: nothing. The build arguments are Mochi's (`-O2 -fPIC -Wall`),
in `spec/lakefile.lean`'s `mochiFs` target.

### Why vendored, and not a shared package

There is nothing else to share. Every Lean module mosshi builds
(`spec/Mochi/Link/*`, `spec/CoveLink*`) imports only Lean core, `Std`, and other
modules in this list: not one line of Mochi's Lean is in mosshi's import
closure. `docs/link-protocol.md` §6 does name two of Mochi's theorems, and it
is worth being exact about what that means, because it is easy to read as a
dependency:

- `Idem.handle_twice` — the abstract statement that a server which records a
  request's key with its effect, atomically and durably, handles it once. It is
  **mosshi's own theorem**, in `spec/Mochi/Link/Spec.lean`, and it came here
  with the rest of the file.
- `Remote.land_twice`, `Remote.acked_survives` — *Mochi's* instances of that
  statement, about Mochi's landing and Mochi's log. They are prose references
  in `spec/Mochi/Link/Defs.lean` and in §6, not imports. They stayed in Mochi.

So a shared Lean package would carry no Lean code, and would cost mosshi the
one thing it is for: that `git clone` and `lake build` are the whole story. A
140-line C file with a change number and a diff script is the smaller promise.

The cost of a copy is drift. `tools/sync_check.sh` is how you notice. Until
mosshi becomes the source of truth it is worth running; after that, mosshi's
copy is the one that matters. `docs/provenance.md` has the dates and the
cutover.
