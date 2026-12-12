# Trusted computing base

Everything executable in `spec/` is either the protocol's model, or proved
equal to it or refining it (`docs/link-protocol.md` §8), except the functions
listed here. The code that talks to the operating system is unverified.

The proofs' side of the line is checked rather than read: `spec/AxiomsCheck.lean`
walks every theorem in `Mochi.Link.*` and `CoveLink.*` on every build and fails
it unless each one rests on `propext`, `Classical.choice` and `Quot.sound`
alone. A `sorry` (`sorryAx`), a `native_decide` (`Lean.ofReduceBool`) or a
`bv_decide` (`Lean.trustCompiler`) is not a standard axiom, so none of them can
arrive unnoticed.

## The files

Every file below is trusted: unverified code that ships. The sections after it
say what each one does. Test drivers (the end of this document) do not ship and
are not listed.

```tcb-files
spec/c/cove_link.c
vendor/mochi-core/c/mochi_fs.c
spec/CoveLink/Sys.lean
spec/CoveLink/Hold.lean
spec/CoveLink/Predict.lean
spec/CoveLink/Link.lean
spec/CoveLink/Udp.lean
spec/CoveLink/Rpc.lean
spec/CoveLink/TestRelay.lean
spec/CoveLink.lean
go/cove-remote/
```

The Lean files in that list are the shim's Lean side and the modules outside
the proofs (`lean_lib CoveLinkIO`): the `@[extern]` declarations, the Codex
app-server client, the UDP wrapper around `Std.Internal.UV`, and the lossy
carrier the tests use. `CoveLink/Hold.lean`, `CoveLink/Predict.lean` and
`CoveLink/Link.lean` are listed too, and what they are trusted *for*
is only the system calls they make through the two C files; their stream
behaviour is the proved engine's (`Mochi.Link.Impl`, `Ring`, `Reasm`).

`go/cove-remote/` is the Cove client that version 1 replaces
(`docs/link-protocol.md` §7); it is wholly unverified Go, and it is here
because Cove runs it today, not because anything is proved about it.

## `mosshi`: the C shim (`spec/c/cove_link.c`; D6, `docs/link-protocol.md` §7)

The lead decided D6 (2026-12-09): the C shim is trusted, limited to pty creation, raw termios and Unix sockets, plus reading, writing and closing the descriptors they return. Nothing else is in C. Added under D6's rules for L3's keystroke latency (2026-12-10): the daemons' UDP sockets (`cove_udp_*`, blocking calls in the calling thread, so a datagram costs one system call and no hand-off to an event loop), a write that never blocks (`cove_fd_write_some`), and `poll` with a wake pipe (`cove_poll`, `cove_pipe`), so one thread waits for many channels. Every call is made again on `EINTR`, and every descriptor is close-on-exec except the pty's slave in the child. Every function is exercised by `lake exe linkshim_test` (`spec/LinkShimTest.lean`).

| Function (Lean name) | Contract |
|---|---|
| `cove_pty_spawn` (`ptySpawn`) | A new pty of the given size. The child runs `argv` in `cwd` as a session leader whose controlling terminal is the pty, with the inherited environment (or exactly `env`, if it is not empty). It returns the master and the pid once the child has exec'd; an exec failure is an error, with the child reaped. |
| `cove_pty_resize` (`ptyResize`) | Sets the pty's window size, on the slave (opened by name) if the master refuses, as macOS does. |
| `cove_pty_wait` (`ptyWait`) | `waitpid` of the pty's child: running (only without blocking), or its exit code, or 128 plus the signal that killed it. |
| `cove_fd_read` (`fdRead`) | Up to `n` bytes from a shim descriptor. Empty means end of file; `EIO` on a pty master whose child is gone also counts as end of file. |
| `cove_fd_write` (`fdWrite`) | All the bytes; a partial `write` continues after what it wrote. |
| `cove_fd_close` (`fdClose`) | `close` (not retried on `EINTR`: the descriptor is released). |
| `cove_fd_shutdown` (`fdShutdown`) | `shutdown(SHUT_RDWR)`: a thread blocked reading the socket wakes with end of file, and the descriptor is not released (its reader's owner closes it, so the number cannot be reused under a reader). `ENOTCONN` and `ENOTSOCK` are not errors. Tested in `LinkShimTest.lean`. |
| `cove_term_raw` (`termRaw`) | `cfmakeraw` on the terminal at `fd`; returns the previous `termios`, to restore. |
| `cove_term_restore` (`termRestore`) | Puts back the `termios` that `cove_term_raw` returned (rejects anything else by size). |
| `cove_term_size` (`termSize`) | `TIOCGWINSZ`: rows and columns. |
| `cove_unix_listen` (`unixListen`) | A listening Unix stream socket at `path`, replacing a stale file, with mode 0600 (created under `umask 077`). |
| `cove_unix_accept` (`unixAccept`) | The next connection and its peer's uid (`getpeereid` on macOS, `SO_PEERCRED` on Linux). |
| `cove_unix_connect` (`unixConnect`) | Connects to the Unix socket at `path`, with `SO_NOSIGPIPE` where the OS has it. |
| `cove_udp_bind` (`udpBindRaw`) | A close-on-exec IPv4 UDP socket bound to `ip:port` (host order; port 0: any). |
| `cove_udp_send` (`udpSendRaw`) | One datagram of all of `data` to `ip:port`. |
| `cove_udp_recv` (`udpRecvRaw`) | Blocks for the next datagram: 6 bytes of its sender (IPv4 address, port; big-endian), then at most `n` bytes of it (a longer one is cut). |
| `cove_fd_write_some` (`fdWriteSome`) | As much of `data` from `off` as the socket takes now, never blocking; 0 if it is full (or `off` is at the end). On macOS, where a Unix stream `send` with `MSG_DONTWAIT` still blocks when the data is larger than the room (measured), it sends only when `poll` reports room, and at most the send low-water mark. |
| `cove_pipe` (`pipeRaw`) | A pipe, both ends close-on-exec, as `(read << 32) \| write`. |
| `cove_poll` (`pollRaw`) | `poll` for reading on descriptors given as little-endian `uint32`s, for at most `timeout` ms (`0xFFFFFFFF`: no limit); one byte per descriptor, 1 if it is readable, at end of file or in error. |

Errors are Lean IO errors that carry the `errno` and a name, never NULL: Lean's decoder dereferences the name for some errnos, which crashed the first test run.

## The vendored `mochi_fs.c` (`vendor/mochi-core/c/mochi_fs.c`; `vendor/README.md`)

mosshi's durable message table — the adapter's record of typed sends, which is
what makes exactly-once delivery survive a restart — locks and fsyncs through
four of this file's functions. It is Mochi's file, copied byte for byte
(`docs/provenance.md`), and its symbols keep their `mochi_` names because the
`@[extern]` declarations that name them (`spec/CoveLink.lean`,
`spec/CoveLink/Hold.lean`) are Mochi's files copied as they are. The other four
functions in it are unused; the linker drops them.

| Function (Lean name) | Contract |
|---|---|
| `mochi_lock_path` (`lockPath`) | `open(O_CREAT\|O_CLOEXEC)` and `flock(LOCK_EX)` (with `LOCK_NB` when not waiting), each made again on `EINTR`; the descriptor, "held by another process" (`EWOULDBLOCK`), or an error. Replaces Lean's `Handle.lock`/`tryLock`, which crash (null file name) when `flock` fails with `EINTR`. |
| `mochi_unlock_fd` (`unlockFd`) | `flock(LOCK_UN)` and `close` of a descriptor `mochi_lock_path` returned. |
| `mochi_write_path` (`writePath`) | Writes bytes to a file (at offset 0, appended, as a new file, or appended creating it) with `open`/`write`/`close`, no stdio buffer. `open` and `write` are made again on `EINTR`, and a partial `write` continues after the bytes it wrote, so no byte is written twice (an `EINTR` after `close` is not an error: the descriptor is released). Returns 0 or the errno. |
| `mochi_fsync_path` (`fsyncPath`) | `fsync` (`fcntl(F_FULLFSYNC)` on macOS) of a file or directory by path; Lean's runtime has neither. Made again on `EINTR`. The holder's ring reservation (`docs/link-protocol.md` §8, "a host crash never reuses an offset") is what this is for. |

## What the link trusts beyond this code

1. **Tailscale and the operating system.** Who may reach a host's daemon is
   `tailscale whois` (`mosshi allowed IP`; `tools/cove_link_allow_test.sh`
   checks the decision against a stand-in `tailscale`, not against Tailscale).
2. **The harnesses:** Claude Code, Codex and opencode. L2's commit point is a
   hook the harness chooses to call.
3. **Cove's renderer:** the Godot app and kitty.

## Test drivers (not shipped)

`spec/LinkShimTest.lean` (`lake exe linkshim_test`), `CoveLink/TestRelay.lean`
reached through `mosshi selftest relay`, the daemons' loss injection
(`COVE_LINK_TEST=1`, `COVE_LINK_TEST_LOSS`), and everything under `tools/`.
`tools/link_check.py` is the brute-force checker of the statements in
`spec/Mochi/Link/Spec.lean`; it is a second opinion about the model, and
nothing depends on it at run time.

Three of the scripts check this project's own claims rather than its behaviour,
so that a promise written down is a promise something fails on:
`tools/tcb_files_check.sh` (this document's list of trusted files is the set of
trusted files), `tools/sync_check.sh` (what mosshi vendors from Mochi still
matches Mochi) and `tools/readme_check.sh` (the README's commands name things
that exist and that the program accepts).
