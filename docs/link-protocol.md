# mosshi, the Cove link: a native protocol for remote sessions

**Name.** Kiran named the ssh replacement **mosshi** (2026-12-12). The program
is `mosshi`; its Lean modules (`CoveLink.*`, `Mochi.Link.*`), its state
directory (`~/.cache/cove-link`) and this document's
protocol terms (the Cove link, `linkd`) keep their names for now, so an
existing install's sessions and allowlist carry over.

- `mosshi attach HOST [--session S] [--predict M] [-- cmd...]`: a session on
  HOST over the link. HOST's address comes from its `mosshi ADDR[:PORT]` line in
  `~/.config/cove-remote/hosts` (`link` is read too), else HOST's name. A bare
  `mosshi attach X` attaches to the session held on this machine named X when
  there is one (the low-level form the tests use).
- In the Cove, a new remote termling takes mosshi when its host has a `mosshi`
  line and its daemon answers within 3 s, and ssh otherwise (`cove-remote`, in
  `go/cove-remote/linkcarrier.go`). A session that started over ssh stays on ssh.
- `mosshid`: the host daemon (`mosshi daemon`), bound to the host's tailnet
  address; who may connect is `~/.config/mosshi/allow` (else the pre-rename
  `~/.config/cove-link/allow`, so an existing install keeps working). Installed per user,
  without system configuration, by `tools/mosshi/mosshid-install.sh` (a launchd
  agent on macOS, a `systemd --user` unit on Linux; on NixOS the binary is
  pointed at a Nix glibc kept by an out-link).
- A termling on mosshi reads `name  @ HOST ⇄ mosshi` on its nameplate, and its
  meta file (`/tmp/cove/remote/SESSION.json`) says `"carrier": "mosshi"`.

**Status.** This is revision 2. Kiran reviewed revision 1 (board item D2, change 80) on 2026-12-08. Her answers, and what they changed:

- **Timers, the grace period and real-time bounds** are now in the model.
- **Client crashes and restarts, and host daemon restarts**, are now in the model.
- **Tailnet Lock: on.**
- **Everything in Lean, no Go.** §7 lists what stays outside Lean and why.
- **UDP from the start.** It is not added to a TCP design later.
- **Lifecycle questions.** Her questions about hibernation, sleep, resuming sessions, a killed session and starting a terminal herself are answered in §5.
- **Accepted as proposed:**
  - the hooks;
  - automatic account switching;
  - the grace period;
  - the order of work.

The statements are in `spec/Mochi/Link/Spec.lean`, and since L1 every one of them is proved (definitions in `Defs.lean`; proofs in `Send.lean`, `Life.lean`, `Stream.lean`, `Timed.lean`; standard axioms only). `tools/link_check.py` still runs the statements on random schedules, as the regression check for changes to the model.

## 1. Goals

1. **Roaming sessions.** A session is named by its id, not by a connection. It survives a change of network, the laptop sleeping, the host hibernating, Cove restarting and the host daemon restarting.
2. **One link per host pair.** It is a single UDP flow that carries many sessions, each with its own credit and round-robin turns. A slow viewer stalls only its own session.
3. **Exactly-once, in-order delivery** across drops, duplicates, reorders, delays and restarts, with a bounded buffer and a real-time bound once the network is good. When bytes really are gone, the receiver gets an explicit gap, never a silent skip.
4. **A typed layer for AI agents:**
   - events in place of screen scraping;
   - a send that acknowledges *submission*;
   - typed answers to permission prompts;
   - automatic account switching.
5. **One delivery core shared with `mochid`.** A request carries an idempotency key, and the server records the key together with its effect.
6. **No cryptography in our code**, and **no Go**: the link is written in Lean.

## 2. Threat model and security

The trusted computing base (TCB) for security:
- WireGuard, run by Tailscale;
- the OS on each host;
- Tailscale's control plane, but only for the first enrolment of each node, because **Tailnet Lock is on**. With Tailnet Lock, a node's key counts only once a trusted node has signed it, so the control plane cannot introduce a rogue peer. Turning it on is a one-time step on Kiran's devices (board item L5).

How the link protects itself:
- It binds only to the host's tailnet address.
- It authorizes each new peer address with `tailscale whois --json`, then caches the answer. The address must belong to Kiran's user and to a node on the allowlist.
- On the host, clients reach the daemon through `0700` Unix sockets, and the daemon checks the peer's uid.

Frames that are replayed, duplicated or reordered are harmless by construction: offsets make them idempotent, and the model proves this. That protects against the network's own mistakes. Against an attacker, the protection is WireGuard, which rejects replayed packets before they reach us.

ssh is used only to bootstrap (installing or upgrading `mosshi` on a host) and as a fallback for a host without Tailscale. In fallback the same frames travel over ssh's stdio.

**Should we write our own handshake?** No. It would mean doing cryptography in our own code, and the research behind revision 1 still holds:
- **Lean-native verified cryptography** covers ML-KEM and SHA-3 (SymCrypt via Aeneas; [MSR, 2026](https://www.microsoft.com/en-us/research/blog/verifying-rust-cryptography-in-symcrypt-from-standards-to-code/)). It does not cover the X25519, ChaCha20-Poly1305 and BLAKE2s that a Noise handshake needs.
- **HACL\* and Noise\*** are verified in F\*, not Lean.
- **WireGuard** has a computational proof of the whole protocol ([Lipp, Blanchet, Bhargavan, EuroS&P 2019](https://hal.archives-ouvertes.fr/hal-02396640)).

A Noise handshake we put together ourselves would grow the TCB and come with a weaker argument than WireGuard's.

## 3. Protocol

**Carrier.** UDP, one socket per daemon, on the tailnet.
- **Size.** A datagram carries at most 1200 bytes of frames, inside Tailscale's 1280-byte MTU. Several small frames are packed into one datagram.
- **Header.** Every datagram starts with `[link id u64][seq u32]`. The link id is random and fixed by `HELLO`.
- **Roaming.** Over the tailnet the addresses rarely change, but the host always replies to the newest authorized source address for the link, so roaming needs no extra work.
- **Congestion.** An AIMD (additive increase, multiplicative decrease) window over the whole link, plus pacing. It only delays turns and never changes what is delivered, so no statement depends on it.
- **No TCP.** The ssh fallback carries the same frames over a byte stream.
- **What the model assumes.** That datagrams may be dropped, duplicated, reordered or delayed, which is exactly what UDP does.

**Layers.**
- **Link.** `HELLO {host, daemon incarnation, client incarnation}`. `PING` and `PONG` give the RTT that local echo prediction uses.
- **Session.** Named by its id in the host's durable session table (§5).
- **Streams.** Each session has three:
  - `in`: keystrokes and resizes. Reliable.
  - `ctl`: typed agent events and commands. Reliable, with the host-to-client direction kept on disk (below).
  - `out`: terminal output. Graced.

**Frames.**
- `DATA lo off bytes`: bytes at absolute offset `off`. It also says "nothing before `lo` is buffered any more", so a receiver behind `lo` learns of the gap from the same frame that brings the next bytes.
- `ACK inc next`: client incarnation `inc` holds every byte before `next`. The same frame acts as a keepalive and, on reconnect, as the resume request.
- `CREDIT n`: grants the sender `n` more frames for a session.
- `OPEN`, `CLOSE`, `ATTACH`, `DETACH`, `RESTART`: the session lifecycle.

**Sender.**
- **The ring.** The sender keeps a ring of the last `cap` bytes (8 MiB for `out`).
- **Files.** The ring is a file, so it survives a crash of the daemon process. A daemon restart therefore loses only volatile state:
  - which incarnation is acking;
  - the last ack;
  - the timers.
- **Acks don't shrink the ring.** They say which bytes the sender may trim once the ring is full. That way a fresh attach can still replay the ring's history.
- **When the ring is full and its oldest byte is unacked:**
  - a reliable stream blocks its writer. The daemon stops reading the pty, so the program is held back the way a real terminal holds it back.
  - a graced stream drops the oldest byte, but only once the client has been silent for `grace` (30 s). The client later sees that drop as an explicit gap.

**Receiver.**
1. It first skips to `lo`, delivering a `gap` event if it had to skip.
2. It takes bytes only if they cover `next`.
3. It drops duplicates.

Datagrams that belong to one retransmission are reassembled in the credit window before step 2. In the model, such a burst is one frame. Proving that the reassembly code refines that frame is part of the implementation work (L3).

**Time.**
- **The two timers.** The sender's retransmit timer and the client's ack timer both fire at least every `rto`. The model uses a fixed `rto`, so in the implementation that bound is the cap on the RTO it adapts from measured RTT (1 s). The ack timer doubles as the keepalive.
- **The clocks count sleep where they can.** D6 keeps clocks out of the C shim, so the link uses Lean's monotonic clock:
  - **macOS:** that clock counts sleep (`CLOCK_MONOTONIC_RAW`). A sleep shows up as time passing with nothing running, which is the model's `freeze` step.
  - **Linux:** it does not count a suspend or hibernation. The time a host spent asleep is lost to the timers, which then fire one `rto` after resume rather than at once. That only delays work, and it never drops output early: grace counts only time awake. Using wall-clock jumps to detect a suspend, in Lean, is an L3 follow-up.
- **After a freeze**, both timers are overdue, so they fire at once.
- **Statements proved about time** (§8 lists them all):
  - `latency`: once the network delivers within `d`, everything written before is delivered after `2·(rto + d)`.
  - `good_no_loss`: a client that keeps acking never loses output.
  - `no_stall`: a sleeping client never stalls an agent's program for longer than `grace`.

**The `ctl` stream, host to client.** It is an append-only event log on disk on the host, so its retention is disk space, not memory.
- After a week, or past 64 MiB, the log is rotated behind a snapshot of each session's current state: status, the open permission prompts, the usage.
- A client that comes back after a rotation gets a gap, then the snapshot.
- An agent's hooks therefore never block on a Mac that has been asleep for days.

**Scheduling.**
- **Priority.** `in` and `ctl` frames go before `out`.
- **Fairness.** Ready sessions (those with data and credit) take turns round-robin.
- **A session without credit is not ready**, so a viewer that stopped reading holds up nobody.

## 4. The agent layer

**Typed events.** Each harness gets an adapter on the host. It turns that harness's mechanisms into `{session, seq, harness, kind, at, payload}` events on `ctl`, with no screen scraping. The sources:

| Event | Claude Code (hooks) | Codex (app-server) | opencode (server) |
|---|---|---|---|
| turn started / ended | `UserPromptSubmit` / `Stop`, `StopFailure` | `turn/started`, `turn/completed` | `session.status{busy}` / `session.idle`, `session.error` |
| waiting for input | `Stop`, `Notification{idle_prompt}` | `thread/status/changed` | `session.idle`, `question.asked` |
| permission prompt | `PermissionRequest`, answered `allow`/`deny` | `item/*/requestApproval`, `availableDecisions` | `permission.asked`, answered by `/permission/{id}/reply` |
| usage / limits | statusline `context_window`, `rate_limits` | `account/rateLimits/updated` | `step-finish` parts (tokens) |
| compaction | `PreCompact`, `PostCompact` | `contextCompaction` item | `compaction` part, `session.compacted` |
| tool calls | `PreToolUse`, `PostToolUse` | `item/*` | `tool` parts (`running`, `completed`, `error`) |

Kiran accepted the hooks as proposed. A hook is one line in the harness's configuration, `mosshi hook <event>`, which reads the hook's JSON from stdin.

**Typed send with a submission acknowledgement.** The Mac sends `SEND {msg_id, text}`. The adapter records `injected` in a table on disk, then submits the text:
- **Codex** (L6, checked against Codex 0.174). The Codex TUI runs on a shared background app-server per `CODEX_HOME`, which speaks JSON-RPC over a WebSocket on a Unix socket (`codex app-server proxy` relays it over stdio, so no C shim is needed). The adapter is one more client of the same daemon.
  - **Finding the thread.** `mosshi codex start` creates the session's thread (`thread/start` in its cwd) and records the thread id and `CODEX_HOME`. The terminal then runs `codex resume <thread>`, so the TUI shows every turn, whoever started it. The same `codex resume` is how a session is restarted or resumed (§5).
  - **The send.** It records `injected` (the same table and `deliver` as Claude Code), then calls `turn/start` with `clientUserMessageId = cove:<session>:<msg_id>`. On a busy thread, `turn/start` joins the active turn, so `turn/steer` is not needed. The reply is the acknowledgement: the message is marked `submitted` (`commit`, the model's `submit` step). The user message the thread keeps carries that id as `clientId`. That is durable evidence the message was taken, and a retry checks the thread's history first, so it never sends a message twice.
  - **A failed call.** The adapter does not fail a message as soon as a call breaks. It reconnects, waits, and reads the history. If the id is there, the message is `submitted`; otherwise it is `failed` (`fail`).
  - **What is trusted.** Without hooks, one thing is trusted: a `turn/start` whose connection died either shows up in the history within that wait or never runs. Once Kiran has approved the `mosshi` hooks in Codex's hook review (board item D11), the `UserPromptSubmit` hook blocks a failed message just as with Claude Code, and nothing beyond the hook is trusted.
  - **Typed events.** `mosshi watch` rejoins the thread (`thread/resume`) and maps notifications to typed events: `turn/started`, `turn/completed`, `thread/status/changed`, approval requests, `account/rateLimits/updated` (usage), and `thread/compacted`. Anything else becomes `unknown`, with the raw method kept.
  - **Accounts.** Accounts are `CODEX_HOME` directories, each with its own daemon. Switching restarts the session under the next home, with `codex resume`.
- **opencode** (L7, checked against opencode 1.18.18). Each account (`XDG_DATA_HOME`, where opencode keeps its credentials) has its own server, `opencode serve` on 127.0.0.1, which `mosshi` starts on demand.
  - **The session.** `mosshi opencode start` creates the session in the project of its directory (`POST /session?directory=…`, titled `cove <session>`). The terminal runs `opencode attach <url> --session <id>` (`cove-opencode.sh` on the kitty branch), so the TUI shows every turn, whoever started it.
  - **The send.** It records `injected`, then sends `POST /session/{id}/prompt_async` with the message's own id. That route's turns are the ones the 1.18 TUI shows; the newer `/api/session/{id}/prompt` exists, but its turns don't appear there. The 204 is the admission, so the message is marked `submitted`.
  - **A retry.** The id is a function of the session, the `msg_id` and the time it was recorded, in opencode's ascending id form, so a retry asks for that message first (`GET /session/{id}/message/{mid}`: 200 taken, 404 not) and only then posts it. A failed post works as for Codex: wait `settleSec`, then let the session decide. The trusted assumption is the same: a post whose reply was lost either shows up in that wait or never runs.
  - **Typed events.** `mosshi watch` follows `GET /event?directory=…` and keeps the session's events. The mapping is in the table above; streamed text and the session's metadata are skipped.
  - **The contract test** (`tools/adapter_contract.sh opencode`) runs on a server of its own with a small model (`COVE_OPENCODE_MODEL`). It checks the acknowledgement, a retry, a retry after a lost acknowledgement, a send into a busy session, exactly one copy of the message in the session, the typed events (including a permission prompt), and that `opencode attach` shows the session.
- **Claude Code:** the adapter types the text into the pty. Here the commit point is the `UserPromptSubmit` hook (`mosshi hook UserPromptSubmit`), which works like this:
  1. It takes the lock on the table.
  2. It matches the prompt to a `msg_id`.
  3. If the message is still `injected`, it writes `submitted`, fsyncs, and lets the prompt through.
  4. If the message is `failed`, it blocks the prompt.
  5. A prompt that matches no live `msg_id`, such as text Kiran typed herself, is always let through.

  The fsync before the hook answers is what makes `submitted` survive a host crash.

  Built in L2: `spec/CoveLink.lean` runs the pure table functions of `Mochi.Link.Adapter` under the table's lock. Their lemmas (`deliver_step`, `hook_step`, `expire_step`) show each function is the matching step of the model in `Spec` §3. `tools/cove_link_test.sh` tests the program end to end, including the tolerant mapping and the fallback. `tools/adapter_contract.sh claude` passes against Claude Code 2.1.340, `tools/adapter_contract.sh codex` against Codex 0.174, and `tools/adapter_contract.sh opencode` against opencode 1.18.18. A message started through Codex's app-server reaches the thread's history in about 0.3 s, whether the thread is idle or in a tool call. `mosshi` waits 5 s (`settleSec`) before trusting the history, on a retry or after a lost reply. The contract test also checks that a retry after a lost acknowledgement reaches the thread exactly once.

On timeout, the adapter marks the message `failed{unsubmitted}`, clears the input box, and reports. Every message therefore ends as exactly one of `submitted` or `failed`, and a failed message is never acted on later. A host crash loses the input box but not the table.

**Harness versions: no adapter is pinned to one** (Kiran's rule). Claude Code, Codex and opencode change their hooks, app-server methods and event fields often. Each adapter is split in two:
- **The typed core, in Lean and proved:** the state machine over typed events. This covers the message table, the commit point and the exactly-once statement. It never sees JSON.
- **The mapping from JSON to events, outside the proofs.** All tolerance for version changes lives here.

The mapping follows three rules:
1. **It parses defensively.** An event name it does not know becomes kind `unknown`, with the raw name and payload kept. A field it does not know is passed through in the raw payload. A missing or ill-typed field the core does not need is ignored. Nothing in a harness's output is fatal: a hook always answers, and an unparseable input is recorded as `unknown` and let through. The only case that blocks a prompt is the one the core decides, a `failed` message.
2. **It probes at session start.** It records the harness's version and the shape it speaks:
   - Claude Code: `claude --version`, plus whether the hook payload carries the fields the commit point needs (`prompt`);
   - Codex: `codex --version`, and the app-server's `initialize` reply, including whether `turn/start` and `turn/steer` exist;
   - opencode: the server's version and its routes.

   If the typed path does not match, the session falls back to the plain pty path: typing into the terminal and reading the screen, which is what Cove does today. The fallback is reported as a `ctl` event, `adapter/degraded {harness, version, reason}`, which shows on the board. It is never a failure. On that path a send's status is `typed` rather than `submitted`: the text was typed, but nothing confirmed that the harness took it. The exactly-once statement covers only the typed path, and the board says which path each session is on.
3. **A contract test per harness runs against the installed version.** Each one is run by `tools/adapter_contract.sh <harness>`. It starts the real harness in a scratch directory and checks the things the core depends on:
   - the events it relies on arrive with the fields it reads;
   - a typed send is acknowledged;
   - a blocked prompt stays blocked.

   It runs on every harness upgrade, including automatic upgrades; the census triggers it when the version reported at session start changes. It also runs before an adapter change lands. A break then shows up as a failed test and a `decide` item on the board, not as a stuck agent.

**Automatic account switching** (accepted). Each session runs under a profile:
- Claude Code: `CLAUDE_CONFIG_DIR`;
- Codex: `CODEX_HOME`;
- opencode: a separate server.

When a usage-limit event arrives (`StopFailure{rate_limit}` or `rate_limits`), the census:
1. picks the next profile that has allowance left;
2. restarts the session under that profile, resuming the conversation;
3. sends "continue" through the typed send, which is acknowledged.

Each switch appears as a `ctl` event and on the board. Credentials never cross the link.

## 5. Session lifecycle (Kiran's cases)

The host keeps a durable table of sessions. Each row holds:
- the id;
- the command and cwd;
- the harness and the conversation id, taken from `SessionStart`;
- the profile;
- `run`, the count of program starts;
- `life`: `running`, `exited` or `stopped`;
- `auto`.

A session keeps its id and its stream offsets for its whole life. A restart is a new `run` whose output continues on the same `out` stream after a "restarted" marker, so the scrollback stays in one piece. The Lean statements are in `Spec` §5.

**The Mac sleeps.**
- Nothing on the host stops. After `grace`, the host stops holding programs back: the `out` streams begin dropping their oldest unread bytes, and `ctl` keeps writing to disk.
- On wake:
  1. The client's timers fire.
  2. It sends `ACK inc next` for each stream.
  3. It receives the rest, or a gap followed by the newest output.
- Cove repaints from the ring.

**The host hibernates** (an AWS hibernate, or the MBP sleeping).
- Processes are frozen and come back as they were. In the model this is `freeze`: time passes and nothing runs.
- On resume:
  1. Tailscale reconnects.
  2. The daemon's overdue timers fire.
  3. The streams resume.
- No lifecycle step happens and nothing restarts.

**The host stops or reboots** (an AWS stop/start, a reboot, a power loss). The programs are gone.
- At boot, every session that was running becomes `stopped`.
- Sessions with `auto` set (agents, by default) restart as a new run:
  - Claude Code: `claude --resume <conversation id>`;
  - Codex: `codex resume <id>`;
  - opencode: `opencode --session <id>`;
  - shells: a fresh shell in the same cwd.
- The rings are files, so the scrollback from before the reboot survives up to the last page writeback. Whatever was lost shows up as a gap.

**The program is killed** (`pkill`) or exits while the host is up.
- The session becomes `exited`, and Cove shows its termling as stopped, with a Restart button. `cove restart <session>` on the host does the same.
- Restart resumes the conversation, as above.
- Whether a kill should also restart automatically is a new question for Kiran (board item D5). My proposal is no, because a kill is usually deliberate.

**Cove crashes or restarts on the Mac.**
1. The new client is a new incarnation.
2. It lists the host's sessions over the link and reattaches each one.
3. Each session replays from its ring.

The statements cover this case. The new client sees an explicit gap over whatever only the old client had, then exact bytes.

**The host daemon crashes or is upgraded.**
- The pty holders and the rings survive. Each session's pty is held by its own small process, `mosshi hold`, and the ring is a file.
- The new daemon reattaches to the holders and resumes every stream. The model proves nothing is lost.

**Kiran starts a terminal herself.** Two cases:
- **In a shell she opened on the host:**
  - `cove new [cmd]` starts a session in the table. The board picks it up and shows a termling for it, which counts as adoption.
  - `cove attach <session>` opens any existing session as a viewer.
  - Without `cove new`, a plain `claude` in a plain shell is not under Cove, so Cove cannot type into it. If its hooks find no `COVE_SESSION`, they still report events, as read-only events for an unknown session.
- **Inside a Cove shell termling:** starting `claude`, `codex` or `opencode` turns that same session into an agent session. Its `SessionStart` arrives with `COVE_SESSION`, and the session keeps its id.

## 6. The shared core with `mochid`

Exactly-once delivery covers a connection's whole life, including reconnects and daemon restarts. Effects take one more step: the server records the request's key with its effect, atomically and durably. That step is `Idem.handle_twice`, which is proved. Two things are instances of it:
- **`mochid`'s landing.** `Remote.land_twice` is the instance, with the store as the record.
- **The adapter's message table.** Its durability uses the same proved log (`acked_survives`).

`mochi land --remote` travels over the link as a forwarded connection (L4, §8): `mosshi forward` carries `mochid`'s HTTP connection on a session's reliable streams. The link delivers the request's bytes once; `land_twice` makes a retried landing (a reply lost with its connection) land once. Stating the landing as an instance of `Idem.Lawful` for every landing waits on D17: `land_twice` has one exception, a workspace that P4 rewrote.

## 7. Everything in Lean: what stays outside, and why

The whole link is a single Lean program, `mosshi`, with these subcommands:

| Subcommand | Role |
|---|---|
| `daemon` | the per-host daemon |
| `hold` | the pty holder, one per session |
| `attach` | the client that a termling runs inside kitty; replaces `cove-remote attach` |
| `hook` | the harness hooks (L2; `--harness codex` for Codex's) |
| `send`, `status`, `fail`, `expire`, `probe` | the typed send over the durable message table (L2, L6) |
| `codex start`, `watch` | a Codex session's thread in its app-server, and its typed events (L6) |
| `new`, `restart`, `attach`, `ls` | the commands Kiran uses on the host |

The protocol's state machines are the Lean definitions that the statements are about. Echo prediction moves from `predict.go` to Lean.

Lean's runtime already provides UDP, timers, signals and processes, through libuv (`Std.Internal.UV`, Lean 4.34). That API is marked internal, so the link wraps it in a single module.

Outside Lean:
1. **A small C shim** for the system calls Lean does not expose: `spec/c/cove_link.c`. It is trusted; the lead decided D6 on 2026-12-09. The contracts are in `docs/TCB.md` ("mosshi"), and `lake exe linkshim_test` exercises every function. It covers:
   - creating a pty: `posix_openpt`, `setsid`, `TIOCSCTTY` and `TIOCSWINSZ`;
   - raw terminal mode for `attach`;
   - Unix sockets with peer uid checks;
   - the daemons' UDP sockets, a write that never blocks, and `poll` with a wake pipe (added for L3's keystroke latency, 2026-12-10).
   It reuses `mochi_fs.c` for `flock` and `fsync`.
2. **Tailscale and the OS.**
3. **The harnesses:** Claude Code, Codex and opencode.
4. **Cove's renderer**, meaning the Godot app and kitty. Cove itself is unchanged. On the Mac, it runs `mosshi attach` in a termling where it runs `cove-remote attach` today.

Nothing else needs to stay outside. Go leaves entirely once version 1 replaces `cove-remote`.

## 8. What is proved, checked and trusted

**Proved** (L1), with standard axioms only (`lake build MochiLinkSpec`, `#print axioms`):
- **Stream:**
  - `reliable_exact`, `delivered_agrees`, `reliable_no_loss`;
  - `lost_after_grace`, `no_stall`;
  - `ack_sound`, `buffer_bounded`, `out_monotone`, `timers_bounded`;
  - `latency`, `good_no_loss`, `good_live`.
- **Mux:** `rr_wait`, `credit_bounded`.
- **Send:** `submitted_sound`, `failed_sound`, `accepted_nodup`, `no_vanish`.
- **Lifecycle:** `ids_unique`, `reboot_resumes`.
- **Shared core:** `Idem.handle_twice`.
- **Already in Mochi:** `Remote.land_twice` and `acked_survives`.
- **Implementation (L3, so far):**
  - The wire codec (`Wire.lean`). Every frame decodes back from its encoding whatever follows it (`decode_encode`), and a datagram decodes to exactly its header and frames (`unpack_pack`). Grouping frames into datagrams keeps each one within its byte budget (`group_fits`). Decoding is total, so garbage is rejected.
  - The engine (`Impl.lean`). The daemon's sender keeps only the ring and its receiver emits events. They refine the model: `write_refines`, `recvAck_refines`, `resend_refines`, `recvData_refines`.
  - A retransmission sent as consecutive chunks, received in order, is the model's one frame (`recvData_chunks`). This is the in-order half of the reassembly obligation; out-of-order reassembly comes next.

How the proofs work:
- **Safety** follows from a single inductive invariant (`SInv`). It says every offset below the sender's `lo`, and below the `lo` carried by any data frame on the wire, is *gone*: it was dropped, delivered to this incarnation, or had by an earlier one.
- **`latency`** uses a three-phase invariant (`Lat`):
  - the receiver already has everything; or
  - the sender knows the current incarnation and its retransmission is due in time; or
  - the current incarnation's ack is on its way in time.
- **`good_no_loss`** uses `Hear`: after the first ack of a good period, the next one always arrives within `rto + d`.

**Tested over real UDP:** `mosshi selftest udp <bytes> <loss%>` runs the proved engine and codec over two sockets on 127.0.0.1. Datagrams are dropped at the given rate, and half that rate again are duplicated. Every byte arrives in order, exactly once, with no gap: 1 MB at 0%, 10% and 20% loss, 200 KB at 40%, 50 KB at 60%. 1 MB takes 0.8 s with no loss.

**Held sessions, on one host:** `mosshi hold <session> [--cwd D] [--size RxC] -- <cmd>` runs the program on a pty through the C shim. Its output goes into the proved sender's ring (`graced`, 8 MiB), and clients are served on a Unix socket `$COVE_LINK_DIR/<session>/sock` (mode 0600; a peer with another uid is refused). `mosshi attach <session>` is the local client:
- it puts the terminal in raw mode, then replays the ring and follows live output;
- it sends keystrokes as the client's input stream, received by the proved reassembler (`Reasm.RS` over `IRx`), so each reaches the program once and in order;
- it sends the terminal's size when it changes;
- `Ctrl-]` then `d` detaches, and `Ctrl-]` twice sends one `Ctrl-]`.

Both sides use the link's frames over the socket, each message a 4-byte length plus a packed datagram (`frameMsg`/`takeMsg`, proved: `takeMsg_frameMsg`). The stream is the same one ssh will carry. Two frames are new: `resize` and `exit`. The exit code reaches every client, `info.json` records it, and the holder stops once the program has exited and nobody is attached. `mosshi ls` lists sessions; one whose holder is gone shows as "lost". The test is `tools/cove_hold_test.sh`. It checks one holder per session, keystrokes, detach, a reattach that replays 20000 lines in order exactly once, `--size`, the exit code and `ls`.

**The ring as files, and streams that survive a lossy carrier** (`Ring.lean`, `CoveLink/Hold.lean`):
- **The ring runs over bytes.** `BTx` is the engine over a `ByteArray` (the `Array UInt8` engine cost 8 bytes per byte). It is proved the same as `ITx`, and so as the model's sender (`write'_toI`, `recvAck_toI`). A slice of the ring is a model `send` frame (`slice_sendable`), and a burst received in order is its one frame (`burst_recv`).
- **Only bytes go on disk.** In every reachable state `lo = hi - cap` (`lo_eq`). The holder appends output to 1 MiB segment files (`ring/<k>`, byte `o` at position `o % S` of segment `o / S`) and deletes a segment once it is below `lo`. Reading back the segments gives exactly `written.drop lo` (`recover_held`), and the rebuilt engine is the model's state after `daemonRestart` (`recover_rel`).
- **A new holder of the session continues the stream.** After a holder crash or a restart, it replays the old run, then a "restarted" line, then the new run, at the same offsets.
- **A host crash never reuses an offset.** Before any byte at or past `R` reaches a client, the holder moves `R` 1 MiB on and fsyncs it, with the boot id. On a new boot, a tail the disk lost is written as NULs up to `R`, which terminals ignore. On the same boot the page cache holds every byte, so nothing is padded.
- **Nothing assumes the socket is reliable.** Out: the holder sends each client ring slices with go-back-N, up to 1 MiB past its ack and back to the ack after `rto` without progress. That is the retransmit timer and the flow control: a client that stops reading holds up only itself. In: `attach` keeps keystrokes in a reliable `BTx` ring and resends from the holder's ack every 300 ms; the holder reassembles them (`Reasm.RS`, as `attach` does for output: the daemons reorder) and acks them. With only the in-order `IRx`, a bulk upload got one chunk in per retransmission round.
- **Tested:** `tools/cove_ring_test.sh`. Through `mosshi selftest relay`, which drops, duplicates and reorders whole messages, at 20% and 40%: keystrokes reach the program once, and 50000 lines of output arrive in order, once. Also: a kill -9 of the holder and a new run, a simulated reboot that lost the tail, and 20 MB through the 8 MiB ring (9 segments kept).

**Reassembly** (`Reasm.lean`, proved): the receiver keeps frames that arrive ahead of `next` (up to 4 MiB) and applies them once `next` reaches them. `push_frames`: what it does is the engine receiver applied to frames it was given, each either the frame just received or one stashed earlier, with exactly their events. So it is the model's receiver with the network delaying those frames, which the model allows. `stash_ahead`: what stays in the stash is ahead of `next`.

**The link over UDP** (`CoveLink/Link.lean`): `mosshi daemon` on the host and `mosshi linkd HOST` on the Mac. `linkd` starts on demand: `mosshi attach --host HOST [--create] SESSION [-- cmd]`.
- **The daemons only relay.** A channel's frames cross with `sess` set to the channel. The daemons hold no stream state, so they are part of the network of the model: they may drop, duplicate, reorder or delay frames, and crash. The streams' ends are the holder and `attach`, and the statements are about them, end to end.
- **Mux.** Each sender turn takes one frame from the channel `Mux.pick` chooses among the ready ones, then moves the pointer past it: that is `Mux.schedule`, so `rr_wait` holds of it. Credit is the model's `Credit` guard (`credit_bounded`). The receiver grants by frame index (`mark c n` starts each run of a channel's frames in a datagram), so a frame lost on the way does not leak window.
- **Channels, pacing, recovery.** New frames: `opn` (open a channel on a session, JSON spec), `cls` (closed, and why), `rpt` (the receiver's datagram report, for AIMD pacing), `mark`. Queues are short (about 100 ms at the current rate), so a retransmission never waits behind seconds of backlog. The holder runs Reno-style congestion control per client (slow start; one cut per loss episode, NewReno partial-ack resends) with a retransmit timer of 2·srtt + 50 ms, capped at the model's `rto`.
- **Authorization.** The daemon binds only to the host's tailnet address and authorizes each new source address with `tailscale whois`: this node's own user by default, or `~/.config/cove-link/allow` (`user LOGIN`, `node NAME`). A tagged node must be listed by name. `--allow-any` exists only for tests (`COVE_LINK_TEST=1`).
- **Restarts.** A daemon restart shows as a new incarnation in `hello`; `linkd` reopens its channels and the streams resume from their acks. The holder keeps each attach incarnation's input receiver for its lifetime, so a reconnect never delivers a keystroke twice. A dead `linkd` is restarted by `attach`, which reconnects for up to a day.
- **Tested:** `tools/cove_link_udp_test.sh`, over real UDP on one machine with 10% of datagrams dropped and 5% duplicated by both daemons (a test-only switch):
  - a session created through the link, keystrokes once;
  - 300000 lines (2 MB) in order, once, in 14–16 s (6 s in an earlier run; 14 s on the box with both the build before L3's keystroke changes and after);
  - the host daemon `kill -9`ed and restarted mid-session;
  - `linkd` killed;
  - 10 sessions at once on one link, each exact.

  At 2% loss the 2 MB arrive in under 4 s; without loss, in about 1 s.
- **Two hosts:** the same tests pass between two network namespaces on the box (`tools/cove_link_netns.sh`: veth, netem 10 ms each way and 1% loss, `BIND=10.77.0.1 HOSTNS=covehost CLIENTNS=coveclient`), at 0% and at 10% injected loss (2 MB in 2 s and 16 s).
- **Descriptors have one closer.** A channel's (and a holder client's) socket is closed only by its reader task, after its writer has stopped; anyone else ends it with `shutdown` (`cove_fd_shutdown`, in `docs/TCB.md`). A `close` from another task would let the number be reused under a blocked reader, which then reads a new channel's bytes. On Linux a `close` also does not wake that reader.
- **Cove** (`cove-remote attach`, kitty branch `link-l2`): for a host in `COVE_LINK_HOSTS`, attach execs `mosshi attach --host`. It stays on ssh when `mosshi reach` gets no answer from the host's daemon in 3 s, for a session that already ran over ssh, for viewers and hot upgrades, or without `mosshi`.

**Storm test** (`tools/cove_link_storm.sh`, 2026-12-10, on the box between the namespaces, 10 ms each way): 40 sessions through `cove-remote attach`, typing every 250 ms. The network is blackholed (netem 100% loss both ways) for 20 s, also during typing, then restored. ssh is today's `cove-remote` (its one mux connection per host) over a private sshd; the link is the same `cove-remote` with `COVE_LINK_HOSTS`.

| | ssh | link |
|---|---|---|
| handshakes after the outage | 1 | 0 |
| recovery after restore: median / max | 0.66–1.30 s / 0.66–1.30 s (3 runs) | 0.13 s / 0.17 s |
| keystrokes lost / repeated / out of order | 0 / 0 / 0 | 0 / 0 / 0 |
| output missing / repeated | 0 / 0 | 0 / 0 |
| keystroke round trip: median / p95, first build | 20.7 / 21.2 ms | 23.5 / 25.9 ms |
| keystroke round trip: median / p95, now (3 runs) | 20.6–20.8 / 21.0–21.8 ms | 21.0–21.1 / 21.7–22.1 ms |
| keystroke round trip, 1 session | 30.5–31.4 ms | 20.3 ms |

The link's setup was 1 link plus one `reach` datagram per attach.

**Keystroke latency** (L3, 2026-12-10). With one session the link adds 0.3 ms to the network's 20 ms (ssh: 10 ms). The first build lost about 3 ms when 40 sessions type at the same instant: each daemon handled the burst one session at a time, through thread hand-offs and the link's one lock. Traced per hop (`COVE_LINK_TRACE=DIR`: timestamps kept in memory and written by a task of their own; holder 0.05 ms, attach 0.02 ms), then changed, with the pure `LinkSt`, mux and codecs (and so their proofs) unchanged:
- **UDP on the shim** (`cove_udp_*`): a datagram is one system call in the calling thread, not a hand-off to libuv's loop thread and back.
- **Direct local writes.** A frame for a channel (daemons) or a message for a client (holder) is written by the thread that has it, without blocking (`cove_fd_write_some`), whenever its writer thread is idle; only what the socket does not take goes to the writer, in order behind it.
- **One wait for many channels.** Each daemon reads its channels with 4 `poll` threads (a channel to one by its descriptor) instead of a thread each, and takes each link's lock once per round: all that was read is queued, and after a small read what is ready is sent then, outside the lock. Writes after a datagram are done outside the lock, split 4 ways.
- **State in place.** The link's state is taken out of its mutex while it is updated (`takeSt`). Read with `get` it stayed shared, and every update copied the channel array and a channel's whole queue.
- **One message back per keystroke.** In a terminal session the holder owes its input ack and sends it with the next output to that client, usually the keystroke's echo (alone after 10 ms to 50 ms if no output comes; pipe sessions ack at once). 40 sessions at once: link 20.9 ms against ssh 20.6 (3 runs each).
- **Fixed on the way.** A holder on Linux never exited after its program ended and nobody was attached: a `close` does not end a blocked `accept` there, and the process lasts as long as its tasks; the listening socket is now shut down first (the build before L3's changes fails `cove_hold_test.sh` on Linux the same way). A writer that was told to stop between its look and setting its wake-up waited forever (a client that connected and left at once); it looks again after setting it.

That closed 2.9 of the 3 ms on the box (both ends share its cores, which the link's two shared daemons feel more than ssh's one process per session). Over the real tailnet (aws-dev, separate machines) the link is faster than ssh: 3 quiet rounds of keystroke echo, link 38.0 / 42.8 / 31.2 ms median against ssh 65.9 / 82.4 / 48.7.

**Local echo prediction** (`CoveLink/Predict.lean`; `mosshi attach --predict auto|on|off|force`, passed on by `cove-remote --predict`). `cove-remote`'s mosh-style predictor, ported to Lean: typed characters are shown at once through kitty's pre-edit overlay (OSC 7766) and dropped as the real echo arrives. With `auto` it shows once three predictions were confirmed and the echo takes 20 ms or more. Until the first echo is timed, a prediction waits up to 5 s for it (with 300 ms, as first ported, a link of 800 ms round trip never confirmed one). Keystrokes are sent before they are predicted, so prediction never delays one. Proved: `wrap_output` (the host's output passes through unchanged and whole, with at most an overlay before and one after it) and `wrap_at_ground` (an overlay is only written between escape sequences). Over the tailnet at 150 ms each way: perceived echo 0.1 ms median, real echo 341 ms (ssh 349 ms).

**Kiran's cases, link against ssh, over the real tailnet** (2026-12-10; `tools/cove_link_matrix.sh`; MBP to aws-dev, `netem` on aws-dev's tailnet interface both ways; ssh is `cove-remote`'s ssh carrier to the same host). Echo: one session typing 5 keys a second for 30 s, median / p95 ms; "perceived" is with `--predict force` (the overlay shows the key at once). Recovery: 10 sessions, the network cut for 20 s, then time until every session echoes again.

| each way, loss | ssh echo | link echo | link perceived | ssh recovery | link recovery |
|---|---|---|---|---|---|
| 150 ms, 0% | 361 / 555 | 329 / 411 | 0.2 | 6.7 s | 0.31 s |
| 150 ms, 2% | 898 / 2731 | 337 / 450 | 0.2 / 0.3 | 8.2 s (810 keys lost) | 0.47 s |
| 150 ms, 5% | 1536 / 3859 | 347 / 721 | 0.1 / 0.2 | 10.7 s (1409 lost) | 0.40 s |
| 400 ms, 0% | 1227 / 4071 | 868 / 1625 | 0.2 / 0.3 | 12.4 s | 0.54 s |
| 400 ms, 2% | 1868 / 4019 | 852 / 1715 | 0.2 / 0.3 | 16.3 s (1968 lost) | 0.36 s |
| 400 ms, 5% | 2425 / 4473 (23 never answered) | 859 / 1521 | 0.1 / 0.3 | 14.6 s (2077 lost) | 0.73 s |

The link lost and repeated no keystroke in any row, and needed no new handshake after a cut; ssh needed one each time, and dropped what was typed during the cut. ssh's own predictor (`cove-remote --predict`) shows its overlay too, but at 400 ms and 5% loss it stalled with the connection (perceived 2427 ms).

**Slow links** (`RATE` caps on both ways plus 10 ms each way; 4 sessions typing, one of them printing 5 MB as base64, 6.7 MB, 8 s in): how long the burst takes, and the echo in the other three sessions meanwhile, median / p95 ms.

| cap | ssh burst | link burst | ssh echo, other sessions | link echo, other sessions |
|---|---|---|---|---|
| 1 Mbit/s | 58.5 s | 148 s | 4292 / 4642 | 235 / 927 |
| 256 kbit/s | 253 s | not done in 600 s | 2397 / 4480 | (no burst window: 575 / 2130 over the run, ssh 91 / 1566) |

Typing next to a burst stays responsive on the link at 1 Mbit/s; over ssh they wait behind the burst. The burst itself is slower on the link at 1 Mbit/s, and at 256 kbit/s it does not finish: a risk on the board (L3), with its plan. Before the fixes below, the link finished neither (it stalled for good once the burst began).

Fixed to get there (none of it in a proof; the daemons are relays and the holder's timing is not modelled):
- **Pacing.** The least rate was 2 Mbit/s, above both links, so the sender overflowed the network's queue for good. Now: 32 kbit/s at least; pings every 250 ms; a back-off when the round trip grows past twice its least plus 100 ms; loss is taken for congestion only with the round trip up (a queue overflows full), so random loss does not hold the rate at its floor; one cut per window; and reports are judged over at least 10 datagrams (at a slow rate one report covered one datagram, and the rate never moved).
- **No drops in the daemons.** A channel's queue past half its limit pauses reading its local end, which then waits in its socket's buffer, dropped, most of a burst and its retransmissions were lost, and the stream stalled behind its first hole with the keystrokes' echoes in it.
- **The holder's retransmission.** No resend while the client's own queue is not empty (it cannot have been lost); the timer backs off until a round trip is measured, and a client heard from after a second's silence (its path is back) resets it; Karn's rule drops a round-trip sample only if its own bytes were resent (dropping it at every resend, a slow link's round trip was never measured); a partial ack resends 16 KB on a short round trip and as much as it acked on a long one (packet conservation); the timer may grow to 3 s. At 10% loss on one machine this also made a 2 MB bulk 1 to 6 s (was 12 to 16 s) and a forwarded 5 MB download 7 s (was 36 s).

**The box as a real host** (D18, 2026-12-11): the box joined the tailnet (mochi-box); `cove-link-l3.service` runs the daemon on its tailnet address only, port 7767, enabled at boot, `KillMode=process` so holders outlive a daemon restart, rings under `/var/lib/cove-link/holders`. Who may connect: `~/.config/cove-link/allow`, Kiran's login (her untagged nodes) and her tagged Air by its short name; `mosshi allowed IP` answers as the daemon would, and `tools/cove_link_allow_test.sh` checks the rules against a stand-in `tailscale` (the node rule used to accept a name prefix, `m.`, so `m.evil…` got in; now the short name exactly). A dress rehearsal of the reboot on the real service, with live sessions from the MBP (`tools/cove_link_boxtest.sh`: two agent-like sessions that resume from a count file, a shell): the unit's whole cgroup killed -9, the rings' tails cut, the boot id changed, 30 s down, the unit started: every attach stayed up, each session came back with the restart marker, no ring offset reused, output in order once per run, typed lines once. The real reboot (14:41 UTC, the lead): the service came up on its own (systemd retried the bind until tailscaled had the address); every attach on the MBP stayed up through it; each session came back with the restart marker 6 s after the daemon (98 s after its last line before), the agents resumed their counts exactly, no ring offset was reused. One failure, fixed: the first line typed after the reboot was lost. The attach learned of the new holder run only from its first input ack, and dropped its input as the old run's, that line included; the holder now sends a new client its run and input position as soon as the client is ready. The simulation missed it (nothing typed before its cut); it now types before the cut and checks the first line after, and can lower the run id as a reboot does.

**A real network change** (case 3, Kiran's Air at home, `tools/cove_link_air_test.sh`, a line every 200 ms on each arm, both over the tailnet; Wi-Fi off about 35 s, then on):

| | link | ssh |
|---|---|---|
| longest gap without echo | 37.15 s | 45.62 s |
| echoing again (from the start of the run) | t = 40 s, as Wi-Fi returned | t = 49 s |
| lines lost / twice | 0 / 0 of 1180 | 0 / 0 of 1180 |
| session restarted | no | no (the outage was shorter than ssh's keepalive timeout) |
| median echo | 131 ms | 142 ms |

A switch to a phone hotspot and back (300 s; home Wi-Fi to the hotspot at about t = 14 s, back at about t = 86 s):

| | link | ssh |
|---|---|---|
| gaps without echo (each switch) | 5.2 s, 5.4 s | 6.8 s, 6.8 s |
| lines lost / twice | 0 / 0 of 1480 | 0 / 0 of 1480 |
| session restarted | no | no |
| median echo | 132 ms | 143 ms |

ssh survives too: over the tailnet both arms keep the same 100.x address across the switch, and WireGuard moves the path under them.

**A sleeping Mac** (SIGSTOP of the Mac side, a stand-in, flagged; against the box): a link silent for two minutes is closed by the host daemon, and set up again on the next datagram; each new link state has its own incarnation in its `hello`, so linkd sees the change and opens its channels again (before, the incarnation was the daemon's, unchanged, and the sessions never came back). `tools/cove_link_udp_test.sh` check 6 covers it with a test idle limit of 3 s. The 10-minute stop is not yet passing; see the board.

**40 sessions between two machines** (MBP to the box over the tailnet, direct path, ~115 ms; 40 sessions typing; 20 s outage; 6 runs, 2026-12-11):

| | link | ssh |
|---|---|---|
| echo median before the outage | 120.7-122.2 ms (mean 121.5) | 118.4-123.0 ms (mean 120.3) |
| echo median after it | 119.3-130.2 ms | 117.4-125.1 ms |
| echo p95 before | 193-206 ms | 197-403 ms |
| recovery (median per run) | 0.03-0.20 s, no new handshake | 2.95-4.50 s, a new login |
| lost / repeated | 0 / 0 | 0 / 0 |

The link's median is ~1.2 ms behind ssh's before the outage (5 of 6 runs) and on the same value in most runs, as if a fixed step were in its path: a risk on the board, with a plan (per-hop timestamps on both ends, then remove the fixed part).

**The wire codec on byte arrays** (40-session gap, step 2): `Mochi/Link/WireBytes.lean` writes datagrams and local messages straight into one `ByteArray` and reads them by position, and proves both equal to `Wire.lean`'s list codec (`packB_eq`, `frameMsgB_eq`, `unpackB_eq`), so every theorem about `pack`/`unpack` holds of the bytes sent and read; a frame's size is counted, not encoded (`frameSize_eq`). Encoding a keystroke's datagram went from 490 to 86 ns. Box, 40 sessions typing: link 20.86-20.90 ms vs ssh 20.62-20.63 ms (was 21.0-21.1 vs 20.6-20.8); recovery 0.14 s vs 1.0-1.1 s.

**Restarts, a sleeping client, a reboot** (2026-12-10/11):
- **The host daemon restarted** (`OUTAGE=restart tools/cove_link_tailnet.sh`, MBP to aws-dev, 10 sessions typing): every session carried on without a reattach, each echoing again 0.11 s after the restart; no keystroke lost or repeated, no output missing. The holders outlive the daemon; under systemd that needs `KillMode=process` in the daemon's unit (the default, `control-group`, kills the holders with it, and with them the sessions). ssh has no counterpart: restarting sshd leaves its sessions alone.
- **The client stopped, a stand-in for the Mac sleeping** (`OUTAGE=stop`: SIGSTOP to the arm's attach, linkd and ssh processes, SIGCONT after; the network stays up, so this is weaker than a real sleep): 4 sessions, 20 s stopped, the host printing throughout. link: each session echoing again 0.04 s after it resumed, no new handshake, nothing lost; ssh: 0.64 s, one new login. (The 10-minute and 2-hour runs were stopped when aws-dev was given over to other work; they are to be run against the box.)
- **A host reboot, simulated** (D18; `tools/cove_link_reboot_sim.sh`; this is a simulation, the real reboot is pending): with an attach running, everything on the host side is killed at once (the daemon, the session's holder, its program), the ring's last segment is cut by 4 KB (the page cache a reboot loses) and the ring's boot id changed (so the new holder takes the after-a-reboot path), the host stays "down", then the daemon starts again. The attach never ends: it reconnects, the daemon starts a new holder, which reads the ring back (`recover_held`), pads the lost tail with NULs up to the durable reservation (no offset is reused), writes `[mosshi: session restarted]` and starts the program again. Old output appears once, in order, then the marker, then the new program's; a keystroke after the restart reaches it once. Back at the client 1.3 s after the daemon's restart on one machine, 1.7 s between two network namespaces, 3.1 s with 5% loss after 60 s down (the box; 1.5 s on the Mac).

**Forwarded connections** (L4's transport; `CoveLink/Link.lean`, `CoveLink/Hold.lean`): `mosshi forward --host H --listen PORT --to ADDR:PORT` listens on 127.0.0.1:PORT. Each connection to it is a session on the host (`tcp` in the `opn` spec) whose holder connects to ADDR:PORT there. The connection's bytes are its program's input and output:
- **Output is reliable, not graced.** The ring holds the server back instead of dropping. A gap would be an error (exit 253), and there is none.
- **Input ends with an `eof` frame** (new: `eof sess n`, codec proved by the same `decode_encode`). The holder half-closes the connection once its input has arrived up to `n`.
- **The holder stays until its output is acked**, for up to 10 minutes with nobody attached, so a forwarder that reconnects gets the rest of a reply the server already sent.
- **A reconnect never opens a second connection.** Only the first `opn` creates. If the holder is gone, the forwarded connection ends rather than repeating its request to the server.
- **A host that never answers** ends the connection after 30 s. Once the host has answered, drops are waited out for 10 minutes.
- **Fixed on the way.** `linkd` dropped the rest of a partial message that arrived with a channel's `opn`. That put every later message on the channel out of step; a terminal never sent enough at once to hit it.
- **Tested:** `tools/cove_link_forward_test.sh`, at 10% loss:
  - a 3 MB upload, every byte once (24 s);
  - a 5 MB download, exact;
  - 10 requests at once, each exact;
  - the host daemon killed mid-download and restarted: the download completes, exact;
  - no sessions left on the host.
- **`mochi` over the link:** `tools/cove_link_mochi_test.sh` runs a scratch `mochid` (one process per connection, as on the box) through `mosshi forward`, at 10% loss:
  - `workspace new` and `land` through the link;
  - the host daemon killed while a landing is in flight, then restarted: it lands once;
  - a retried landing whose reply was lost: not landed again, the same reply (`land_twice`).

  On the box between the namespaces (10 ms each way): `workspace new` plus `land` takes 0.7 s. With the network blackholed for 20 s while a landing was in flight, it landed once and finished 0.25 s after the restore, with no new handshake. Usage: `mosshi forward --host H --listen 7979 --to 127.0.0.1:7878 &`, then `mochi land … --remote http://127.0.0.1:7979`. Nothing in `mochi` changes.

Not yet:
- **A second client takes over the acks.** The newest incarnation's acks trim the ring; every client gets its own stream, so an older client still receives everything the ring holds.
- **Two tailnet hosts** (needs `mosshi` on a second node, deployed by the lead: D16), and the storm test there.
- **`Idem.Lawful` for the landing** (L4): waits on D17, the P4 exception in `land_twice`.
