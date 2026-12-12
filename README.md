<p align="center"><img width="70%" src="assets/logo.svg" alt="mosshi logo: two little critters talking over a tin-can telephone" /></p>
<h1 align="center">mosshi: mosshi mosshi, anyone there?</h1>

Idea: an ssh replacement optimised for agents.

## Why

Coding agents such as Claude Code and Codex run for hours in terminals on remote machines, and one person often watches dozens of them. ssh was built for a person typing into one session. It carries each session over its own TCP connection, so when your laptop sleeps or your Wi-Fi changes, every connection dies together and each has to be rebuilt. A message you typed to an agent just before the cut can be lost, or sent twice when you retry.

mosshi keeps each agent's session on the server and reaches it over UDP across your tailnet. Every byte carries an offset, so after a cut both ends pick up exactly where they stopped. Forty busy sessions come back in about a tenth of a second, where ssh takes three to five seconds. The agent receives each message you send exactly once, even when the reply is lost and the client retries. Before it sends a message again, the client looks for it in the agent's own history, which it reads for Claude Code, Codex and opencode. Sessions also survive the server rebooting. When mosshi can't reach a server, the client falls back to plain ssh.

## Results

We measured mosshi against ssh side by side, on the same machines and networks, with both running at once.

<p align="center"><img width="90%" src="assets/recovery.svg" alt="Time until typing echoes again, mosshi against ssh, in four scenarios" /></p>

<p align="center"><img width="90%" src="assets/echo.svg" alt="Keystroke echo time, median and 95th percentile, mosshi against ssh" /></p>

Across every run, no line was lost, repeated or delivered out of order. When the server rebooted, sessions came back where they were and the first line typed after the reboot arrived. The client predicts typing locally, as mosh does, so on a slow link the characters you type show up at once and the real echo replaces them.

## What is proved

We model the protocol in Lean 4 and prove every statement about it using only Lean's standard axioms. The build fails if any theorem depends on another axiom.

| Property | In plain words |
|---|---|
| Exactly once, in order | Every byte sent arrives once and in order, across reconnects and daemon restarts. |
| No stall | While the network delivers, the session keeps making progress, within a proved time bound. |
| Bounded memory | Buffers and timers stay within fixed bounds. |
| Reboots resume | A session held on a server that reboots resumes from where it was. |
| Exactly-once messages | A message handed to a session is taken once, even when the acknowledgement is lost and the client retries. |

Further proofs connect the running code to the model. The wire format decodes back to exactly what was encoded and rejects malformed input. The sender, the receiver and the reassembler for out-of-order datagrams each provably behave as the matching step of the model. The local echo prediction passes the server's output through unchanged.

Two parts are trusted without proof. A small C file handles what Lean can't (ptys, sockets, `poll`). `docs/TCB.md` states its contract function by function, with a test for each. Encryption and peer authentication come from WireGuard via Tailscale, and WireGuard has its own published proof. Section 8 of `docs/link-protocol.md` gives the full account.

The Go client in `go/cove-remote` is not proved either, but no byte you type passes through it. It chooses between mosshi and ssh, then replaces itself with `mosshi attach`, which is Lean. A bug in the Go client can therefore pick the wrong host, session or command. It can't lose or repeat a byte. When the client falls back to plain ssh, every byte does pass through Go, and mosshi's guarantees don't apply.

## Setup

mosshi runs between machines on the same [Tailscale](https://tailscale.com) tailnet. Each server runs the daemon `mosshid`. The daemon admits only the tailnet users and devices on its allowlist.

Build mosshi on both machines (see [Building](#building-and-running-tests)), which gives `spec/.lake/build/bin/mosshi`.

On the server, write an allowlist from the example and install the daemon as a per-user service:

```
cp tools/mosshi/allow.example allow
$EDITOR allow
sh tools/mosshi/mosshid-install.sh spec/.lake/build/bin/mosshi allow "$(tailscale ip -4)"
```

On your laptop, attach to a session on that server:

```
mosshi attach my-server
```

## Building and Running Tests

The proofs, the C shim and the daemon build with Lake (Lean v4.34.1, pinned in `spec/lean-toolchain`):

```
cd spec
lake build
lake exe linkshim_test
```

The client builds with Go:

```
cd go/cove-remote
go test ./...
```

Then, from the project root, the suites that need nothing but this checkout:

```
python3 tools/link_check.py all
sh tools/cove_hold_test.sh
sh tools/cove_link_udp_test.sh
sh tools/cove_link_reboot_sim.sh
```

`tools/README.md` lists every suite and what each one needs: root, a tailnet, a second host or a person with a laptop. Run the scripts with `sh`, since a clone of this mirror does not keep their executable bits.

## Project structure
```
.
|-- LICENSE
|-- NOTICE
|-- README.md
|-- assets
|-- docs
|-- go
|   `-- cove-remote
|-- spec
|   |-- Mochi/Link
|   |-- CoveLink
|   |-- c
|   `-- lakefile.lean
|-- tools
`-- vendor
    `-- mochi-core
```

| Directory | Description |
|-----------|-------------|
| spec/Mochi/Link | The protocol: its model, its statements and their proofs, plus the wire codec and the engine that runs |
| spec/CoveLink | The daemon and client program, and the local echo prediction |
| spec/c | The trusted C shim for ptys, sockets and `poll` |
| go/cove-remote | The client that opens sessions, picks mosshi or ssh, and installs the daemon |
| tools | Test suites and measurement harnesses |
| docs | The protocol design, the trusted computing base, and where each copied file came from |
| vendor/mochi-core | One C file shared with [Mochi](https://mochi.kirancodes.me) for locked, durable file writes |

## Requirements

| Package | Version | Notes |
|:--------|:--------|:------|
| Lean 4 | v4.34.1 | via elan; no other Lean dependencies |
| Go | 1.26.0 or later | for the client (its golang.org/x dependencies need 1.26.0) |
| Tailscale | any recent | on every machine; Tailnet Lock recommended |
| Python 3 | 3.10 or later | for `tools/link_check.py` |
| jq | any | for `tools/cove_link_test.sh` |

## Licence

Apache 2.0. See `LICENSE` and `NOTICE`.
