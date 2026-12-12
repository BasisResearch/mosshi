# The tests, and what each one needs

Build first, in `spec/`:

```
lake build                 # the proofs, the axioms check, the C shim, the binary
lake exe linkshim_test     # every function in the C shim (docs/TCB.md)
```

The program is `spec/.lake/build/bin/mosshi` (`mosshi attach HOST`, `mosshi daemon`);
`tools/mosshi/mosshid-install.sh` installs the host daemon, `mosshid`, for one user.

`lake build` fails if any theorem in `Mochi.Link.*` or `CoveLink.*` rests on
anything but `propext`, `Classical.choice` and `Quot.sound`
(`spec/AxiomsCheck.lean`), so the axioms are checked on every build rather than
read off a `#print axioms` someone remembered to run.

Then, from the project root. Run them as `sh tools/<name>.sh`: a clone of the
GitHub mirror has them non-executable (`docs/provenance.md`, "One wrinkle in the
mirror").

## Needs nothing but this checkout

These take no network, no second machine and no root. They are what "it passes
its own tests" means.

| Test | What it covers | About |
|---|---|---|
| `sh tools/sync_check.sh` | the files mosshi vendors from Mochi still have the bytes they were copied with (`docs/copied-from-mochi.tsv`, `GUARD` column) | instant |
| `sh tools/tcb_files_check.sh` | `docs/TCB.md` names every trusted file, and every file it names exists | instant |
| `sh tools/readme_check.sh` | the README's images and paths exist, its commands are ones the program advertises and are given the arguments its scripts need, and its Requirements are the pinned versions | instant |
| `python3 tools/link_check.py all` | the statements in `spec/Mochi/Link/Spec.lean`, brute-forced on random schedules — and 14 deliberately broken variants, each of which must be caught | ~3 s |
| `sh tools/cove_link_allow_test.sh` | who the host daemon admits, against a stand-in `tailscale` | instant |
| `sh tools/cove_link_test.sh` | L2, the harness adapter: typed send, the commit point, expiry, dedup (needs `jq`) | ~2 s |
| `sh tools/cove_hold_test.sh` | a held session on a pty: attach, keystrokes, detach, a reattach that replays 20000 lines in order once, exit codes, `ls` | ~7 s |
| `sh tools/cove_ring_test.sh` | the ring as files over a lossy carrier; a holder killed `-9`; a simulated host crash that lost the tail; 20 MB through the 8 MiB ring | ~60 s |
| `sh tools/cove_link_udp_test.sh` | the link over UDP on 127.0.0.1 with datagrams dropped and duplicated: 300000 lines in order once, daemons killed and restarted, 10 sessions at once | ~55 s |
| `sh tools/cove_link_forward_test.sh` | forwarded TCP over the link: a 3 MB upload, a 5 MB download, 10 at once, a daemon killed mid-download | ~85 s |
| `sh tools/cove_link_reboot_sim.sh` | a host "reboot": holder, program and daemon killed at once, the ring's tail cut and its boot id changed, then back | ~26 s |

`python3 tools/link_check.py` on its own runs the `good` variant only, which
proves nothing about the checker; `all` is the run that means something, because
each of the 14 variants must be rejected by the statement it breaks.

## Needs something else

| Test | Needs |
|---|---|
| `tools/cove_link_netns.sh`, `cove_link_storm.sh` | root on a Linux machine: two network namespaces joined by a veth pair, with netem |
| `tools/cove_link_tailnet.sh`, `cove_link_tailnet_shape.sh`, `cove_link_matrix.sh` | a real tailnet and a second node running the daemon and a private sshd |
| `tools/cove_link_boxtest.sh` | a tailnet host you can reboot |
| `tools/cove_link_air_test.sh` | a person, a laptop and a network to break by hand |
| `tools/cove_link_mochi_test.sh` | **a Mochi checkout.** It lands over the link (L4), so it runs Mochi's own `mochi` and `mochid` binaries and `tools/remote/inetd.py`, none of which are in mosshi. It cannot run in a mosshi clone alone. |
| `go test ./...` in `go/cove-remote` | Go. `TestShimFrontsAnOldDaemon` skips unless `COVE_REMOTE_OLD_BIN` names an older binary. |
