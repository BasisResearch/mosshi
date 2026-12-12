#!/bin/sh
# A host reboot, simulated (D18; labelled as a simulation in the doc, §8):
# a session through the link, then everything on the host side killed at once
# (-9: the daemon, the session's holder, its program), the ring's last segment
# cut short (the page cache a reboot loses) and the ring's boot id changed (so
# the new holder takes the after-a-reboot path: NULs to the reservation, never
# an offset reused), a pause (the host "down"), and the daemon started again.
# The attach is left running throughout, as Cove's would be. Checked:
#  1. the attach does not end: it reconnects and the session comes back on its
#     own (a new holder, the program started again, "[mosshi: session
#     restarted]" between the old output and the new);
#  2. the old output before the cut is there once, in order; the new program's
#     output after the marker starts again from 1, in order;
#  3. keystrokes typed after the restart reach the new program, once;
#  4. how long from the daemon's restart to the first new output.
# On one machine (127.0.0.1) by default, or two network namespaces (HOSTNS,
# CLIENTNS, BIND: tools/cove_link_netns.sh), as tools/cove_link_udp_test.sh.
set -eu
BIN=${COVE_LINK_BIN:-$(cd "$(dirname "$0")/.." && pwd)/spec/.lake/build/bin/mosshi}
DOWN=${DOWN:-10}
LOSS=${LOSS:-0}
BIND=${BIND:-127.0.0.1}
HOSTNS=${HOSTNS:-}
CLIENTNS=${CLIENTNS:-}
PORT=${PORT:-$((20000 + $$ % 10000))}
H=r$$
S=rb-$$
export COVE_LINK_DIR=$(mktemp -d /tmp/cove-reboot-sim.XXXXXX)
D=$COVE_LINK_DIR
export COVE_LINK_TEST=1 COVE_LINK_TEST_LOSS=$LOSS
if [ "$(id -u)" = 0 ]; then ASME=""; else ASME="sudo -n -u $(id -un)"; fi
inns() { ns=$1; shift; if [ -n "$ns" ]; then sudo -n ip netns exec "$ns" $ASME env HOME="$HOME" PATH="$PATH" \
  COVE_LINK_DIR="$COVE_LINK_DIR" COVE_LINK_TEST=1 COVE_LINK_TEST_LOSS="$LOSS" COVE_LINK_TEST_RUN="${COVE_LINK_TEST_RUN:-}" TERM="${TERM:-xterm}" "$@"; else "$@"; fi; }
cleanup() {
  [ -n "${W:-}" ] && kill $W 2>/dev/null || true
  pkill -9 -f "mosshi attach --host $H " 2>/dev/null || true
  pkill -9 -f "mosshi daemon --bind $BIND --port $PORT" 2>/dev/null || true
  pkill -9 -f "mosshi linkd $H" 2>/dev/null || true
  pkill -9 -f "[:] cove-reboot-prog-$$" 2>/dev/null || true
  pkill -9 -f "mosshi hold $S" 2>/dev/null || true
  rm -f "$HOME/.cache/cove-link/l/$H.sock" "$HOME/.cache/cove-link/l/$H.log"
  rm -rf "$D"
}
trap cleanup EXIT
trap 'exit 130' INT TERM HUP
fail() { echo "FAIL $*"; [ -n "${KEEP:-}" ] && cp -r "$D" /tmp/reboot-sim-keep; exit 1; }
ok() { echo "ok   $*"; }
daemon() { inns "$HOSTNS" "$BIN" daemon --bind $BIND --port $PORT --allow-any >> "$D/daemon.log" 2>&1 & }
att() { inns "$CLIENTNS" "$BIN" attach --host $H --addr $BIND --port $PORT "$@"; }
now_ms() { python3 -c 'import time; print(int(time.time()*1000))'; }

[ -n "${RUNDOWN:-}" ] && export COVE_LINK_TEST_RUN=900000000000
daemon
unset COVE_LINK_TEST_RUN
sleep 0.3
# An agent-like program: a numbered line every 0.1 s, and what is typed, echoed.
PROG=": cove-reboot-prog-$$; trap 'kill 0' EXIT HUP TERM; (i=1; while echo n:\$i; do i=\$((i+1)); sleep 0.1; done) & while read l; do echo got:\$l; done"
{ sleep 2; printf 'before1\r'; sleep 1; printf 'before2\r'; sleep 1
  # The "reboot": everything on the host side at once, -9.
  # (The program by its holder: its pty session. By its text, the pattern
  # matched the attach too, whose command line carries it.)
  HP=$(pgrep -f "mosshi hold $S" | head -1)
  pkill -9 -f "mosshi daemon --bind $BIND --port $PORT" || true
  for c in $(pgrep -P "$HP"); do kill -9 -- -"$c" 2>/dev/null || kill -9 "$c" || true; done
  kill -9 "$HP" || true
  R=$D/$S/ring
  last=$(ls "$R" | grep -E '^[0-9]+$' | sort -n | tail -1)
  sz=$(wc -c < "$R/$last")
  # The page cache's tail lost: the last 4 KB (or what there is) of the last segment.
  cut=$((sz > 4096 ? sz - 4096 : 0)); truncate -s $cut "$R/$last"
  echo "$cut" > "$D/cut"
  # A new boot: the reservation was made under another boot id.
  read res bootid < "$R/reserved"; echo "$res simulated-earlier-boot" > "$R/reserved"
  sleep $DOWN
  now_ms > "$D/up"
  # RUNDOWN=1: the new holder's run id lower than the old one's, as after a real
  # reboot (the monotonic clock starts again); the first holder had a high one.
  [ -n "${RUNDOWN:-}" ] && export COVE_LINK_TEST_RUN=1000
  daemon
  sleep 4; printf 'first\r'; sleep 4; printf 'after\r'; sleep 3; printf '\035d'; sleep 1; } |
  att --create $S -- sh -c "$PROG" > "$D/out" 2>&1 &
A=$!
# How long from the daemon's start to the session back at the client (the marker).
( i=0; while [ ! -f "$D/up" ]; do i=$((i+1)); [ $i -gt 2000 ] && exit 0; sleep 0.05; done
  i=0; while ! tr -d '\r' < "$D/out" 2>/dev/null | grep -q 'session restarted'; do i=$((i+1)); [ $i -gt 1200 ] && exit 0; sleep 0.05; done
  echo $(( $(now_ms) - $(cat "$D/up") )) > "$D/rec" ) >/dev/null 2>&1 &
W=$!
i=0; while kill -0 $A 2>/dev/null; do i=$((i+1)); [ $i -gt $((40 + DOWN)) ] && fail "attach did not finish"; sleep 1; done
tr -d '\r' < "$D/out" | tr -d '\000' > "$D/clean"
grep -q '^\[mosshi: session restarted\]$' "$D/clean" || fail "1: no restart marker: $(tail -c 300 "$D/clean")"
grep -q "lost $S\|could not\|no session" "$D/clean" && fail "1: the attach gave up: $(grep -m1 "lost\|could not\|no session" "$D/clean")"
ok "1: the attach stayed; the session came back by itself after the host's 'reboot' (holder, program and daemon killed; ${DOWN} s down)"
awk '/^\[mosshi: session restarted\]$/{exit} /^n:[0-9]+$/{sub("n:",""); print}' "$D/clean" > "$D/before"
awk 'f && /^n:[0-9]+$/{sub("n:",""); print} /^\[mosshi: session restarted\]$/{f=1}' "$D/clean" > "$D/after"
nb=$(wc -l < "$D/before"); na=$(wc -l < "$D/after")
[ "$nb" -gt 10 ] && seq 1 "$nb" | cmp -s - "$D/before" || fail "2: old output not 1..n once in order ($nb lines)"
[ "$na" -gt 10 ] && seq 1 "$na" | cmp -s - "$D/after" || fail "2: new output not 1..n once in order ($na lines): $(head -3 "$D/after" | tr '\n' ' ')"
ok "2: old output 1..$nb once, in order; then the marker; the new program's 1..$na once, in order"
[ "$(grep -c '^got:after$' "$D/clean")" = 1 ] || fail "3: keystroke after the restart: $(grep -c '^got:after$' "$D/clean") times"
[ "$(grep -c '^got:first$' "$D/clean")" = 1 ] || fail "3: the first line typed after the restart: $(grep -c '^got:first$' "$D/clean") times"
ok "3: the first line typed after the restart, and a later one, each reached the new program once"
kill $W 2>/dev/null || true
ok "4: back at the client $(cat "$D/rec" 2>/dev/null || echo '?') ms after the daemon started again"
echo "mosshi reboot (simulated): all checks passed"
