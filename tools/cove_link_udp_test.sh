#!/bin/sh
# End-to-end tests of the link over UDP (L3): `mosshi daemon` (host),
# `mosshi linkd` (client side, started on demand by `attach --host`),
# holders started by the daemon. On one machine by default (127.0.0.1), with
# datagrams dropped and duplicated at LOSS% by both daemons (test builds only).
# For two machines (or two network namespaces), see tools/cove_link_netns.sh.
#  1. a session created through the link: keystrokes in once, output out once;
#  2. bulk output: 300000 lines in order, once;
#  3. the host daemon killed (-9) and started again mid-session: the session
#     carries on, nothing twice, nothing lost;
#  4. linkd killed: attach starts a new one and carries on;
#  5. 10 sessions at once on the one link, each exact;
#  6. the client side stopped (SIGSTOP, as a Mac asleep) longer than the daemon
#     keeps a silent link (6 s against a test limit of 3 s; two minutes in use):
#     the link is set up again and the session carries on, each line once.
set -eu
BIN=${COVE_LINK_BIN:-$(cd "$(dirname "$0")/.." && pwd)/spec/.lake/build/bin/mosshi}
LOSS=${LOSS:-10}
# Two network namespaces (tools/cove_link_netns.sh sets them up): the daemon in
# HOSTNS, bound to BIND; attach (and linkd) in CLIENTNS.
BIND=${BIND:-127.0.0.1}
HOSTNS=${HOSTNS:-}
CLIENTNS=${CLIENTNS:-}
PORT=${PORT:-$((20000 + $$ % 10000))}
H=t$$
export COVE_LINK_DIR=$(mktemp -d /tmp/cove-udp-test.XXXXXX)
D=$COVE_LINK_DIR
export COVE_LINK_TEST=1 COVE_LINK_TEST_LOSS=$LOSS COVE_LINK_TEST_IDLE_MS=3000
# As root, no inner sudo: its use_pty would put a pty between the test and attach.
if [ "$(id -u)" = 0 ]; then ASME=""; else ASME="sudo -n -u $(id -un)"; fi
inns() { ns=$1; shift; if [ -n "$ns" ]; then sudo -n ip netns exec "$ns" $ASME env HOME="$HOME" PATH="$PATH" \
  COVE_LINK_DIR="$COVE_LINK_DIR" COVE_LINK_TEST=1 COVE_LINK_TEST_LOSS="$LOSS" COVE_LINK_TEST_IDLE_MS=3000 COVE_LINK_DEBUG="${COVE_LINK_DEBUG:-}" TERM="${TERM:-xterm}" "$@"; else "$@"; fi; }
cleanup() {
  # Attaches first: one still running would start another linkd.
  pkill -9 -f "mosshi attach --host $H " 2>/dev/null || true
  pkill -9 -f "mosshi daemon --bind $BIND --port $PORT" 2>/dev/null || true
  pkill -9 -f "mosshi linkd $H" 2>/dev/null || true
  pkill -9 -f "cove-udp-test-prog" 2>/dev/null || true
  pkill -9 -f "mosshi hold u.-$$" 2>/dev/null || true
  rm -f "$HOME/.cache/cove-link/l/$H.sock" "$HOME/.cache/cove-link/l/$H.log"
  rm -rf "$D"
}
trap cleanup EXIT
fail() { echo "FAIL $*"; exit 1; }
ok() { echo "ok   $*"; }
daemon() { inns "$HOSTNS" "$BIN" daemon --bind $BIND --port $PORT --allow-any >> "$D/daemon.log" 2>&1 & }
att() { inns "$CLIENTNS" "$BIN" attach --host $H --addr $BIND --port $PORT "$@"; }
nums() { tr -d '\r' < "$1" | grep -E '^[0-9]+$' || true; }

daemon
sleep 0.3

# 1
{ sleep 1.5; printf 'hello\r'; sleep 3; printf '\035d'; } |
  att --create u1-$$ -- sh -c ': cove-udp-test-prog; echo start; read x; echo got:$x; sleep 100' > "$D/1.out" 2>&1 || true
[ "$(tr -d '\r' < "$D/1.out" | grep -c '^got:hello$')" = 1 ] || fail "1: $(tr -d '\r' < "$D/1.out" | head -5)"
ok "session created through the link; keystrokes reach it once ($LOSS% loss)"

# 2
T0=$(date +%s)
{ sleep 30; } | att --create u2-$$ -- sh -c ': cove-udp-test-prog; seq 1 300000; echo done2; sleep 100' > "$D/2.out" 2>&1 &
A=$!
i=0; while ! grep -q done2 "$D/2.out" 2>/dev/null; do i=$((i+1)); [ $i -gt 600 ] && break; sleep 0.05; done
T1=$(date +%s)
kill $A 2>/dev/null || true
nums "$D/2.out" > "$D/2.nums"
seq 1 300000 | cmp -s - "$D/2.nums" || { [ -n "${KEEP:-}" ] && cp -r "$D" /tmp/udp-keep && cp "$HOME/.cache/cove-link/l/$H.log" /tmp/udp-keep/linkd.log; fail "2: lines not 1..300000 once in order ($(wc -l < "$D/2.nums"))"; }
ok "bulk: 300000 lines (2 MB) in order, once, in $((T1 - T0)) s ($LOSS% loss)"

# 3
{ sleep 1.5; printf 'one\r'; sleep 2; pkill -9 -f "mosshi daemon --bind $BIND --port $PORT"; sleep 1;
  daemon; sleep 3; printf 'two\r'; sleep 4; printf '\035d'; } |
  att --create u3-$$ -- sh -c ': cove-udp-test-prog; while read l; do echo "got:$l"; done' > "$D/3.out" 2>&1 || true
G=$(tr -d '\r' < "$D/3.out" | grep '^got:' | tr '\n' ' ')
[ "$G" = "got:one got:two " ] || fail "3: got [$G]"
ok "host daemon killed and restarted: the session carries on, each line once"

# 4
{ sleep 1.5; printf 'one\r'; sleep 2; pkill -9 -f "mosshi linkd $H"; sleep 3; printf 'two\r'; sleep 4; printf '\035d'; } |
  att --create u4-$$ -- sh -c ': cove-udp-test-prog; while read l; do echo "got:$l"; done' > "$D/4.out" 2>&1 || true
G=$(tr -d '\r' < "$D/4.out" | grep '^got:' | tr '\n' ' ')
[ "$G" = "got:one got:two " ] || fail "4: got [$G]"
ok "linkd killed: attach starts another and carries on, each line once"

# 5
for k in 0 1 2 3 4 5 6 7 8 9; do
  { sleep 25; } | att --create u5-$$-$k -- sh -c ": cove-udp-test-prog; seq 1 30000; echo done5; sleep 100" > "$D/5.$k.out" 2>&1 &
done
i=0; while [ "$(cat "$D"/5.*.out 2>/dev/null | grep -c done5)" -lt 10 ]; do i=$((i+1)); [ $i -gt 500 ] && break; sleep 0.05; done
pkill -f "attach --host $H" 2>/dev/null || true
for k in 0 1 2 3 4 5 6 7 8 9; do
  nums "$D/5.$k.out" > "$D/5.$k.nums"
  seq 1 30000 | cmp -s - "$D/5.$k.nums" || fail "5: session $k: $(wc -l < "$D/5.$k.nums") lines"
done
ok "10 sessions at once on one link, each exact"

# 6
{ sleep 1.5; printf 'one\r'; sleep 1.5
  P=$(pgrep -f "mosshi (attach --host $H |linkd $H)" | tr '\n' ' '); kill -STOP $P; sleep 6; kill -CONT $P
  sleep 4; printf 'two\r'; sleep 4; printf '\035d'; } |
  att --create u6-$$ -- sh -c ': cove-udp-test-prog; while read l; do echo "got:$l"; done' > "$D/6.out" 2>&1 || true
G=$(tr -d '\r' < "$D/6.out" | grep '^got:' | tr '\n' ' ')
[ "$G" = "got:one got:two " ] || fail "6: got [$G]"
ok "client stopped past the daemon's idle limit: the link is set up again, each line once"

# 7: a `reach` probe's link (answered, then silent, no channels) is dropped
# soon (here the test's idle limit, 3 s; 10 s in service), not kept pinging.
n0=$(grep -c 'idle: dropped (0 channels)' "$D/daemon.log" || true)
inns "$CLIENTNS" "$BIN" reach --host $H --addr $BIND --port $PORT --ms 3000 || fail "7: reach got no answer"
sleep 5
n1=$(grep -c 'idle: dropped (0 channels)' "$D/daemon.log" || true)
[ "$n1" -gt "$n0" ] || fail "7: the probe's link was not dropped ($n0 -> $n1)"
ok "a reach probe's link is dropped once silent"
echo "mosshi udp: all checks passed"
