#!/bin/sh
# `mochi land --remote` over the Cove link (L4): a scratch mochid (served as on
# the box, one process per connection: tools/remote/inetd.py) on the "host",
# reached through `mosshi forward`, with datagrams dropped and duplicated at
# LOSS% by both daemons (test builds). Never a production store.
#  1. a workspace made and landed through the link;
#  2. a landing with the host daemon killed (-9) while it is in flight and
#     started again: it lands, once;
#  3. a retried landing whose reply was lost (the workspace's marker put back,
#     as in tools/remote/retry_test.sh) through the link: it does not land
#     again, and replies exactly as the first time (Remote.land_twice).
# Usage: tools/cove_link_mochi_test.sh   (after `lake build mochi mochid mosshi`)
set -eu
R=$(cd "$(dirname "$0")/.." && pwd); B=$R/spec/.lake/build/bin
M=$B/mochi; CL=${COVE_LINK_BIN:-$B/mosshi}
LOSS=${LOSS:-10}
PORT=${PORT:-$((20000 + $$ % 10000))}
TPORT=$((PORT + 1)); LPORT=$((PORT + 2)); URL=http://127.0.0.1:$LPORT
H=m$$
T=$(mktemp -d /tmp/cove-mochi-test.XXXXXX)
export COVE_LINK_DIR=$T/holders COVE_LINK_TEST=1 COVE_LINK_TEST_LOSS=$LOSS
cleanup() {
  pkill -9 -f "mosshi forward --host $H " 2>/dev/null || true
  pkill -9 -f "mosshi daemon --bind 127.0.0.1 --port $PORT" 2>/dev/null || true
  pkill -9 -f "mosshi linkd $H" 2>/dev/null || true
  pkill -9 -f "mosshi hold fwd-.* --tcp 127.0.0.1:$TPORT" 2>/dev/null || true
  [ -n "${IPID:-}" ] && kill $IPID 2>/dev/null || true
  rm -f "$HOME/.cache/cove-link/l/$H.sock" "$HOME/.cache/cove-link/l/$H.log"
  rm -rf "$T"
}
trap cleanup EXIT
fail() { echo "FAIL $*"; exit 1; }
T0=$(date +%s)
ok() { echo "ok   $* [$(( $(date +%s) - T0 )) s]"; T0=$(date +%s); }
daemon() { "$CL" daemon --bind 127.0.0.1 --port $PORT --allow-any >> "$T/daemon.log" 2>&1 & }

cd "$T"
mkdir src S C
printf 'def a():\n    return 1\n' > src/lib.py
printf 'from lib import a\nprint(a())\n' > src/main.py
(cd S && $M init >/dev/null && $M snapshot --agent setup ../src >/dev/null)
python3 "$R/tools/remote/inetd.py" "$B/mochid" "$T/S" $TPORT > inetd.log 2>&1 & IPID=$!
for i in $(seq 50); do grep -q ready inetd.log 2>/dev/null && break; sleep 0.1; done
daemon
"$CL" forward --host $H --addr 127.0.0.1 --port $PORT --listen $LPORT --to 127.0.0.1:$TPORT 2>> fwd.err &
sleep 1
changes() { (cd S && $M log | wc -l | tr -d ' '); }

# 1
(cd C && $M workspace new w1 --base head --remote $URL >/dev/null) || fail "1: workspace new"
printf 'def b():\n    return 2\n' >> C/ws/w1/lib.py
n0=$(changes)
o=$(cd C && $M land --agent t --intent "one" w1 --remote $URL 2>&1) || fail "1: land: $o"
echo "$o" | grep -q landed || fail "1: $o"
[ "$(changes)" = $((n0 + 1)) ] || fail "1: $(changes) changes, expected $((n0 + 1))"
ok "workspace made and landed through the link ($LOSS% loss)"

# 2
(cd C && $M workspace new w2 --base head --remote $URL >/dev/null) || fail "2: workspace new"
printf 'def c():\n    return 3\n' >> C/ws/w2/lib.py
n0=$(changes)
(cd C && $M land --agent t --intent "two" w2 --remote $URL > ../land2.out 2>&1; echo $? > ../rc2) &
sleep 0.3
pkill -9 -f "mosshi daemon --bind 127.0.0.1 --port $PORT" || true
sleep 2
daemon
i=0; while [ ! -s rc2 ] && [ $i -lt 600 ]; do i=$((i+1)); sleep 0.2; done
[ "$(cat rc2)" = 0 ] && grep -q landed land2.out || fail "2: $(cat rc2 2>/dev/null) $(cat land2.out)"
[ "$(changes)" = $((n0 + 1)) ] || fail "2: $(changes) changes, expected $((n0 + 1))"
ok "host daemon killed mid-landing and restarted: landed once"

# 3
(cd C && $M workspace new w3 --base head --remote $URL >/dev/null) || fail "3: workspace new"
printf 'def d():\n    return 4\n' >> C/ws/w3/lib.py
cp C/ws/w3/.mochi/base base.saved; cp C/ws/w3/.mochi/reads reads.saved 2>/dev/null || : > reads.saved
set +e; o1=$(cd C && $M land --agent t --intent "three" w3 --json --remote $URL); c1=$?; set -e
b1=$(cat C/ws/w3/.mochi/base)
cp base.saved C/ws/w3/.mochi/base; cp reads.saved C/ws/w3/.mochi/reads
cp S/.mochi/objects o.before; cp S/.mochi/log l.before
set +e; o2=$(cd C && $M land --agent t --intent "three" w3 --json --remote $URL); c2=$?; set -e
cmp -s o.before S/.mochi/objects && cmp -s l.before S/.mochi/log || fail "3: the retry landed again"
[ "$c1" = "$c2" ] && [ "$o1" = "$o2" ] || fail "3: replies differ: $c1 $o1 / $c2 $o2"
[ "$(cat C/ws/w3/.mochi/base)" = "$b1" ] || fail "3: base not moved to the original change"
ok "retried landing through the link: not landed again, the same reply"
echo "mochi over mosshi: all checks passed"
