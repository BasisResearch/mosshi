#!/bin/sh
# End-to-end tests of the holder's ring and streams (L3):
#  1. a lossy carrier (selftest relay: drops, duplicates, reorders messages)
#     between attach and hold: keystrokes reach the program once, in order;
#     output arrives once, in order (go-back-N, the in ring's resends);
#  2. the ring as files: a new holder of the session (after kill -9) replays
#     the old output, a "restarted" line, then the new run's, offsets intact;
#  3. a host crash (another boot id) that lost the tail: NULs up to the
#     reservation, never a reused offset;
#  4. trimming: 20 MB through an 8 MiB ring keeps only the live segments.
set -eu
BIN=${COVE_LINK_BIN:-$(cd "$(dirname "$0")/.." && pwd)/spec/.lake/build/bin/mosshi}
LOSS=${LOSS:-20}
export COVE_LINK_DIR=$(mktemp -d /tmp/cove-ring-test.XXXXXX)
D=$COVE_LINK_DIR
PIDS=""
cleanup() { for p in $PIDS; do kill -9 $p 2>/dev/null || true; done; pkill -f "cove-ring-test-prog" 2>/dev/null || true; rm -rf "$D"; }
trap cleanup EXIT
fail() { echo "FAIL $*"; exit 1; }
ok() { echo "ok   $*"; }
waitsock() { i=0; while [ ! -S "$1" ]; do i=$((i+1)); [ $i -gt 200 ] && fail "no socket $1"; sleep 0.05; done; }
nums() { tr -d '\r' < "$1" | tr -d '\000' | grep -E '^[0-9]+$' || true; }

# 1. lossy carrier
"$BIN" hold s1 -- sh -c ': cove-ring-test-prog; read x; echo got:$x; seq 1 50000; read y; echo bye:$y; sleep 2' >/dev/null 2>&1 &
PIDS="$PIDS $!"
waitsock "$D/s1/sock"
"$BIN" selftest relay "$D/s1/sock" "$D/relay.sock" "$LOSS" >/dev/null 2>&1 &
PIDS="$PIDS $!"
waitsock "$D/relay.sock"
{ sleep 1; printf 'hello\r'; sleep 8; printf 'world\r'; sleep 6; } | "$BIN" attach-sock s1 "$D/relay.sock" > "$D/l.out" 2>&1 || true
[ "$(tr -d '\r' < "$D/l.out" | grep -c '^got:hello$')" = 1 ] || fail "lossy: got:hello not exactly once: $(tr -d '\r' < "$D/l.out" | grep -c '^got:hello$')"
ok "lossy ($LOSS%): keystrokes reach the program once"
nums "$D/l.out" > "$D/l.nums"
seq 1 50000 | cmp -s - "$D/l.nums" || fail "lossy: output lines not 1..50000 once in order ($(wc -l < "$D/l.nums") lines)"
ok "lossy ($LOSS%): 50000 lines of output, in order, once"
[ "$(tr -d '\r' < "$D/l.out" | grep -c '^bye:world$')" = 1 ] || fail "lossy: second line"
ok "lossy ($LOSS%): later keystrokes too"

# 2. ring files across a holder crash
"$BIN" hold s2 -- sh -c ': cove-ring-test-prog; seq 1 3000; sleep 100' >/dev/null 2>&1 &
H=$!; PIDS="$PIDS $H"
waitsock "$D/s2/sock"
sleep 1
kill -9 $H; pkill -9 -f "cove-ring-test-prog; seq 1 3000" || true
sleep 0.3
rm -f "$D/s2/sock"
"$BIN" hold s2 -- sh -c ': cove-ring-test-prog; seq 3001 6000; sleep 100' >/dev/null 2>&1 &
PIDS="$PIDS $!"
waitsock "$D/s2/sock"
sleep 1
{ sleep 2; printf '\035d'; } | "$BIN" attach s2 > "$D/r.out" 2>&1 || true
nums "$D/r.out" > "$D/r.nums"
seq 1 6000 | cmp -s - "$D/r.nums" || fail "restart: lines not 1..6000 ($(wc -l < "$D/r.nums"))"
grep -q "session restarted" "$D/r.out" || fail "restart: no marker"
ok "ring files: a new holder replays the old run, a marker, then the new run"
B1=$(cat "$D/s2/ring/0" | wc -c)

# 3. host crash: another boot, a lost tail
pkill -9 -f "mosshi hold s2" || true; pkill -9 -f "cove-ring-test-prog; seq 3001" || true
sleep 0.3; rm -f "$D/s2/sock"
R=$(cut -d' ' -f1 "$D/s2/ring/reserved")
echo "$R another-boot" > "$D/s2/ring/reserved"
truncate -s $((B1 - 5)) "$D/s2/ring/0" 2>/dev/null || python3 -c "import os;os.truncate('$D/s2/ring/0',$((B1-5)))"
"$BIN" hold s2 -- sh -c ': cove-ring-test-prog; echo after-reboot; sleep 100' >/dev/null 2>&1 &
PIDS="$PIDS $!"
waitsock "$D/s2/sock"
sleep 1
{ sleep 2; printf '\035d'; } | "$BIN" attach s2 > "$D/c.out" 2>&1 || true
grep -q "after-reboot" "$D/c.out" || fail "reboot: no new output"
SZ=$(cat "$D"/s2/ring/[0-9]* | wc -c)
[ "$SZ" -gt "$R" ] || fail "reboot: segments ($SZ bytes) not padded to the reservation ($R)"
NULS=$(tr -cd '\000' < "$D/c.out" | wc -c)
[ "$NULS" -ge 5 ] || fail "reboot: lost tail not replaced by NULs ($NULS)"
ok "host crash: the lost tail is NULs up to the reservation ($R), offsets never reused"

# 4. trimming: 20 MB through the 8 MiB ring
"$BIN" hold s4 -- sh -c ': cove-ring-test-prog; head -c 20000000 /dev/zero | tr "\000" a; echo; echo done4; sleep 100' >/dev/null 2>&1 &
PIDS="$PIDS $!"
waitsock "$D/s4/sock"
{ sleep 25; printf '\035d'; } | "$BIN" attach s4 > "$D/t.out" 2>&1 || true
grep -q done4 "$D/t.out" || fail "trim: output did not finish ($(wc -c < "$D/t.out") bytes)"
N=$(ls "$D/s4/ring" | grep -cE '^[0-9]+$')
[ "$N" -le 10 ] || fail "trim: $N segments kept"
[ ! -e "$D/s4/ring/0" ] || fail "trim: segment 0 still there"
ok "trim: 20 MB through the ring keeps $N segments"
# 5. the carrier restarts (a link daemon restarting): attach reconnects; nothing twice, nothing lost
"$BIN" hold s5 -- sh -c ': cove-ring-test-prog; while read l; do echo "got:$l"; done' >/dev/null 2>&1 &
PIDS="$PIDS $!"
waitsock "$D/s5/sock"
"$BIN" selftest relay "$D/s5/sock" "$D/r5.sock" "$LOSS" >/dev/null 2>&1 &
RP=$!; PIDS="$PIDS $RP"
waitsock "$D/r5.sock"
{ sleep 1; printf 'one\r'; sleep 3; kill $RP; rm -f "$D/r5.sock"; sleep 0.5;
  "$BIN" selftest relay "$D/s5/sock" "$D/r5.sock" "$LOSS" >/dev/null 2>&1 & echo $! > "$D/rp2"; sleep 2; printf 'two\r'; sleep 4; printf '\035d'; } |
  "$BIN" attach-sock s5 "$D/r5.sock" > "$D/rc.out" 2>&1 || true
PIDS="$PIDS $(cat "$D/rp2")"
G=$(tr -d '\r' < "$D/rc.out" | grep '^got:' | tr '\n' ' ')
[ "$G" = "got:one got:two " ] || fail "reconnect: got [$G]"
ok "carrier restart: attach reconnects, each line reaches the program once"
echo "mosshi ring: all checks passed"
