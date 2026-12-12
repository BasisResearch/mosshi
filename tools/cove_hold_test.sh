#!/bin/sh
# End-to-end test of `mosshi hold` / `attach` / `ls` (L3): a session held on
# a pty, attach, keystrokes in, output out, detach, reattach with the ring's
# replay (every line, in order, once), resize, exit code, ls.
set -eu
BIN=${COVE_LINK_BIN:-$(cd "$(dirname "$0")/.." && pwd)/spec/.lake/build/bin/mosshi}
export COVE_LINK_DIR=$(mktemp -d /tmp/cove-hold-test.XXXXXX)
trap 'kill $HOLD 2>/dev/null || true; rm -rf "$COVE_LINK_DIR"' EXIT
fail() { echo "FAIL $*"; exit 1; }
ok() { echo "ok   $*"; }
S=t1
"$BIN" hold $S --size 30x100 -- sh -c 'echo start; read x; echo got:$x; seq 1 20000; stty size; read y; echo bye; exit 3' >/dev/null 2>&1 &
HOLD=$!
i=0; while [ ! -S "$COVE_LINK_DIR/$S/sock" ]; do i=$((i+1)); [ $i -gt 100 ] && fail "no socket"; sleep 0.05; done
"$BIN" hold $S -- true 2>/dev/null && fail "second holder accepted" || ok "one holder per session"
"$BIN" ls | grep -q "^$S	running" || fail "ls: $("$BIN" ls)"; ok "ls: running"
# attach, type a line, then detach with Ctrl-] d
{ sleep 0.5; printf 'hi\r'; sleep 1.5; printf '\035d'; sleep 0.5; } | "$BIN" attach $S > "$COVE_LINK_DIR/a1.out" 2>&1 || true
grep -q "start" "$COVE_LINK_DIR/a1.out" || fail "attach: no replay of start"; ok "attach: replay"
grep -q "got:hi" "$COVE_LINK_DIR/a1.out" || fail "attach: keystrokes did not arrive"; ok "attach: keystrokes reach the program"
"$BIN" ls | grep -q "^$S	running" || fail "detach killed the session"; ok "detach: the session keeps running"
# reattach: the whole output again, in order, once
{ sleep 1.5; printf '\035d'; } | "$BIN" attach $S > "$COVE_LINK_DIR/a2.out" 2>&1 || true
tr -d '\r' < "$COVE_LINK_DIR/a2.out" | grep -E '^[0-9]+$' > "$COVE_LINK_DIR/nums"
seq 1 20000 | cmp -s - "$COVE_LINK_DIR/nums" || fail "reattach: lines not 1..20000 once in order ($(wc -l < "$COVE_LINK_DIR/nums") lines)"
ok "reattach: 20000 lines replayed, in order, once"
grep -q "30 100" "$COVE_LINK_DIR/a2.out" || fail "size: $(grep -E '^[0-9]+ [0-9]+' "$COVE_LINK_DIR/a2.out" | head -1)"; ok "hold --size"
# finish: the exit code reaches the client, and ls says exited
{ sleep 0.5; printf 'x\r'; sleep 2; } | "$BIN" attach $S > "$COVE_LINK_DIR/a3.out" 2>&1 || true
grep -q "bye" "$COVE_LINK_DIR/a3.out" || fail "no bye"
grep -q "exited (3)" "$COVE_LINK_DIR/a3.out" || fail "exit code: $(tail -c 200 "$COVE_LINK_DIR/a3.out")"; ok "exit code 3 reaches the client"
i=0; while kill -0 $HOLD 2>/dev/null; do i=$((i+1)); [ $i -gt 100 ] && fail "holder did not stop"; sleep 0.05; done
ok "holder stops once the program exited and nobody is attached"
"$BIN" ls | grep -q "^$S	exited" || fail "ls: $("$BIN" ls)"; ok "ls: exited"
# The first reservation is taken when the holder starts, before any output (a
# first echo once waited behind that durable sync, and syncs queue machine-wide).
Q=quiet$$
"$BIN" hold $Q -- sh -c 'read x; echo $x' >/dev/null 2>&1 & QH=$!
i=0; while [ ! -S "$COVE_LINK_DIR/$Q/sock" ]; do i=$((i+1)); [ $i -gt 100 ] && fail "quiet: no socket"; sleep 0.05; done
r=$(cut -d' ' -f1 "$COVE_LINK_DIR/$Q/ring/reserved" 2>/dev/null || echo 0)
[ "${r:-0}" -gt 0 ] || fail "no reservation before the first output"
kill $QH 2>/dev/null; wait $QH 2>/dev/null || true; ok "the first reservation is taken at start, before any output"
echo "mosshi hold: all checks passed"
