#!/bin/sh
# Forwarded TCP connections over the link (L4's transport): `mosshi forward`
# on the client side, each connection a pipe-mode session on the host relayed
# by its holder to a local HTTP server there. With datagrams dropped and
# duplicated at LOSS% by both daemons (test builds), on one machine by default
# (HOSTNS/CLIENTNS/BIND as in cove_link_udp_test.sh for two).
#  1. a 3 MB upload: the server sees every byte once (its sha256 comes back);
#  2. a 5 MB download, exact;
#  3. 10 requests at once (1 MB down or 3 MB up), each exact;
#  4. the host daemon killed (-9) mid-download and started again: the
#     download completes, exact;
#  5. no pipe sessions are left on the host.
set -eu
BIN=${COVE_LINK_BIN:-$(cd "$(dirname "$0")/.." && pwd)/spec/.lake/build/bin/mosshi}
LOSS=${LOSS:-10}
BIND=${BIND:-127.0.0.1}
HOSTNS=${HOSTNS:-}
CLIENTNS=${CLIENTNS:-}
PORT=${PORT:-$((20000 + $$ % 10000))}
TPORT=$((PORT + 1)); LPORT=$((PORT + 2))
H=f$$
export COVE_LINK_DIR=$(mktemp -d /tmp/cove-fwd-test.XXXXXX)
D=$COVE_LINK_DIR
export COVE_LINK_TEST=1 COVE_LINK_TEST_LOSS=$LOSS
if [ "$(id -u)" = 0 ]; then ASME=""; else ASME="sudo -n -u $(id -un)"; fi
inns() { ns=$1; shift; if [ -n "$ns" ]; then sudo -n ip netns exec "$ns" $ASME env HOME="$HOME" PATH="$PATH" \
  COVE_LINK_DIR="$COVE_LINK_DIR" COVE_LINK_TEST=1 COVE_LINK_TEST_LOSS="$LOSS" "$@"; else "$@"; fi; }
cleanup() {
  pkill -9 -f "mosshi forward --host $H " 2>/dev/null || true
  pkill -9 -f "mosshi daemon --bind $BIND --port $PORT" 2>/dev/null || true
  pkill -9 -f "mosshi linkd $H" 2>/dev/null || true
  pkill -9 -f "mosshi hold fwd-.* --tcp 127.0.0.1:$TPORT" 2>/dev/null || true
  pkill -9 -f "cove-fwd-test-server $TPORT" 2>/dev/null || true
  rm -f "$HOME/.cache/cove-link/l/$H.sock" "$HOME/.cache/cove-link/l/$H.log"
  rm -rf "$D"
}
trap cleanup EXIT
fail() { echo "FAIL $*"; exit 1; }
T0=$(date +%s)
ok() { echo "ok   $* [$(( $(date +%s) - T0 )) s]"; T0=$(date +%s); }
daemon() { inns "$HOSTNS" "$BIN" daemon --bind $BIND --port $PORT --allow-any >> "$D/daemon.log" 2>&1 & }
sha() { shasum -a 256 "$1" 2>/dev/null | cut -d' ' -f1 || sha256sum "$1" | cut -d' ' -f1; }

# The host's server: POST answers the body's sha256, GET /big the 5 MB file.
head -c 5000000 /dev/urandom > "$D/big"; head -c 3000000 /dev/urandom > "$D/up"; head -c 1000000 "$D/big" > "$D/mid"
cat > "$D/server.py" <<'EOF'
import hashlib, http.server, sys
big = open(sys.argv[3], "rb").read()
class H(http.server.BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.0"
    def log_message(self, *a): pass
    def do_POST(self):
        n = int(self.headers["Content-Length"]); b = self.rfile.read(n)
        r = hashlib.sha256(b).hexdigest().encode()
        self.send_response(200); self.send_header("Content-Length", str(len(r))); self.end_headers(); self.wfile.write(r)
    def do_GET(self):
        b = big[:1000000] if self.path == "/mid" else big
        self.send_response(200); self.send_header("Content-Length", str(len(b))); self.end_headers(); self.wfile.write(b)
http.server.ThreadingHTTPServer(("127.0.0.1", int(sys.argv[2])), H).serve_forever()
EOF
inns "$HOSTNS" python3 "$D/server.py" cove-fwd-test-server $TPORT "$D/big" &
daemon
inns "$CLIENTNS" "$BIN" forward --host $H --addr $BIND --port $PORT --listen $LPORT --to 127.0.0.1:$TPORT 2>> "$D/fwd.err" &
sleep 1
cu() { inns "$CLIENTNS" curl -sS --max-time 120 "$@"; }

# 1
r=$(cu --data-binary @"$D/up" http://127.0.0.1:$LPORT/up)
[ "$r" = "$(sha "$D/up")" ] || fail "1: upload: got '$r'"
ok "3 MB upload through the forward, every byte once ($LOSS% loss)"

# 2
cu -o "$D/got2" http://127.0.0.1:$LPORT/big
[ "$(sha "$D/got2")" = "$(sha "$D/big")" ] || fail "2: download differs ($(wc -c < "$D/got2") bytes)"
ok "5 MB download, exact"

# 3
for i in 1 2 3 4 5; do cu -o "$D/g3.$i" http://127.0.0.1:$LPORT/mid & done
for i in 6 7 8 9 10; do cu --data-binary @"$D/up" -o "$D/p3.$i" http://127.0.0.1:$LPORT/up & done
i=0; while [ $i -lt 240 ]; do n=$(ls "$D"/g3.* "$D"/p3.* 2>/dev/null | wc -l); \
  [ "$n" -ge 10 ] && ! pgrep -f "curl -sS --max-time 120 .*127.0.0.1:$LPORT" >/dev/null && break; i=$((i+1)); sleep 0.5; done
for i in 1 2 3 4 5; do [ "$(sha "$D/g3.$i")" = "$(sha "$D/mid")" ] || fail "3: download $i differs"; done
for i in 6 7 8 9 10; do [ "$(cat "$D/p3.$i")" = "$(sha "$D/up")" ] || fail "3: upload $i: $(cat "$D/p3.$i")"; done
ok "10 requests at once, each exact"

# 4
( cu --limit-rate 400k -o "$D/got4" http://127.0.0.1:$LPORT/big; echo $? > "$D/rc4" ) &
sleep 3
pkill -9 -f "mosshi daemon --bind $BIND --port $PORT" || true
sleep 2
daemon
i=0; while [ ! -s "$D/rc4" ] && [ $i -lt 240 ]; do i=$((i+1)); sleep 0.5; done
[ "$(cat "$D/rc4" 2>/dev/null)" = 0 ] || fail "4: curl exit $(cat "$D/rc4" 2>/dev/null)"
[ "$(sha "$D/got4")" = "$(sha "$D/big")" ] || fail "4: download differs after the daemon restart"
ok "host daemon killed mid-download and restarted: the download completes, exact"

# 5: each forwarded connection's holder removes its session when it ends; the
# one from check 4 ends after the daemon restart, so give it time on a busy host
i=0; while ls -d "$D"/fwd-* >/dev/null 2>&1 && [ $i -lt 30 ]; do i=$((i+1)); sleep 0.5; done
left=$(ls -d "$D"/fwd-* 2>/dev/null | wc -l | tr -d ' ')
[ "$left" = 0 ] || fail "5: $left pipe sessions left: $(ls "$D")"
ok "no pipe sessions left on the host"
echo "mosshi forward: all checks passed"
