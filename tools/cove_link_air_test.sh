#!/bin/sh
# A real network change, measured on the Mac at hand (D18/L3 case 3): one link
# session and one ssh session to the box, side by side, each echoing a numbered
# line sent every 200 ms, while you change the network (Wi-Fi off for a while
# and on again; later, a switch to a phone hotspot and back). Live, a line a
# second; at the end, per arm: how long it was without echoes, whether the
# session had to be started again (ssh), lines lost or seen twice.
#   sh cove_link_air_test.sh [SECONDS]     (default 240)
# Everything stays in ~/cove-link-air; nothing is installed, the live Cove is
# untouched. Fetches the mosshi binary from the box on first run.
set -eu
DUR=${1:-240}
SSHH=${SSHH:-hetzner-mochi}
ADDR=${ADDR:-100.69.121.94}
PORT=${PORT:-7767}
D=$HOME/cove-link-air
mkdir -p "$D"
[ "$(uname -s) $(uname -m)" = "Darwin arm64" ] || { echo "this needs an Apple silicon Mac"; exit 1; }
command -v python3 >/dev/null && python3 -c 'import pty' 2>/dev/null || { echo "needs python3 (xcode-select --install)"; exit 1; }
if [ ! -x "$D/cove-link" ] || [ -n "${REFETCH:-}" ]; then
  echo "fetching mosshi from $SSHH ..."
  scp -q "$SSHH:/opt/cove-link/air/cove-link" "$D/cove-link.new" && chmod +x "$D/cove-link.new" && mv "$D/cove-link.new" "$D/cove-link"
fi
"$D/cove-link" reach --host mochi-box-air --addr "$ADDR" --port "$PORT" --ms 5000 ||
  { echo "the box's link daemon is not reachable from here over the tailnet ($ADDR:$PORT/udp): is Tailscale on? (tailscale ping $ADDR)"; exit 1; }
ssh -o BatchMode=yes -o ConnectTimeout=10 "$SSHH" true || { echo "ssh $SSHH does not work from here"; exit 1; }
echo "Starting. Change the network now and then (Wi-Fi off ~30 s, on; or switch to a hotspot). $DUR s."
python3 - "$D/cove-link" "$SSHH" "$ADDR" "$PORT" "$DUR" "$D" <<'PY'
import os, pty, select, shlex, signal, subprocess, sys, time, json
cl, sshh, addr, port, dur, d = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], float(sys.argv[5]), sys.argv[6]
tag = "air-%d" % int(time.time())
prog = ": cove-air-prog; stty -echo; while read l; do [ \"$l\" = quit ] && exit 0; echo \"got:$l\"; done"
def cmd(arm):
    if arm == "link":
        return [cl, "attach", "--host", "mochi-box-air", "--addr", addr, "--port", port, "--create", tag + "-link", "--", "sh", "-c", prog]
    return ["ssh", "-tt", sshh, "sh -c " + shlex.quote(prog)]
class Arm:
    def __init__(s, name):
        s.name, s.starts, s.sent, s.rtt, s.got, s.buf = name, 0, {}, {}, {}, b""
        s.last_echo, s.gaps = 0, []
        s.start()
    def start(s):
        s.starts += 1
        m, sl = pty.openpty()
        s.p = subprocess.Popen(cmd(s.name), stdin=sl, stdout=sl, stderr=sl, start_new_session=True)
        os.close(sl); s.fd = m; s.up = time.time()
    def send(s, n):
        try: os.write(s.fd, b"%d\r" % n); s.sent[n] = time.time()
        except OSError: pass
    def read(s, now):
        try: b = os.read(s.fd, 65536)
        except OSError: b = b""
        if not b: return False
        s.buf += b
        while b"\n" in s.buf:
            l, s.buf = s.buf.split(b"\n", 1)
            l = l.strip(b"\r\x00")
            i = l.find(b"got:")
            if i >= 0 and l[i+4:].isdigit():
                n = int(l[i+4:]); s.got[n] = s.got.get(n, 0) + 1
                if n in s.sent and n not in s.rtt: s.rtt[n] = now - s.sent[n]
                if s.last_echo and now - s.last_echo > 1.0 and now < t0 + dur: s.gaps.append((s.last_echo - t0, now - s.last_echo, now))
                s.last_echo = now
        return True
t0 = time.time()
arms = [Arm("link"), Arm("ssh")]
n, nxt, tick = 0, t0 + 2, t0 + 3
log = open(os.path.join(d, tag + ".log"), "w")
while time.time() < t0 + dur:
    now = time.time()
    for a in arms:
        if a.p.poll() is not None:
            print("  %s: session ended at %.0f s (exit %s); starting it again" % (a.name, now - t0, a.p.returncode), flush=True)
            os.close(a.fd); a.start()
    if now >= nxt:
        n += 1; nxt += 0.2
        for a in arms: a.send(n)
    r, _, _ = select.select([a.fd for a in arms], [], [], 0.02)
    for a in arms:
        if a.fd in r: a.read(time.time())
    if now >= tick:
        tick += 1
        st = []
        for a in arms:
            w = now - a.last_echo if a.last_echo else 0
            recent = [a.rtt[k] for k in range(max(1, n - 5), n) if k in a.rtt]
            st.append("%s %s" % (a.name, ("WAITING %.1fs" % w) if w > 1 else ("%.0f ms" % (1000 * sorted(recent)[len(recent)//2]) if recent else "...")))
        line = "t=%3ds  %s" % (now - t0, "   |   ".join(st))
        print(line, flush=True); log.write(line + "\n")
for a in arms:
    try: os.write(a.fd, b"quit\r")
    except OSError: pass
time.sleep(1)
res = {}
for a in arms:
    while True:
        r, _, _ = select.select([a.fd], [], [], 0.3)
        if not r or not a.read(time.time()): break
    sent = [k for k in a.sent if k <= n - 10]
    lost = [k for k in sent if k not in a.got]
    rt = sorted(a.rtt.values())
    res[a.name] = {"sessions_started": a.starts, "lines_sent": len(sent), "lost": len(lost), "seen_twice": sum(1 for v in a.got.values() if v > 1),
                   "longest_without_echo_s": round(max([g for _, g, _ in a.gaps] or [0]), 2),
                   "gaps_over_1s": [[round(t), round(g, 1)] for t, g, _ in a.gaps],
                   "echo_ms_median": round(1000 * rt[len(rt)//2]) if rt else None}
    try: os.killpg(a.p.pid, signal.SIGTERM)
    except Exception: pass
# Each link gap split: until linkd heard from the host again (the path back,
# from its 250 ms pings), and from then until the session echoed (the link's own).
heard = []
try:
    for l in open(os.path.expanduser("~/.cache/cove-link/l/mochi-box-air.log"), errors="replace"):
        if "heard from the host again" in l and "epoch ms" in l:
            heard.append(int(l.rsplit(" ", 1)[1]) / 1000)
except OSError: pass
split = []
for t, g, end in arms[0].gaps:
    h = [x for x in heard if end - g - 1 <= x <= end]
    if h: split.append({"gap_s": round(g, 2), "path_back_after_s": round(h[-1] - (end - g), 2), "then_echo_after_s": round(end - h[-1], 2)})
    else: split.append({"gap_s": round(g, 2), "path_back_after_s": None, "then_echo_after_s": None})
res_split = split
print("\nResult (send this to the lead):")
res["link_gaps_split"] = res_split
print(json.dumps(res, indent=1))
open(os.path.join(d, tag + ".json"), "w").write(json.dumps(res))
PY
pkill -f "$D/cove-link linkd mochi-box-air" 2>/dev/null || true
