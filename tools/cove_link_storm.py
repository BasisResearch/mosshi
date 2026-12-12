#!/usr/bin/env python3
"""Storm test driver (run by tools/cove_link_storm.sh, inside the client
namespace): N sessions through `cove-remote attach` to one host, over ssh or
over the Cove link, then the network is blackholed for DROP seconds and
restored. Each session runs a program that prints `o:<n>` every 100 ms and
answers each input line `k<n>` with `i:k<n>`; keystrokes go every 250 ms,
including during the outage.

Reports (JSON on stdout):
  recovery: per session, seconds from the restore to the first answered
            keystroke after it (median, p90, max, how many never recovered)
  input:    keystrokes lost (never answered), repeated, out of order
  output:   o:<n> numbers missing between the first and last seen, repeated
  latency:  keystroke round trip (send to answer), ms: before the outage, and
            in the last 15 s after it (median, p95)
The handshakes are counted by the shell script (sshd's log, the link daemon's).
"""
import json, os, subprocess, sys, threading, time

arm, n, warm, drop, after = sys.argv[1], int(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4]), float(sys.argv[5])
remote_bin, cove_remote, shape = os.environ["STORM_REMOTE_BIN"], os.environ["STORM_COVE_REMOTE"], os.environ["STORM_SHAPE"]
delay = os.environ.get("STORM_DELAY", "10")

def handshakes():
    """sshd's accepted logins, or the link daemon's new links (link setups)."""
    path, pat = (os.environ["STORM_SSHD_LOG"], "Accepted publickey") if arm == "ssh" else (os.environ["STORM_DAEMON_LOG"], "new link")
    host = os.environ.get("STORM_LOG_HOST")   # logs on another machine (the tailnet run)
    # Only this client's (the daemon there serves other peers too).
    me = os.environ.get("STORM_CLIENT_IP", "")
    if host:
        sel = f"grep '{pat}' {path} | grep -cE 'from {me}( |$)'" if me else f"grep -c '{pat}' {path}"
        r = subprocess.run(["ssh", "-o", "BatchMode=yes", host, f"{sel} || true"],
                           capture_output=True, text=True, env={k: v for k, v in os.environ.items() if k != "PATH"} | {"PATH": "/usr/bin:/bin"})
        return int((r.stdout.strip() or "0").splitlines()[-1])
    try:
        return sum(1 for l in open(path, errors="replace") if pat in l and (not me or f"from {me} " in l or l.rstrip().endswith(f"from {me}")))
    except OSError:
        return 0

h0 = handshakes()
# The session program. It must not outlive its terminal: the output loop ends
# when a write fails, and leaving (or a hangup) kills its process group. The
# marker `: cove-storm-prog` lets the harness's cleanup find any that remain.
PROG = (": cove-storm-prog; trap 'trap - TERM; kill 0' EXIT HUP TERM; stty -echo; "
        "(i=1; while echo o:$i; do i=$((i+1)); sleep 0.1; done) & while read l; do echo i:$l; done")

class Sess:
    def __init__(self, i):
        self.name = f"storm-{arm}-{os.getpid()}-{i}"
        self.sent = {}      # k -> send time
        self.got = {}       # k -> [arrival times]
        self.order = []     # k in arrival order
        self.outs = []      # o numbers in arrival order
        self.lock = threading.Lock()
        self.p = subprocess.Popen([cove_remote, "attach", "--session", self.name, "--remote-bin", remote_bin,
                                   "--predict", "off", "stormhost", "--", PROG],
                                  stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, bufsize=0)
        os.set_blocking(self.p.stdin.fileno(), False)
        threading.Thread(target=self.read, daemon=True).start()

    def read(self):
        buf = b""
        while True:
            b = self.p.stdout.read1(65536) if hasattr(self.p.stdout, "read1") else os.read(self.p.stdout.fileno(), 65536)
            if not b:
                return
            now = time.monotonic()
            buf += b
            *lines, buf = buf.split(b"\n")
            with self.lock:
                for l in lines:
                    l = l.replace(b"\r", b"").decode("latin1")
                    # A line may carry escape sequences or a partial echo before the tag.
                    for tag in ("i:k", "o:"):
                        j = l.rfind(tag)
                        if j < 0:
                            continue
                        v = l[j + len(tag):]
                        if not v.isdigit():
                            continue
                        if tag == "i:k":
                            k = int(v)
                            self.got.setdefault(k, []).append(now)
                            self.order.append(k)
                        else:
                            self.outs.append(int(v))
                        break

    def key(self, k):
        # Never block: a client that is not reading (stopped) would hang the
        # whole run once its pipe filled. A keystroke that cannot be written
        # whole is not sent (and not counted).
        b = f"k{k}\r".encode()
        try:
            if os.write(self.p.stdin.fileno(), b) == len(b):
                self.sent[k] = time.monotonic()
        except (BlockingIOError, OSError):
            pass

def pct(xs, q):
    if not xs:
        return None
    xs = sorted(xs)
    return xs[min(len(xs) - 1, int(q * len(xs)))]

ss = []
for i in range(n):
    ss.append(Sess(i))
    time.sleep(0.05)
t0 = time.monotonic()
k = 0
marks = {}
phase = "warm"
end_keys = t0 + warm + drop + after - 8   # stop typing 8 s before the end
while True:
    now = time.monotonic()
    if phase == "warm" and now - t0 >= warm:
        subprocess.run(["sh", shape, "shape", delay, "100"], stdout=subprocess.DEVNULL)
        marks["drop"] = time.monotonic(); phase = "down"; h_drop = handshakes()
    elif phase == "down" and now - marks["drop"] >= drop:
        subprocess.run(["sh", shape, "shape", delay, "0"], stdout=subprocess.DEVNULL)
        marks["restore"] = time.monotonic(); phase = "up"
    elif phase == "up" and now - marks["restore"] >= after:
        break
    # OUTAGE=stop stands in for a sleeping Mac: nobody types meanwhile.
    if now < end_keys and not (phase == "down" and os.environ.get("OUTAGE") == "stop"):
        k += 1
        for s in ss:
            s.key(k)
    time.sleep(0.25)
time.sleep(1)
h_end = handshakes()
for s in ss:
    try:
        s.p.kill()
    except Exception:
        pass

warm_from = t0 + 5
lat_before, lat_after, rec, never = [], [], [], 0
lost = rep = disorder = out_missing = out_rep = 0
for s in ss:
    with s.lock:
        for kk, ts in s.sent.items():
            g = s.got.get(kk)
            if not g:
                lost += 1
                continue
            rep += len(g) - 1
            if warm_from <= ts < marks["drop"]:
                lat_before.append((g[0] - ts) * 1000)
            if ts >= marks["restore"] + after - 15:
                lat_after.append((g[0] - ts) * 1000)
        disorder += sum(1 for a, b in zip(s.order, s.order[1:]) if b <= a)
        after_r = [g[0] for g in s.got.values() if g[0] >= marks["restore"]]
        if after_r:
            rec.append(min(after_r) - marks["restore"])
        else:
            never += 1
        if s.outs:
            seen = set(s.outs)
            out_missing += (max(s.outs) - min(s.outs) + 1) - len(seen)
            out_rep += len(s.outs) - len(seen)
print(json.dumps({
    "arm": arm, "sessions": n, "drop_s": drop, "keystrokes_per_session": k,
    "handshakes": {"setup": h_drop - h0, "after_drop": h_end - h_drop},
    "recovery_s": {"median": pct(rec, .5), "p90": pct(rec, .9), "max": max(rec) if rec else None, "never": never},
    "input": {"lost": lost, "repeated": rep, "out_of_order": disorder},
    "output": {"missing": out_missing, "repeated": out_rep},
    "latency_ms": {"before_median": pct(lat_before, .5), "before_p95": pct(lat_before, .95),
                   "after_median": pct(lat_after, .5), "after_p95": pct(lat_after, .95)},
}))
