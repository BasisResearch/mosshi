#!/usr/bin/env python3
"""Keystroke echo test (link vs ssh, under shaped networks): N sessions through
`cove-remote attach`, each running a raw-mode `cat` with the tty's echo on, so
each typed character comes back as the terminal would show it. One character
every 200 ms per session, from a set that base64 never prints.

Echo time per keystroke:
  perceived: until the character is on screen, as cove-remote's local echo
             prediction (its OSC 7766 overlay) or as the real echo;
  real:      until the real echo arrives.
Optional burst (BURST bytes): session 0 prints that many bytes of random data
as base64 (an agent's output) BURST_AT seconds in; reported separately are the
echo times in session 0 and in the others while the burst is under way.

Usage (env as for cove_link_storm.py: STORM_COVE_REMOTE, STORM_REMOTE_BIN):
  cove_link_echo.py ARM N SECONDS PREDICT(on|off) [BURST] [BURST_AT]
Prints one JSON line.
"""
import json, os, subprocess, sys, threading, time

arm, n, secs, predict = sys.argv[1], int(sys.argv[2]), float(sys.argv[3]), sys.argv[4]
burst = int(sys.argv[5]) if len(sys.argv) > 5 else 0
burst_at = float(sys.argv[6]) if len(sys.argv) > 6 else 8.0
cove_remote, remote_bin = os.environ["STORM_COVE_REMOTE"], os.environ["STORM_REMOTE_BIN"]
KEYS = "!#%&(),-.:;<>?@[]^_{|}~"

def prog(i):
    if i == 0 and burst:
        return (f"stty -icanon; (sleep {burst_at}; head -c {burst} /dev/urandom | base64; echo BURSTDONE) & "
                "exec cat >/dev/null")
    return "stty -icanon; exec cat >/dev/null"

class Sess:
    def __init__(self, i):
        self.i = i
        self.name = f"echo-{arm}-{os.getpid()}-{i}"
        self.pending = {}   # char -> send time (latest unanswered)
        self.perc, self.real = [], []   # (send time, latency ms)
        self.sent = 0
        self.burst_done = None
        self.burst_start = None
        self.got = 0
        self.lock = threading.Lock()
        self.p = subprocess.Popen([cove_remote, "attach", "--session", self.name, "--remote-bin", remote_bin,
                                   "--predict", predict, "stormhost", "--", prog(i)],
                                  stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, bufsize=0)
        self.perc_open = {}  # char -> send time, until perceived
        threading.Thread(target=self.read, daemon=True).start()

    def seen(self, c, real):
        now = time.monotonic()
        with self.lock:
            t = self.perc_open.pop(c, None)
            if t is not None:
                self.perc.append((t, (now - t) * 1000))
            if real:
                t = self.pending.pop(c, None)
                if t is not None:
                    self.real.append((t, (now - t) * 1000))

    def read(self):
        st, osc, tail = 0, b"", b""
        fd = self.p.stdout.fileno()
        while True:
            b = os.read(fd, 65536)
            if not b:
                return
            self.got += len(b)
            if self.burst_start is None and self.got > 4096:
                self.burst_start = time.monotonic()
            if self.burst_done is None and b"BURSTDONE" in tail + b:
                self.burst_done = time.monotonic()
            tail = b[-16:]
            for x in b:
                if st == 0:
                    if x == 0x1b:
                        st = 1
                    elif 0x20 <= x < 0x7f and chr(x) in KEYS:
                        self.seen(chr(x), True)
                elif st == 1:
                    st = 2 if x == 0x5b else 3 if x == 0x5d else 0
                    osc = b""
                elif st == 2:   # CSI: until a final byte
                    if 0x40 <= x <= 0x7e:
                        st = 0
                elif st == 3:   # OSC: until BEL or ESC \
                    if x == 0x07 or x == 0x1b:
                        if osc.startswith(b"7766;"):
                            for c in osc[5:].decode("latin1"):
                                if c in KEYS:
                                    self.seen(c, False)
                        st = 4 if x == 0x1b else 0
                    else:
                        osc += bytes([x])
                elif st == 4:
                    st = 0

    def key(self):
        c = KEYS[self.sent % len(KEYS)]
        self.sent += 1
        now = time.monotonic()
        with self.lock:
            self.pending[c] = now
            self.perc_open[c] = now
        try:
            self.p.stdin.write(c.encode())
        except Exception:
            pass

def pct(xs, q):
    if not xs:
        return None
    xs = sorted(xs)
    return round(xs[min(len(xs) - 1, int(q * len(xs)))], 1)

ss = []
for i in range(n):
    ss.append(Sess(i))
    time.sleep(0.05)
time.sleep(3)   # sessions up
t0 = time.monotonic()
while time.monotonic() - t0 < secs:
    for s in ss:
        s.key()
    time.sleep(0.2)
time.sleep(3)
for s in ss:
    try:
        s.p.kill()
    except Exception:
        pass

def stats(sel):
    perc = [l for s in sel for (t, l) in s.perc if keep(t)]
    real = [l for s in sel for (t, l) in s.real if keep(t)]
    return {"perceived_ms": {"median": pct(perc, .5), "p95": pct(perc, .95)},
            "real_ms": {"median": pct(real, .5), "p95": pct(real, .95), "n": len(real)}}

res = {"arm": arm, "sessions": n, "predict": predict, "secs": secs,
       "keys": sum(s.sent for s in ss),
       "unanswered": sum(len(s.pending) for s in ss)}
keep = lambda t: t >= t0 + 2
res["all"] = stats(ss)
if burst:
    b0, b1 = ss[0].burst_start, ss[0].burst_done
    res["burst"] = {"bytes": burst, "seconds": round(b1 - b0, 1) if b0 and b1 else None}
    if b0 and b1:
        keep = lambda t: b0 <= t <= b1
        res["during_burst_same_session"] = stats(ss[:1])
        res["during_burst_other_sessions"] = stats(ss[1:]) if n > 1 else None
if os.environ.get("ECHO_RAW"):   # each keystroke: seconds in, real echo ms
    res["raw"] = [(round(t - t0, 2), round(l, 1)) for s in ss for (t, l) in sorted(s.real)]
print(json.dumps(res))
