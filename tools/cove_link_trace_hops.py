#!/usr/bin/env python3
"""Per-hop times of keystrokes from COVE_LINK_TRACE files (one machine's).

Usage: cove_link_trace_hops.py DIR START_TAG [GAP_MS]
Merges every DIR/<role>-<pid> file (lines `<mono ns> <role> <tag> <size>`),
splits the events into one window per keystroke (a new window at START_TAG
at least GAP_MS (default 50) after the previous window's start; loop-turn
events are left out), and prints, for each step `role:tag` in
the order first seen, the median and p90 time since the window's start, and
the median gap from the previous step. Run with keystrokes well apart (one
session, a keystroke every 200 ms) so the windows do not overlap."""
import os, sys, statistics as st
d, start = sys.argv[1], sys.argv[2]
gap = float(sys.argv[3]) if len(sys.argv) > 3 else 50.0
ev = []
for f in os.listdir(d):
    for l in open(os.path.join(d, f), errors="replace"):
        p = l.split()
        if len(p) >= 3 and p[0].isdigit():
            if p[2] in ("L.pass0", "L.pass1", "L.rxw"): continue   # loop turns, not hops
            ev.append((int(p[0]), p[1].split(":")[0] + ":" + p[2]))
ev.sort()
wins, cur, last = [], None, None
for t, k in ev:
    if k.endswith(":" + start) and (cur is None or (t - cur["t0"]) / 1e6 > gap):
        cur = {"t0": t, "first": {}}; wins.append(cur)
    if cur is not None and k not in cur["first"]:
        cur["first"][k] = t
    last = t
order = []
for w in wins:
    for k, _ in sorted(w["first"].items(), key=lambda x: x[1]):
        if k not in order: order.append(k)
print(f"{len(wins)} keystroke windows from {len(ev)} events")
prev = None
for k in order:
    xs = [(w["first"][k] - w["t0"]) / 1e6 for w in wins if k in w["first"]]
    if len(xs) < len(wins) / 2: continue
    xs.sort()
    step = ""
    if prev:
        ds = sorted((w["first"][k] - w["first"][prev]) / 1e6 for w in wins if k in w["first"] and prev in w["first"])
        if ds: step = f"  step {st.median(ds):8.3f} ms"
    print(f"{k:24s} n={len(xs):4d}  at {st.median(xs):8.3f} ms  p90 {xs[int(0.9*(len(xs)-1))]:8.3f}{step}")
    prev = k
