#!/usr/bin/env python3
"""Plots for the mosshi README, from our measured runs (no dependencies; writes SVG)."""
import math

PINK, MINT_DARK, INK, GRID = "#e05f86", "#4fae86", "#3b2a33", "#e9e4e7"
FONT = "ui-rounded, 'SF Pro Rounded', 'Nunito', -apple-system, 'Segoe UI', sans-serif"
MOSSHI, SSH = PINK, "#8c96a3"

def esc(s):
    return s.replace("&", "&amp;").replace("<", "&lt;")

def recovery():
    # (scenario, mosshi seconds (lo, hi), ssh seconds (lo, hi))
    rows = [
        ("Connection cut, 40 busy sessions", (0.08, 0.12), (2.8, 5.4)),
        ("Lid shut for 2 hours (stand-in)", (1.74, 1.76), (3.05, 3.05)),
        ("Switch from Wi-Fi to phone hotspot", (5.2, 5.4), (6.8, 6.8)),
        ("Wi-Fi off, then on (incl. time off)", (37.15, 37.15), (45.62, 45.62)),
    ]
    W, left, right, top, rowh = 760, 270, 70, 70, 74
    H = top + rowh * len(rows) + 70
    lo, hi = 0.05, 60.0
    def x(v):
        return left + (math.log10(v) - math.log10(lo)) / (math.log10(hi) - math.log10(lo)) * (W - left - right)
    o = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" font-family="{FONT}">',
         f'<rect width="{W}" height="{H}" fill="#fff"/>',
         f'<text x="24" y="34" font-size="20" font-weight="800" fill="{INK}">Time until typing echoes again</text>',
         f'<text x="24" y="56" font-size="13" fill="#7a6b73">seconds, log scale · shorter is better · nothing lost, repeated or reordered in any run</text>']
    for t in [0.1, 0.3, 1, 3, 10, 30]:
        o.append(f'<line x1="{x(t):.1f}" y1="{top-6}" x2="{x(t):.1f}" y2="{top + rowh*len(rows)}" stroke="{GRID}"/>')
        o.append(f'<text x="{x(t):.1f}" y="{top + rowh*len(rows) + 18}" font-size="12" fill="#7a6b73" text-anchor="middle">{t:g} s</text>')
    for i, (name, m, s) in enumerate(rows):
        y0 = top + i * rowh
        o.append(f'<text x="{left-14}" y="{y0+34}" font-size="14" fill="{INK}" text-anchor="end">{esc(name)}</text>')
        for j, (lab, (a, b), col) in enumerate([("mosshi", m, MOSSHI), ("ssh", s, SSH)]):
            yy = y0 + 12 + j * 26
            mid = math.sqrt(a * b)
            o.append(f'<rect x="{left}" y="{yy}" width="{x(mid)-left:.1f}" height="20" rx="6" fill="{col}"/>')
            if b > a:
                o.append(f'<line x1="{x(a):.1f}" y1="{yy+10}" x2="{x(b):.1f}" y2="{yy+10}" stroke="{INK}" stroke-width="2"/>')
                for v in (a, b):
                    o.append(f'<line x1="{x(v):.1f}" y1="{yy+4}" x2="{x(v):.1f}" y2="{yy+16}" stroke="{INK}" stroke-width="2"/>')
            val = f"{a:g}–{b:g} s" if b > a else f"{a:g} s"
            o.append(f'<text x="{max(x(b), x(mid))+8:.1f}" y="{yy+15}" font-size="13" fill="{INK}">{lab} {val}</text>')
    y = top + rowh * len(rows) + 46
    o.append(f'<text x="24" y="{y}" font-size="12" fill="#7a6b73">Wi-Fi and hotspot runs: a MacBook Air typing to a server in Germany, both carriers side by side. Ranges span repeated runs.</text>')
    o.append('</svg>')
    return "\n".join(o)

def echo():
    # (scenario, mosshi (median lo,hi), (p95 lo,hi), ssh (median lo,hi), (p95 lo,hi)) in ms
    groups = [
        ("After a 2-hour sleep", ((113, 113), (186, 186)), ((126, 126), (471, 471))),
        ("40 sessions typing at once", ((117, 121), (193, 202)), ((116, 134), (200, 523))),
    ]
    W, H, left, top, bottom = 760, 380, 70, 74, 300
    ymax = 550
    def y(v):
        return bottom - v / ymax * (bottom - top)
    o = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" font-family="{FONT}">',
         f'<rect width="{W}" height="{H}" fill="#fff"/>',
         f'<text x="24" y="34" font-size="20" font-weight="800" fill="{INK}">Keystroke echo time</text>',
         f'<text x="24" y="56" font-size="13" fill="#7a6b73">milliseconds, MacBook to a server about 120 ms away · median and 95th percentile · lower is better</text>']
    for t in range(0, 551, 100):
        o.append(f'<line x1="{left}" y1="{y(t):.1f}" x2="{W-24}" y2="{y(t):.1f}" stroke="{GRID}"/>')
        o.append(f'<text x="{left-8}" y="{y(t)+4:.1f}" font-size="12" fill="#7a6b73" text-anchor="end">{t}</text>')
    gw = (W - left - 24) / len(groups)
    bw = 46
    for gi, (name, m, s) in enumerate(groups):
        gx = left + gi * gw + 40
        bars = [("median", m[0], MOSSHI, "mosshi"), ("median", s[0], SSH, "ssh"),
                ("p95", m[1], MOSSHI, "mosshi"), ("p95", s[1], SSH, "ssh")]
        for bi, (kind, (a, b), col, lab) in enumerate(bars):
            bx = gx + bi * (bw + 10) + (24 if bi >= 2 else 0)
            mid = (a + b) / 2
            op = "1" if kind == "median" else "0.55"
            o.append(f'<rect x="{bx}" y="{y(mid):.1f}" width="{bw}" height="{bottom-y(mid):.1f}" rx="6" fill="{col}" opacity="{op}"/>')
            if b > a:
                cx = bx + bw / 2
                o.append(f'<line x1="{cx}" y1="{y(a):.1f}" x2="{cx}" y2="{y(b):.1f}" stroke="{INK}" stroke-width="2"/>')
                for v in (a, b):
                    o.append(f'<line x1="{cx-7}" y1="{y(v):.1f}" x2="{cx+7}" y2="{y(v):.1f}" stroke="{INK}" stroke-width="2"/>')
            val = f"{a}–{b}" if b > a else f"{a}"
            o.append(f'<text x="{bx+bw/2}" y="{y(max(a,b))-8:.1f}" font-size="12" fill="{INK}" text-anchor="middle">{val}</text>')
            o.append(f'<text x="{bx+bw/2}" y="{bottom+16}" font-size="12" fill="{INK}" text-anchor="middle">{lab}</text>')
        o.append(f'<text x="{gx + 56}" y="{bottom+34}" font-size="12" fill="#7a6b73" text-anchor="middle">median</text>')
        o.append(f'<text x="{gx + 2*(bw+10) + 24 + 56}" y="{bottom+34}" font-size="12" fill="#7a6b73" text-anchor="middle">95th percentile</text>')
        o.append(f'<text x="{gx + 2*(bw+10) + 12}" y="{bottom+60}" font-size="14" font-weight="700" fill="{INK}" text-anchor="middle">{esc(name)}</text>')
    o.append('</svg>')
    return "\n".join(o)

open("recovery.svg", "w").write(recovery())
open("echo.svg", "w").write(echo())
