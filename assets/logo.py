#!/usr/bin/env python3
"""Draws assets/logo.svg, logo-dark.svg and mark.svg (needs fontTools and Fira Code Bold; set FIRA_CODE_BOLD to its path).
mosshi logo, cute but flat: two critters on a tin-can telephone. Flat fills, one outline weight,
text as outlines (Fira Code Bold, OFL) centred by measured advance widths."""
from fontTools.ttLib import TTFont
from fontTools.pens.svgPathPen import SVGPathPen

INK, PINK, MINT, CAN, PAPER = "#241b22", "#f4a3bd", "#8fd6b8", "#d7dbe0", "#ffffff"
ACC = "#d93d72"
F = TTFont(__import__('os').environ.get('FIRA_CODE_BOLD', 'FiraCode-Bold.ttf'))
GS, CMAP, UPM = F.getGlyphSet(), F.getBestCmap(), F['head'].unitsPerEm
STROKE = 5

def word(text, cx, baseline, size, cols):
    s = size / UPM
    w = sum(GS[CMAP[ord(c)]].width for c in text) * s
    x, out = cx - w / 2, []
    for ch, col in zip(text, cols):
        g = CMAP[ord(ch)]; p = SVGPathPen(GS); GS[g].draw(p)
        out.append(f'<path transform="translate({x:.2f},{baseline}) scale({s:.5f},{-s:.5f})" d="{p.getCommands()}" fill="{col}"/>')
        x += GS[g].width * s
    return out

def critter(x, y, fill, face, mirror=False):
    """Body: a squared-off mochi, flat base, corner radius 30 on top, 12 at the base."""
    w, h, rt, rb = 132, 108, 34, 14
    d = (f"M{x+rt} {y} H{x+w-rt} Q{x+w} {y} {x+w} {y+rt} V{y+h-rb} Q{x+w} {y+h} {x+w-rb} {y+h} "
         f"H{x+rb} Q{x} {y+h} {x} {y+h-rb} V{y+rt} Q{x} {y} {x+rt} {y} Z")
    o = [f'<path d="{d}" fill="{fill}" stroke="{face}" stroke-width="{STROKE}" stroke-linejoin="round"/>']
    ex = [x + 44, x + 88]
    for e in ex:
        o.append(f'<rect x="{e-5}" y="{y+42}" width="10" height="14" rx="5" fill="{face}"/>')
    # cheeks
    for e in (x + 28, x + 104):
        o.append(f'<rect x="{e-9}" y="{y+62}" width="18" height="7" rx="3.5" fill="#f07fa3"/>')
    return o

def tincan(x, y, angle, face):
    return [f'<g transform="rotate({angle} {x+13} {y+21})">',
            f'<rect x="{x}" y="{y}" width="26" height="42" rx="3" fill="{CAN}" stroke="{face}" stroke-width="{STROKE-1}"/>',
            f'<line x1="{x}" y1="{y+14}" x2="{x+26}" y2="{y+14}" stroke="{face}" stroke-width="3"/>',
            f'<line x1="{x}" y1="{y+28}" x2="{x+26}" y2="{y+28}" stroke="{face}" stroke-width="3"/>',
            '</g>']

def logo(face=INK, bg=None, W=640, H=262):
    o = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}">']
    if bg: o.append(f'<rect width="{W}" height="{H}" fill="{bg}"/>')
    # string first, so the cans sit on top of its ends
    o.append(f'<path d="M188 118 Q320 170 452 118" fill="none" stroke="{face}" stroke-width="3.5" stroke-linecap="round"/>')
    o += critter(50, 70, PINK, face)
    o += critter(458, 70, MINT, face)
    # mouths: left says "mosshi mosshi", right answers
    o.append(f'<path d="M107 133 q9 9 18 0" fill="none" stroke="{face}" stroke-width="4" stroke-linecap="round"/>')
    o.append(f'<rect x="516" y="127" width="16" height="12" rx="6" fill="{face}"/>')
    o += tincan(170, 96, -14, face)
    o += tincan(444, 96, 14, face)
    o += word("mosshi", W/2, 238, 58, [face, face, ACC, ACC, ACC, face])
    o.append('</svg>')
    return "\n".join(o)

open("logo.svg", "w").write(logo())
open("logo-dark.svg", "w").write(logo(face="#f3eef1", bg="#1b1519"))
# square mark for avatars and favicons: the pink critter alone
mark = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="40 60 152 128" width="152" height="128">']
mark += critter(50, 70, PINK, INK)
mark.append(f'<path d="M107 133 q9 9 18 0" fill="none" stroke="{INK}" stroke-width="4" stroke-linecap="round"/>')
mark.append('</svg>')
open("mark.svg", "w").write("\n".join(mark))
