"""Brute-force the Cove link's statements (spec/Mochi/Link/Spec.lean, revision 2)
on random schedules.

The model mirrors the Lean definitions name for name. Section 1 (`Stream`):
the timed stream with its urgent timers, deadlines, and the adversary's
drops, duplicates, freezes (sleep, hibernation), client restarts and daemon
restarts. Random adversarial schedules are interleaved with random *good*
periods (`Step (some d)`), in which the checker also runs the real-time
statements. Sections 2, 3 and 5: the round-robin `schedule` and `Credit`,
the typed-send `Agent` (with host crashes), and the session lifecycle.

Statements checked:
  1  reliable_exact, delivered_agrees, reliable_no_loss, lost_after_grace,
     no_stall, ack_sound, buffer_bounded, out_monotone, timers_bounded,
     latency, good_no_loss, good_live
  2  rr_wait, credit_bounded
  3  submitted_sound, failed_sound, accepted_nodup, no_vanish
  5  ids_unique, reboot_resumes
(4, handle_twice, is proved in Lean.)

Usage: link_check.py [VARIANT] [runs] [steps]
VARIANTS: good (must pass), and broken designs the checker must reject:
  no-dedup        receiver re-delivers the overlap of a retransmitted frame
  jump-ahead      receiver takes a frame past `next`, skipping the hole
  ack-on-receipt  receiver acks the end of the newest frame it saw
  silent-gap      receiver skips to the sender's `lo` without telling the application
  drop-early      a graced stream drops unacked bytes without waiting for `grace`
  trust-old-acks  the sender believes acks from an older client incarnation
  volatile-ring   a daemon restart loses the ring
  slow-ack        the receiver acks every 3·rto instead of every rto
  rr-stuck        the round-robin pointer stays on the session it served
  no-hook-block   the submit hook lets through a message that already failed
  volatile-table  the adapter's table is lost in a crash
  no-timeout      the adapter never gives up on a message typed into the harness
  reuse-ids       a new session may take a live session's id
  boot-same-run   a reboot restarts a session without starting a new run
  all             run good and every broken variant; exit 1 unless good passes
                  and every broken one is rejected
"""
import random, sys

VARIANT = 'good'

class Bad(Exception):
    pass

def need(c, msg):
    if not c:
        raise Bad(msg)

# ---------------------------------------------------------------- 1. stream

def init(cfg):
    return {'cfg': cfg, 'now': 0,
            'tx': {'written': [], 'lo': 0, 'acked': 0, 'peer': 0, 'heard': 0, 'rtxAt': 0, 'lost': []},
            'rx': {'inc': 0, 'next': 0, 'out': [], 'ackAt': 0, 'prev': 0},
            'wire': []}

def copy(s):
    return {'cfg': s['cfg'], 'now': s['now'],
            'tx': {**s['tx'], 'written': list(s['tx']['written']), 'lost': list(s['tx']['lost'])},
            'rx': {**s['rx'], 'out': list(s['rx']['out'])},
            'wire': list(s['wire'])}

def hi(s): return len(s['tx']['written'])

def tx_write(s, a):
    """Tx.write; False = the writer blocks."""
    c, t, now = s['cfg'], s['tx'], s['now']
    if hi(s) - t['lo'] < c['cap']:
        t['written'].append(a); return True
    if t['lo'] < t['acked']:
        t['written'].append(a); t['lo'] += 1; return True
    quiet = now - t['heard']
    if c['policy'] == 'graced' and (c['grace'] <= quiet or VARIANT == 'drop-early'):
        t['lost'].append((t['lo'], now, quiet)); t['written'].append(a); t['lo'] += 1; return True
    return False

def rx_data(s, lo, off, bs):
    r = s['rx']
    if r['next'] < lo:
        if VARIANT != 'silent-gap':
            r['out'].append(('g', lo - r['next']))
        r['next'] = lo
    n = r['next']
    if VARIANT == 'no-dedup':
        if off <= n < off + len(bs):
            r['out'] += [('d', b) for b in bs]; r['next'] = off + len(bs)
        return
    if VARIANT == 'jump-ahead' and off > n and bs:
        r['out'] += [('d', b) for b in bs]; r['next'] = off + len(bs); return
    if off <= n < off + len(bs):
        r['out'] += [('d', b) for b in bs[n - off:]]; r['next'] = off + len(bs)

def tx_ack(s, inc, n):
    t = s['tx']
    if n <= hi(s) and (t['peer'] <= inc or VARIANT == 'trust-old-acks'):
        t['acked'] = n if t['peer'] < inc else max(t['acked'], n)
        t['peer'] = max(t['peer'], inc) if VARIANT == 'trust-old-acks' else inc
        t['heard'] = s['now']

def recv(s, f):
    if f[0] == 'data': rx_data(s, f[1], f[2], f[3])
    else: tx_ack(s, f[1], f[2])

def resend(s):
    t = s['tx']; frm = max(t['lo'], t['acked'])
    return ('data', t['lo'], frm, t['written'][frm:])

def post(s, f, due): s['wire'].append((f, due))

def ack_value(s):
    if VARIANT == 'ack-on-receipt':
        return max(s['rx']['next'], s['rx'].get('seen', 0))
    return s['rx']['next']

def deliver(s, i):
    f, _ = s['wire'].pop(i)
    if f[0] == 'data' and VARIANT == 'ack-on-receipt':
        s['rx']['seen'] = max(s['rx'].get('seen', 0), min(f[2] + len(f[3]), hi(s)))
    recv(s, f)

def fire(s, due):
    post(s, resend(s), due); s['tx']['rtxAt'] = s['now'] + s['cfg']['rto']

def ack(s, due):
    post(s, ('ack', s['rx']['inc'], ack_value(s)), due)
    s['rx']['ackAt'] = s['now'] + s['cfg']['rto'] * (3 if VARIANT == 'slow-ack' else 1)

def max_wait(s):
    """The largest t with canWait t."""
    m = min(s['tx']['rtxAt'], s['rx']['ackAt'])
    for _, due in s['wire']:
        if due is not None: m = min(m, due)
    return m - s['now']

def expand(out):
    v = []
    for e in out:
        if e[0] == 'd': v.append(('some', e[1]))
        else: v += [('none',)] * e[1]
    return v

def check_stream(s, prev, same_inc=True):
    c, t, r = s['cfg'], s['tx'], s['rx']; w = t['written']
    lost_offs = {e[0] for e in t['lost']}
    if c['policy'] == 'reliable':
        if r['prev'] == 0:
            need(r['out'] == [('d', b) for b in w[:r['next']]], 'reliable_exact')
        need(t['lost'] == [], 'reliable_no_loss')
    v = expand(r['out'])
    need(len(v) == r['next'], 'delivered_agrees: length')
    for i, x in enumerate(v):
        need(i < len(w), 'delivered_agrees: past written')
        if x[0] == 'some': need(x[1] == w[i], 'delivered_agrees: wrong byte')
        else: need(i in lost_offs or i < r['prev'], 'delivered_agrees: gap over a byte not dropped')
    need(all(c['grace'] <= e[2] for e in t['lost']), 'lost_after_grace')
    need(t['lo'] <= hi(s) and r['next'] <= hi(s) and t['acked'] <= hi(s) and t['peer'] <= r['inc'], 'ack_sound')
    if t['peer'] == r['inc']: need(t['acked'] <= r['next'], 'ack_sound: current incarnation')
    need(t['acked'] <= max(r['next'], r['prev']), 'ack_sound: any incarnation')
    need(hi(s) - t['lo'] <= c['cap'], 'buffer_bounded')
    if same_inc: need(r['out'][:len(prev)] == prev, 'out_monotone')
    need(t['rtxAt'] <= s['now'] + c['rto'] and r['ackAt'] <= s['now'] + c['rto'], 'timers_bounded')

def try_write(s, a):
    t = s['tx']; c = s['cfg']
    ok = tx_write(s, a)
    if not ok:  # no_stall
        need(c['policy'] == 'reliable' or s['now'] - t['heard'] < c['grace'], 'no_stall')
    return ok

def good_step(rng, s, d, writes, sym):
    """One random step of Step (some d). Urgent work first when time cannot pass."""
    now = s['now']; W = s['wire']
    mw = max_wait(s)
    if mw <= 0 or rng.random() < 0.5:
        if s['tx']['rtxAt'] <= now: fire(s, now + d); return sym
        if s['rx']['ackAt'] <= now: ack(s, now + d); return sym
        due_now = [i for i, (_, du) in enumerate(W) if du is not None and du <= now]
        if due_now: deliver(s, rng.choice(due_now)); return sym
    c = rng.random()
    if c < 0.3 and writes:
        sym += 1; try_write(s, sym % 7)
    elif c < 0.4:
        lo, h = s['tx']['lo'], hi(s)
        if lo < h:
            off = rng.randint(lo, h - 1); ln = rng.randint(0, h - off)
            post(s, ('data', lo, off, s['tx']['written'][off:off + ln]), now + d)
    elif c < 0.5: fire(s, now + d)
    elif c < 0.6: ack(s, now + d)
    elif c < 0.8 and W: deliver(s, rng.randrange(len(W)))
    elif mw > 0:
        s['now'] += rng.randint(1, mw)
    return sym

def good_period(rng, s, sym):
    """Run a good period from reachable s; check latency, good_no_loss, good_live."""
    d = rng.randint(0, 4); c = s['cfg']
    s0 = copy(s); lost0 = list(s['tx']['lost'])
    T = rng.randint(1, 4) * (c['rto'] + d) + 1
    writes = rng.random() < 0.7
    for _ in range(4000):
        prev = list(s['rx']['out'])
        sym = good_step(rng, s, d, writes, sym)
        check_stream(s, prev)
        if s['now'] > s0['now'] + 2 * (c['rto'] + d):
            need(s['rx']['next'] >= hi(s0), 'latency')
        if c['rto'] + d < c['grace']:
            for e in s['tx']['lost']:
                if e not in lost0: need(e[1] <= s0['now'] + c['rto'] + d, 'good_no_loss')
        if s['now'] >= s0['now'] + T and s['now'] > s0['now'] + 2 * (c['rto'] + d) + 1:
            break
    need(s['now'] >= s0['now'] + T, 'good_live: time did not advance')
    return sym

def run_stream(rng, steps):
    cfg = {'policy': rng.choice(['reliable', 'graced']), 'cap': rng.randint(1, 5),
           'grace': rng.randint(0, 12), 'rto': rng.randint(1, 4)}
    s = init(cfg); sym = 0
    for _ in range(steps):
        prev = list(s['rx']['out']); inc0 = s['rx']['inc']
        c = rng.random(); W = s['wire']; now = s['now']
        due = None if rng.random() < 0.3 else now + rng.randint(0, 6)
        if c < 0.2:
            sym += 1; try_write(s, sym % 7)
        elif c < 0.32:
            lo, h = s['tx']['lo'], hi(s)
            if lo < h:
                off = rng.randint(lo, h - 1); ln = rng.randint(0, h - off)
                post(s, ('data', lo, off, s['tx']['written'][off:off + ln]), due)
        elif c < 0.4: fire(s, due)
        elif c < 0.48: ack(s, due)
        elif c < 0.66:
            if W: deliver(s, rng.randrange(len(W)))
        elif c < 0.72:
            mw = max_wait(s)
            if mw > 0: s['now'] += rng.randint(1, mw)
        elif c < 0.8:
            if W: W.pop(rng.randrange(len(W)))
            if rng.random() < 0.1: W.clear()
        elif c < 0.85:
            if W: W.append(W[rng.randrange(len(W))])
        elif c < 0.9:
            s['now'] += rng.randint(0, 20)                       # freeze: sleep, hibernation
        elif c < 0.94:
            r = s['rx']                                          # clientRestart
            s['rx'] = {'inc': r['inc'] + 1, 'next': 0, 'out': [], 'ackAt': now,
                       'prev': max(r['prev'], r['next'])}
        else:
            t = s['tx']                                          # daemonRestart
            t.update(acked=0, peer=0, heard=now, rtxAt=now)
            if VARIANT == 'volatile-ring': t['lo'] = hi(s)
        check_stream(s, prev, s['rx']['inc'] == inc0)
        if rng.random() < 0.04:
            g = copy(s); good_period(rng, g, sym)
    good_period(rng, s, sym)

# ---------------------------------------------------------------- 2. mux

def pick(n, rr, ready):
    for k in range(n):
        j = (rr + k) % n
        if ready(j): return j
    return None

def schedule(n, rr, rs):
    out = []
    for r in rs:
        j = pick(n, rr, r)
        out.append(j)
        if j is not None:
            rr = j if VARIANT == 'rr-stuck' else j + 1
    return out

def run_mux(rng):
    n = rng.randint(1, 6); i = rng.randrange(n); rr = rng.randrange(2 * n)
    L = rng.randint(n, 2 * n + 2)
    rs = []
    for _ in range(L):
        bits = {j: (j == i or rng.random() < 0.7) for j in range(n)}
        rs.append(lambda j, b=bits: b.get(j, False))
    need(i in schedule(n, rr, rs)[:n], 'rr_wait')
    win = rng.randint(0, 4); sent = acked = 0
    for _ in range(30):
        if rng.random() < 0.6:
            if sent - acked < win: sent += 1
        else:
            acked = max(acked, rng.randint(0, sent))
        need(sent - acked <= win, 'credit_bounded')

# ---------------------------------------------------------------- 3. send

def agent_init():
    return {'client': {}, 'chan': [], 'adapter': {}, 'box': [], 'accepted': [], 'blocked': []}

def acopy(s):
    return {'client': dict(s['client']), 'chan': list(s['chan']), 'adapter': dict(s['adapter']),
            'box': list(s['box']), 'accepted': list(s['accepted']), 'blocked': list(s['blocked'])}

def a_deliver(s, k):
    i = s['chan'].pop(k)
    if s['adapter'].get(i) is None:
        s['adapter'][i] = 'injected'; s['box'].append(i)

def a_submit(s, k):
    i = s['box'].pop(k); st = s['adapter'].get(i)
    if st == 'injected':
        s['adapter'][i] = 'submitted'; s['accepted'].append(i)
    elif VARIANT == 'no-hook-block' and st == 'failed':
        s['accepted'].append(i)
    else:
        s['blocked'].append(i)

def check_agent(s, failed_ever):
    for i, st in s['client'].items():
        if st == 'submitted': need(i in s['accepted'], 'submitted_sound')
    for i in failed_ever:
        need(i not in s['accepted'], 'failed_sound')
    need(len(s['accepted']) == len(set(s['accepted'])), 'accepted_nodup')

def a_complete(s, i):
    """no_vanish: retry, deliver, timeout, report only."""
    s = acopy(s)
    for _ in range(3):
        if s['client'].get(i) in ('submitted', 'failed'): return
        if s['adapter'].get(i) is None:
            if i not in s['chan']: s['chan'].append(i)
            a_deliver(s, s['chan'].index(i))
        if s['adapter'].get(i) == 'injected' and VARIANT != 'no-timeout':
            s['adapter'][i] = 'failed'
        if s['adapter'].get(i) is not None:
            s['client'][i] = s['adapter'][i]
    need(s['client'].get(i) in ('submitted', 'failed'), 'no_vanish')

def run_agent(rng, steps):
    s = agent_init(); nid = 0; failed_ever = set()
    for _ in range(steps):
        c = rng.random()
        if c < 0.14:
            nid += 1; s['client'][nid] = 'queued'; s['chan'].append(nid)
        elif c < 0.24:
            q = [i for i, st in s['client'].items() if st == 'queued']
            if q: s['chan'].append(rng.choice(q))
        elif c < 0.42:
            if s['chan']: a_deliver(s, rng.randrange(len(s['chan'])))
        elif c < 0.48:
            if s['chan']: s['chan'].pop(rng.randrange(len(s['chan'])))
        elif c < 0.62:
            if s['box']: a_submit(s, rng.randrange(len(s['box'])))
        elif c < 0.67:
            if s['box']: s['box'].pop(rng.randrange(len(s['box'])))
        elif c < 0.7:
            s['box'] = []; s['chan'] = []                         # crash
            if VARIANT == 'volatile-table': s['adapter'] = {}
        elif c < 0.8:
            inj = [i for i, st in s['adapter'].items() if st == 'injected']
            if inj and VARIANT != 'no-timeout': s['adapter'][rng.choice(inj)] = 'failed'
        else:
            if s['adapter']:
                i = rng.choice(list(s['adapter'])); s['client'][i] = s['adapter'][i]
        failed_ever |= {i for i, st in s['adapter'].items() if st == 'failed'}
        check_agent(s, failed_ever)
    for i in list(s['client']): a_complete(s, i)

# ---------------------------------------------------------------- 5. lifecycle

def host_down(t):
    return [dict(x, life='stopped') if x['life'] == 'running' else x for x in t]

def boot(t):
    run_inc = 0 if VARIANT == 'boot-same-run' else 1
    return [dict(x, life='running', run=x['run'] + run_inc) if x['life'] == 'stopped' and x['auto'] else x
            for x in t]

def run_life(rng, steps):
    t = []; nid = 0
    for _ in range(steps):
        c = rng.random()
        ids = [x['id'] for x in t]
        if c < 0.2:
            if VARIANT == 'reuse-ids' and ids and rng.random() < 0.3: i = rng.choice(ids)
            else:
                nid += 1; i = nid
            if VARIANT == 'reuse-ids' or i not in ids:
                t.append({'id': i, 'run': 0, 'life': 'running', 'auto': rng.random() < 0.6})
        elif c < 0.4 and ids:
            i = rng.choice(ids)
            t = [dict(x, life='exited') if x['id'] == i and x['life'] == 'running' else x for x in t]
        elif c < 0.55 and ids:
            i = rng.choice(ids)
            t = [dict(x, life='running', run=x['run'] + 1) if x['id'] == i and x['life'] != 'running' else x
                 for x in t]
        elif c < 0.65: t = host_down(t)
        elif c < 0.75: t = boot(t)
        elif c < 0.85 and ids:
            i = rng.choice(ids)
            t = [x for x in t if not (x['id'] == i and x['life'] != 'running')]
        need(len({x['id'] for x in t}) == len(t), 'ids_unique')
        t2 = boot(host_down(t))
        for x in t:
            if x['life'] == 'running' and x['auto']:
                need(dict(x, run=x['run'] + 1) in t2, 'reboot_resumes')

# ---------------------------------------------------------------- driver

def run(variant, runs, steps, seed=0):
    global VARIANT
    VARIANT = variant
    rng = random.Random(seed)
    try:
        for _ in range(runs):
            run_stream(rng, steps)
            run_mux(rng)
            run_agent(rng, steps)
            run_life(rng, steps)
    except Bad as e:
        return str(e)
    return None

VARIANTS = ['good', 'no-dedup', 'jump-ahead', 'ack-on-receipt', 'silent-gap', 'drop-early',
            'trust-old-acks', 'volatile-ring', 'slow-ack', 'rr-stuck', 'no-hook-block',
            'volatile-table', 'no-timeout', 'reuse-ids', 'boot-same-run']

def main():
    a = sys.argv[1:]
    variant = a[0] if a else 'good'
    runs = int(a[1]) if len(a) > 1 else 1000
    steps = int(a[2]) if len(a) > 2 else 60
    if variant != 'all':
        err = run(variant, runs, steps)
        print(f'{variant}: ' + ('ok' if err is None else 'VIOLATED ' + err))
        sys.exit(0 if err is None else 1)
    ok = True
    for v in VARIANTS:
        err = run(v, runs, steps)
        good = (err is None) == (v == 'good')
        ok &= good
        print(f'{v:16} ' + ('ok' if err is None else 'rejected: ' + err) + ('' if good else '   <-- UNEXPECTED'))
    sys.exit(0 if ok else 1)

if __name__ == '__main__':
    main()
