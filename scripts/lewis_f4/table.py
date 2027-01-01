"""A braid word for every representative w and reflection t, taking w ++ [t] to a conjugate of a
representative followed by pairs (bidirectional breadth-first search). Usage:
`python3 table.py LO HI` computes the rows LO..HI-1 into `table_LO_HI.pkl`."""
import os, sys, time, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *

reps, orbit_of = pickle.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'reps.pkl'), 'rb'))
repck = [ckey(w) for w in reps]

def coset(i, ck):
    """all g with act(g, key of rep i) = ck"""
    return [g for g in range(NG) if act(g, repck[i]) == ck]

def reductions(ck):
    """the minimal keys (in orbit_of) below ck with the same parities, with the class masks of
    the removed pairs"""
    p, H, f = ck
    f = dict(f)
    res = []
    ms = sorted(m for m in f if f[m] >= 2)
    for xs in itertools.product(*[range(f[m] // 2 + 1) for m in ms]):
        if not any(xs): continue
        f2 = frozenset((m, f[m] - 2 * x if m in ms else f[m]) for m, x in zip(ms, xs)) | \
            frozenset((m, c) for m, c in f.items() if m not in ms)
        f2 = frozenset((m, c) for m, c in f2 if c)
        k2 = (p, H, f2)
        if k2 in orbit_of:
            res.append((k2, [m for m, x in zip(ms, xs) for _ in range(x)]))
    return res

def members(m): return [k for k in range(n) if m >> k & 1]

def targets_for(s):
    ck = ckey(s)
    if ck in orbit_of:
        i, _ = orbit_of[ck]
        return [(conjt(g, reps[i]), (i, g, ())) for g in coset(i, ck)]
    out = []
    for k2, pm in reductions(ck):
        i, _ = orbit_of[k2]
        gs = coset(i, k2)
        orders = set(itertools.permutations(pm))
        for g in gs:
            base = conjt(g, reps[i])
            for order in orders:
                for ps in itertools.product(*[members(m) for m in order]):
                    out.append((base + tuple(x for r in ps for x in (r, r)), (i, g, ps)))
    return out

def entry(w, t):
    s = w + (t,)
    tg = dict(targets_for(s))
    assert tg, ('no target', s)
    pth = bibfs(s, set(tg))
    assert pth is not None, ('no path', s)
    x = run(s, pth)
    return tg[x] + (tuple(pth),)

if __name__ == '__main__':
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    t0 = time.time(); rows = {}
    for i in range(lo, min(hi, len(reps))):
        rows[i] = [entry(reps[i], t) for t in range(n)]
        print(i, len(reps[i]), round(time.time() - t0, 1), max(len(e[3]) for e in rows[i]), flush=True)
    pickle.dump(rows, open(f'table_{lo}_{hi}.pkl', 'wb'))
