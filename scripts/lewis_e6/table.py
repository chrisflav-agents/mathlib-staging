"""A braid word for every representative w and reflection t, taking w ++ [t] to a conjugate of a
representative followed by pairs (bidirectional breadth-first search). Usage:
`python3 table.py LO HI [MAXN]` computes the rows LO..HI-1 into `table_LO_HI.pkl`; entries whose
search exceeds MAXN states are recorded as None."""
import os, sys, time, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *

reps, cks, stabs = pickle.load(open(os.path.join(HERE, 'reps.pkl'), 'rb'))
orb = pickle.load(open(os.path.join(HERE, 'orbits.pkl'), 'rb'))

def members(m): return list(bits(m))

def reductions(fk):
    """the minimal keys below fk with the same parities, with the class masks of the pairs"""
    p, H, f = fk
    f = dict(f)
    ms = sorted(m for m in f if f[m] >= 2)
    res = []
    for xs in itertools.product(*[range(f[m] // 2 + 1) for m in ms]):
        f2 = dict(f)
        for m, x in zip(ms, xs): f2[m] -= 2 * x
        k2 = (p, H, frozenset((m, c) for m, c in f2.items() if c))
        if k2 in orb:
            res.append((k2, [m for m, x in zip(ms, xs) for _ in range(x)]))
    return res

def targets_for(s):
    out = {}
    for k2, pm in reductions(fkey(s)):
        j, g0 = orb[k2]
        for st in stabs[j]:
            g = mul_idx(g0, st)
            base = conjt(g, reps[j])
            for order in set(itertools.permutations(pm)):
                for ps in itertools.product(*[members(m) for m in order]):
                    out[base + tuple(x for r in ps for x in (r, r))] = (j, g, ps)
    return out

def entry(w, t, maxn):
    s = w + (t,)
    tg = targets_for(s)
    assert tg, ('no target', s)
    pth = bibfs(s, set(tg), maxn)
    if pth is None: return None
    return tg[run(s, pth)] + (tuple(pth),)

if __name__ == '__main__':
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    maxn = int(sys.argv[3]) if len(sys.argv) > 3 else 3_000_000
    t0 = time.time(); rows = {}
    for i in range(lo, min(hi, len(reps))):
        rows[i] = [entry(reps[i], t, maxn) for t in range(n)]
        ok = [e for e in rows[i] if e is not None]
        print(i, len(reps[i]), round(time.time() - t0, 1), 'missing', n - len(ok),
              'max', max((len(e[3]) for e in ok), default=-1), flush=True)
    pickle.dump(rows, open(f'table_{lo}_{hi}.pkl', 'wb'))
