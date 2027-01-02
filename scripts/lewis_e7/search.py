"""Completes the table (`table.pkl`, see `solve.py`) row by row, in order of the length of the
representatives: for a missing entry (i, t), a breadth-first search from w ++ [t] until a tuple x
is found whose normal form can be computed with known entries (`normalize`, the process of
`Hurwitz.exists_equiv_of_table`); if that fails, a bidirectional search to the conjugates
conj a w' (a in the stabilizer) followed by pairs. Usage: `python3 search.py SECONDS MAXN`."""
import os, sys, time, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
import solve
from solve import reps, rks, rgs, past_pairs, check
import stabs as S

STABS = pickle.load(open(os.path.join(HERE, 'stabs.pkl'), 'rb'))
_els = {}
def stab_elements(j):
    if j not in _els: _els[j] = S.elements(STABS[j])
    return _els[j]

def normalize(x, known):
    """(j, g, ps, word) with run(x, word) == conjt(g, reps[j]) + pairs(ps), or None if an entry
    is missing"""
    j, g, ps, word = 0, ID, [], []
    for y in x:
        word += past_pairs(len(reps[j]), len(ps))
        y3 = pos(inv(g)[y])
        e = known.get((j, y3))
        if e is None: return None
        j2, h, ps2, p2 = e
        word += list(p2)
        ps = [pos(g[z]) for z in ps2] + ps
        g = mul(g, h); j = j2
    return (j, g, tuple(ps), word)

def near_search(s, known, maxn):
    fa = {s: None}; fr = [s]; best = None
    while fr and len(fa) < maxn:
        nf = []
        for x in fr:
            r = normalize(x, known)
            if r is not None:
                p = []; y = x
                while fa[y] is not None:
                    y0, m = fa[y]; p.append(m); y = y0
                p.reverse()
                e = (r[0], r[1], r[2], tuple(p + r[3]))
                if best is None or len(e[3]) < len(best[3]): best = e
            for m, y in neighbors(x):
                if y not in fa: fa[y] = (x, m); nf.append(y)
        if best is not None: return best
        fr = nf
    return best

def targets_for(s, limit=400000):
    """the tuples conj a w_j ++ pairs ps with the invariants of s (minimal count vector)"""
    p, H, c = key(s)
    cls = classes(H)
    from minimal_cache import minimal_counts
    c2 = minimal_counts(p, H, c)
    k2, g = canon_conj(p, H, c2)
    j = rks.index(k2)
    a0 = mul(inv(g), rgs[j])
    pm = [cls[i] for i in range(len(c)) for _ in range((c[i] - c2[i]) // 2)]
    out = {}
    for st in stab_elements(j):
        a = mul(a0, st)
        base = conjt(a, reps[j])
        for order in set(itertools.permutations(pm)):
            for ps in itertools.product(*[list(bits(m)) for m in order]):
                out[base + pairs(ps)] = (j, a, ps)
                if len(out) > limit: return out
    return out

def entry_bfs(s, maxn):
    tg = targets_for(s)
    pth = bibfs(s, set(tg), maxn)
    if pth is None: return None
    j, a, ps = tg[run(s, pth)]
    return (j, a, tuple(ps), tuple(pth))

if __name__ == '__main__':
    secs, maxn = float(sys.argv[1]), int(sys.argv[2])
    t0 = time.time()
    known = solve.load(); solve.direct(known); solve.compose_all(known)
    order = sorted(range(len(reps)), key=lambda i: (len(reps[i]), i))
    nb = 0
    for i in order:
        if time.time() - t0 > secs: break
        for t in range(NP):
            if (i, t) in known or time.time() - t0 > secs: continue
            s = reps[i] + (t,)
            e = near_search(s, known, maxn)
            if e is None:
                e = entry_bfs(s, 20 * maxn); nb += 1
            if e is not None:
                assert check(i, t, e)
                known[(i, t)] = e
        solve.compose_all(known)
    solve.save(known)
    miss = [(i, t) for i in range(len(reps)) for t in range(NP) if (i, t) not in known]
    print('known', len(known), 'missing', len(miss), 'bfs', nb, 'rows with missing',
          sorted(set(i for i, _ in miss))[:20], 'max moves', max(len(e[3]) for e in known.values()),
          'total moves', sum(len(e[3]) for e in known.values()), round(time.time() - t0, 1))
