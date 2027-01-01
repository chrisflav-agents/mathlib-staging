"""Canonical forms of keys (product, generated subgroup, class counts) under simultaneous
conjugation by W.

A key is `(p, H, c)` with `H` a mask of reflections, `p` an element of `H` and `c` the counts in
the classes of `H` (ordered as `gen.classes(H)`). Its canonical form is `(j, q, d)`: `j` the
index of the conjugacy class of `H` (representative `R_j`, from `subgroups.pkl`), `q` the least
element (by index) of the `N(R_j)`-orbit of the conjugate of `p` and `d` the least count vector
under the stabilizer of `q` in `N(R_j)`."""
import os, sys, pickle
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from gen import *
from model import RANK

idx = {g: i for i, g in enumerate(G)}

def mulp(a, b): return tuple([a[i] for i in b])

def conjE(g, p):
    return idx[mulp(mulp(G[g], G[p]), G[invE[g]])]

SUB = pickle.load(open(os.path.join(HERE, 'subgroups.pkl'), 'rb'))
REPS = [r['mask'] for r in SUB['reps']]

def _build():
    repcls = [classes(R) for R in REPS]
    # conjugator of every subgroup to its representative
    toRep = {}
    for j, R in enumerate(REPS):
        toRep[R] = (j, 0)
        fr = [R]
        while fr:
            H = fr.pop(); g0 = toRep[H][1]
            # H = g0^-1 R g0; neighbours s H s = (g0 s)^-1 R (g0 s)
            for s in range(RANK):
                H2 = cjm(_sidx[s], H)
                if H2 not in toRep:
                    toRep[H2] = (j, smul[g0][s]); fr.append(H2)
    assert len(toRep) == len(SUB['subs'])
    norm = [[g for g in range(NG) if cjm(g, R) == R] for R in REPS]
    # per representative: orbit data of elements under the normalizer
    pdata = []
    for j, R in enumerate(REPS):
        cls = repcls[j]; ci = {c: i for i, c in enumerate(cls)}
        els = sorted(elements(R))
        canon = {}
        perms = {g: tuple(ci[cjm(g, c)] for c in cls) for g in norm[j]}
        for p in els:
            if p in canon: continue
            orb = {}; stab = {}
            for g in norm[j]:
                q = conjE(g, p)
                if q not in orb: orb[q] = g
            q0 = min(orb)
            # conjugators from q0 to every orbit element: g_q * g_{q0}^-1
            sp = {}
            for g in norm[j]:
                if conjE(g, q0) == q0:
                    sp[perms[g]] = sp.get(perms[g], 0) + 1
            for q, g in orb.items():
                # n maps q to q0: n = g_{q0} g_q^-1
                nq = idx[mulp(G[orb[q0]], G[invE[g]])]
                canon[q] = (q0, perms[nq])
            canon[q0] = (q0, tuple(range(len(cls))))
            canon[('stab', q0)] = sp
        pdata.append(canon)
    return dict(toRep=toRep, pdata=pdata, repcls=repcls)

# indices of the simple reflections as elements
_sidx = [smul[0][s] for s in range(RANK)]
_path = os.path.join(HERE, 'canon.pkl')
if os.path.exists(_path):
    C = pickle.load(open(_path, 'rb'))
else:
    C = _build(); pickle.dump(C, open(_path, 'wb'))
toRep = C['toRep']; pdata = C['pdata']; repcls = C['repcls']

_hmap = {}
def hmap(H):
    """(j, g, element map H -> R_j, class map) for g with g H g^-1 = R_j"""
    if H not in _hmap:
        j, g = toRep[H]
        R = REPS[j]
        assert cjm(g, H) == R
        ci = {c: i for i, c in enumerate(repcls[j])}
        cm = tuple(ci[cjm(g, c)] for c in classes(H))
        _hmap[H] = (j, g, {}, cm)
    return _hmap[H]

def canon(p, H, c):
    j, g, em, cm = hmap(H)
    if p not in em: em[p] = conjE(g, p)
    p1 = em[p]
    c1 = [0] * len(c)
    for i, x in enumerate(c): c1[cm[i]] = x
    q0, pm = pdata[j][p1]
    c2 = [0] * len(c)
    for i, x in enumerate(c1): c2[pm[i]] = x
    best = None
    for sp in pdata[j][('stab', q0)]:
        c3 = [0] * len(c)
        for i, x in enumerate(c2): c3[sp[i]] = x
        t = tuple(c3)
        if best is None or t < best: best = t
    return (j, q0, best)

def stabsize(key):
    j, q0, d = key
    return sum(m for sp, m in pdata[j][('stab', q0)].items()
               if all(d[sp[i]] == d[i] for i in range(len(d))))
