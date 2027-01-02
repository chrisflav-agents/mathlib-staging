"""Canonical forms of keys (product, generated subgroup, class counts) under simultaneous
conjugation by W(E₇).

A key is `(p, H, c)` with `H` a mask of reflections, `p` an element of the subgroup `H` (a
permutation) and `c` the counts in the classes of `H` (ordered as `model.classes(H)`). Its canonical
form is `(j, q, d)`: `j` the class of `H` (representative `R_j`), `q` the index of the
`N(R_j)`-orbit of the conjugate of `p` in `R_j`, and `d` the least count vector under the
stabilizer of the orbit representative. Elements are identified by the images of the simple
roots (`code7`). Cached in `canon.pkl`."""
import os, sys, pickle, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from model import *

SUB = pickle.load(open(os.path.join(HERE, 'subgroups.pkl'), 'rb'))
toRep = SUB['toRep']; REPS = [r['mask'] for r in SUB['reps']]
repcls = [r['classes'] for r in SUB['reps']]
NSUB = [r['normalizer'] for r in SUB['reps']]

def code7(g): return g[:RANK]

def simple_system(mask):
    vec = [ROOTS[k] for k in bits(mask)]
    vs = set(vec)
    return [RIDX[v] for v in vec if not any(tuple(a - b for a, b in zip(v, u)) in vs for u in vec)]

def gen_closure(gens, limit=None):
    S_ = {ID}; fr = [ID]
    while fr:
        x = fr.pop()
        for s in gens:
            y = mul(x, s)
            if y not in S_: S_.add(y); fr.append(y)
    return S_

def normalizer_gens(j):
    """generators of N(R_j): Schreier generators from the orbit of R_j, added while they enlarge
    the group (group orders from a closure, at most |N(R_j)| elements)"""
    R = REPS[j]
    if NSUB[j] == ORDER: return list(S)
    orb = [m for m, (jj, g) in toRep.items() if jj == j]
    import random
    rnd = random.Random(j)
    gens = [REFL[k] for k in simple_system(R)]
    size = len(gen_closure(gens))
    while size < NSUB[j]:
        H = rnd.choice(orb); s = rnd.choice(S)
        g0 = toRep[H][1]; g1 = toRep[cjm(s, H)][1]
        x = mul(mul(g0, s), inv(g1))          # x R x^-1 = g0 s H s g0^-1 = R
        assert cjm(x, R) == R
        new = gen_closure(gens + [x])
        if len(new) > size: gens.append(x); size = len(new)
    assert size == NSUB[j]
    return gens

def _build():
    from collections import deque
    pdata = []
    for j, R in enumerate(REPS):
        t0 = time.time()
        cls = repcls[j]; ci = {c: i for i, c in enumerate(cls)}; nc = len(cls)
        ngens = normalizer_gens(j)
        gperm = [tuple(ci[cjm(g, c)] for c in cls) for g in ngens]
        ginv = [inv(g) for g in ngens]
        els = gen_closure([REFL[k] for k in simple_system(R)])
        ident = tuple(range(nc))
        # orbits under N(R_j), by breadth-first search from a start element q0; `emap` records
        # the orbit and the tree edge (generator index, parent code): x = g parent g^-1
        emap = {}; orbits = []
        for p in sorted(els):
            c = code7(p)
            if c in emap: continue
            oi = len(orbits); emap[c] = (oi, -1, None)
            hs = {c: ID} if nc > 1 else None        # h with h q0 h^-1 = x
            fr = deque([p]); size = 1; schreier = {ident: ID}
            while fr:
                x = fr.popleft(); cx = code7(x)
                for gi in range(len(ngens)):
                    g = ngens[gi]
                    y = mul(mul(g, x), ginv[gi]); cy = code7(y)
                    if cy not in emap:
                        emap[cy] = (oi, gi, cx); size += 1; fr.append(y)
                        if hs is not None: hs[cy] = mul(g, hs[cx])
                    elif hs is not None and emap[cy][0] == oi:
                        # h_y^-1 g h_x stabilizes q0
                        st = mul(mul(inv(hs[cy]), g), hs[cx])
                        sp = tuple(ci[cjm(st, cc)] for cc in cls)
                        if sp not in schreier: schreier[sp] = st
            # close the stabilizer image, with an element for each class permutation
            if nc > 1:
                grp = dict(schreier); fr2 = list(grp)
                gens2 = list(schreier.items())
                while fr2:
                    a_ = fr2.pop()
                    for sp, st in gens2:
                        c2 = tuple(sp[a_[i]] for i in range(nc))
                        if c2 not in grp: grp[c2] = mul(st, grp[a_]); fr2.append(c2)
            else:
                grp = {ident: ID}
            orbits.append((p, size, grp))
        assert sum(o[1] for o in orbits) == len(els)
        pdata.append(dict(emap=emap, orbits=orbits, ngens=ngens, ginv=ginv))
        print('class', j, SUB['reps'][j]['type'], 'elements', len(els), 'orbits', len(orbits),
              round(time.time() - t0, 1), flush=True)
    return pdata

_path = os.path.join(HERE, 'canon.pkl')
if os.path.exists(_path):
    pdata = pickle.load(open(_path, 'rb'))
else:
    pdata = _build(); pickle.dump(pdata, open(_path, 'wb'))

def to_start(j, p):
    """(orbit index, h) with h p h^-1 the start element of the orbit of p in N(R_j)"""
    d = pdata[j]; c = code7(p); h = ID
    oi, gi, par = d['emap'][c]
    while gi >= 0:
        # x = g par g^-1, so g^-1 x g = par
        h = mul(d['ginv'][gi], h)
        gi, par = d['emap'][par][1:]
    return oi, h

def canon_conj(p, H, c):
    """the canonical form (j, q, d) of the key (p, H, c) and g conjugating the key to the
    canonical state (start element of orbit q, R_j, d)"""
    j, g = toRep[H]
    p1 = mul(mul(g, p), inv(g))
    cls = classes(H); cls1 = [cjm(g, cc) for cc in cls]
    oi, h = to_start(j, p1)
    gh = mul(h, g)
    q0, size, grp = pdata[j]['orbits'][oi]
    assert mul(mul(gh, p), inv(gh)) == q0
    ci = {cc: i for i, cc in enumerate(repcls[j])}
    best = None
    for sp, st in grp.items():
        e = mul(st, gh)
        c3 = [0] * len(c)
        for i, cc in enumerate(cls): c3[ci[cjm(e, cc)]] = c[i]
        t = tuple(c3)
        if best is None or t < best[0]: best = (t, e)
    return (j, oi, best[0]), best[1]

def canon(p, H, c):
    """the canonical form (j, q, d) of the key (p, H, c)"""
    j, g = toRep[H]
    p1 = mul(mul(g, p), inv(g))
    cls = classes(H); ci = {cc: i for i, cc in enumerate(repcls[j])}
    c1 = [0] * len(c)
    for i, cc in enumerate(cls): c1[ci[cjm(g, cc)]] = c[i]
    oi, h = to_start(j, p1)
    c2 = [0] * len(c)
    for i, cc in enumerate(repcls[j]): c2[ci[cjm(h, cc)]] = c1[i]
    best = None
    for sp in pdata[j]['orbits'][oi][2]:
        c3 = [0] * len(c)
        for i, x in enumerate(c2): c3[sp[i]] = x
        t = tuple(c3)
        if best is None or t < best: best = t
    return (j, oi, best)

def stabsize(key):
    j, oi, d = key
    _, size, grp = pdata[j]['orbits'][oi]
    fix = sum(1 for sp in grp if all(d[sp[i]] == d[i] for i in range(len(d))))
    return NSUB[j] // size * fix // len(grp)

def state(key):
    j, oi, d = key
    return (pdata[j]['orbits'][oi][0], REPS[j], d)

if __name__ == '__main__':
    print('orbits of elements per class:', [len(d['orbits']) for d in pdata])
