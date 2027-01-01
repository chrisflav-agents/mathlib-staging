"""The reflection subgroups of E₇ (as masks of their reflections) and their conjugacy classes.
Writes `subgroups.pkl`: `toRep` (mask -> (class index, g with g H g^-1 = R_j)), and for each class
a representative with its size, order, reflection classes and normalizer order."""
import os, sys, pickle, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from model import *

def all_subgroups():
    res = {0}; fr = [0]
    while fr:
        m = fr.pop()
        for k in range(NP):
            if not m >> k & 1:
                m2 = conjclose(m | 1 << k)
                if m2 not in res: res.add(m2); fr.append(m2)
    return res

def typ(mask):
    """Cartan type of the reflection subgroup, from its simple system"""
    from collections import Counter
    # positive roots of the subgroup: reflections of mask (roots k < NP are positive)
    ps = list(bits(mask)); pset = set(ps)
    # simple roots: positive roots not sums of two positive roots of the subsystem
    vec = [ROOTS[k] for k in ps]
    vs = set(vec)
    simple = [v for v in vec if not any(tuple(a - b for a, b in zip(v, u)) in vs for u in vec)]
    # components by non-orthogonality
    comp = []; left = list(simple)
    while left:
        c = [left.pop()]; i = 0
        while i < len(c):
            for u in list(left):
                if ipv(u, c[i]) != 0: left.remove(u); c.append(u)
            i += 1
        comp.append(c)
    names = []
    for c in comp:
        n = len(c); npos = sum(1 for v in vec if any(ipv(v, u) for u in c))
        # number of positive roots of the component: roots in the span of c
        cset = c
        # count positive roots orthogonal to the other components is complicated; use degrees
        deg = [sum(1 for u in c if u != v and ipv(u, v)) for v in c]
        if max(deg, default=0) <= 2 and deg.count(1) <= 2: names.append(f'A{n}')
        elif n == 4 or sorted(deg)[-1] == 3 and (n < 6 or _dtype(c)): names.append(f'D{n}')
        else: names.append(f'E{n}')
    return ''.join(sorted(names, key=lambda s: (-int(s[1:]), s)))

def _dtype(c):
    # D_n vs E_n: in D_n the branch vertex has two leaf neighbours
    deg = {v: [u for u in c if u != v and ipv(u, v)] for v in c}
    b = next(v for v in c if len(deg[v]) == 3)
    return sum(1 for u in deg[b] if len(deg[u]) == 1) >= 2

if __name__ == '__main__':
    t0 = time.time()
    # classes up to conjugacy: close a representative under adding a reflection; a new subgroup
    # that is not in a known orbit starts a new class, whose orbit is computed by conjugating
    # with the simple reflections
    toRep = {}; reps = []; queue = [0]
    def new_class(m):
        j = len(reps); toRep[m] = (j, ID); fr = [m]; size = 1
        while fr:
            H = fr.pop(); g0 = toRep[H][1]          # g0 H g0^-1 = R
            for s in S:
                H2 = cjm(s, H)
                if H2 not in toRep:
                    toRep[H2] = (j, mul(g0, s)); fr.append(H2); size += 1
        reps.append(dict(mask=m, nrefl=bin(m).count('1'), size=size, normalizer=ORDER // size,
                         classes=classes(m), type=typ(m)))
    new_class(0)
    i = 0
    while i < len(reps):
        R = reps[i]['mask']
        for k in range(NP):
            if not R >> k & 1:
                m2 = conjclose(R | 1 << k)
                if m2 not in toRep: new_class(m2)
        i += 1
    print('reflection subgroups', len(toRep), 'up to conjugacy', len(reps),
          round(time.time() - t0, 1))
    order = sorted(range(len(reps)), key=lambda j: (reps[j]['nrefl'], reps[j]['type']))
    pos_ = {j: a for a, j in enumerate(order)}
    reps = [reps[j] for j in order]
    toRep = {m: (pos_[j], g) for m, (j, g) in toRep.items()}
    for j, r in enumerate(reps):
        print(j, r['type'], r['nrefl'], 'classes', [bin(c).count('1') for c in r['classes']],
              'conjugates', r['size'], 'normalizer', r['normalizer'])
    pickle.dump(dict(toRep=toRep, reps=reps), open('subgroups.pkl', 'wb'))
