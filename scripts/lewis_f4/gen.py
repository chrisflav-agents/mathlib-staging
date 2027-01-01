"""Group tables of F₄: elements in breadth-first order (right multiplication by the simple
reflections), the 24 reflections ordered by element index, right multiplication by reflections
and conjugation of reflections. Also the reflection subgroups and their classes."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from model import S, ID, mul, inv, LONG_PERMS

G = [ID]; tree = [None]; idx = {ID: 0}
for e, x in enumerate(G):
    for i, s in enumerate(S):
        y = mul(x, s)
        if y not in idx:
            idx[y] = len(G); G.append(y); tree.append((e, i))
NG = len(G)
assert NG == 1152
refl = sorted(set(idx[mul(mul(x, s), inv(x))] for x in G for s in S))
n = len(refl)
assert n == 24
ridx = {g: k for k, g in enumerate(refl)}
conj = [[ridx[idx[mul(mul(G[refl[a]], G[refl[b]]), G[refl[a]])]] for b in range(n)]
        for a in range(n)]
rmul = [[idx[mul(G[e], G[refl[k]])] for k in range(n)] for e in range(NG)]
islong = [G[refl[k]] in LONG_PERMS for k in range(n)]

def prod(t, e=0):
    for k in t: e = rmul[e][k]
    return e

def conjclose(mask):
    while True:
        new = mask
        for a in range(n):
            if mask >> a & 1:
                for b in range(n):
                    if mask >> b & 1: new |= 1 << conj[a][b]
        if new == mask: return mask
        mask = new

def elements(mask):
    S_ = {0}; fr = [0]
    while fr:
        x = fr.pop()
        for k in range(n):
            if mask >> k & 1:
                y = rmul[x][k]
                if y not in S_: S_.add(y); fr.append(y)
    return S_

_subs = {}
def subdata(rmask):
    """Elements and classes (list of masks, ordered by least element) of a reflection subgroup
    given by its (conjugation closed) mask of reflections."""
    if rmask not in _subs:
        els = elements(rmask)
        assert conjclose(rmask) == rmask
        assert sum(1 << k for k in range(n) if refl[k] in els) == rmask
        cls = []; seen = 0
        for k in range(n):
            if rmask >> k & 1 and not seen >> k & 1:
                orb = 1 << k; fr = [k]
                while fr:
                    c = fr.pop()
                    for s in range(n):
                        if rmask >> s & 1:
                            d = conj[s][c]
                            if not orb >> d & 1: orb |= 1 << d; fr.append(d)
                cls.append(orb); seen |= orb
        _subs[rmask] = dict(els=els, classes=cls)
    return _subs[rmask]

def all_subgroups():
    """All reflection subgroups, as conjugation closed masks, closing {0} under adding a
    reflection."""
    res = {0}; fr = [0]
    while fr:
        m = fr.pop()
        for k in range(n):
            if not m >> k & 1:
                m2 = conjclose(m | 1 << k)
                if m2 not in res: res.add(m2); fr.append(m2)
    return sorted(res, key=lambda m: (bin(m).count('1'), m))
