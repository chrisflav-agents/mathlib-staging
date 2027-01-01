"""The Coxeter group of type F₄ as permutations of its 24 short roots.

Roots are scaled by 2 so that all coordinates are integers. The simple roots follow the Coxeter
matrix `CoxeterMatrix.F₄` of mathlib: m(0,1) = 3, m(1,2) = 4, m(2,3) = 3 (0, 1 long; 2, 3 short).
Permutations are tuples `p` with `p[i]` the image of `i`; `mul(p, q)` is `p ∘ q` (as in
`Equiv.Perm`).
"""
import itertools

def _short_roots():
    rs = []
    for i in range(4):
        for s in (2, -2):
            v = [0, 0, 0, 0]; v[i] = s; rs.append(tuple(v))
    for signs in itertools.product((1, -1), repeat=4):
        rs.append(signs)
    return sorted(rs)

def _long_roots():
    rs = []
    for i, j in itertools.combinations(range(4), 2):
        for si in (2, -2):
            for sj in (2, -2):
                v = [0, 0, 0, 0]; v[i] = si; v[j] = sj; rs.append(tuple(v))
    return rs

SHORT = _short_roots()
ROOTS = _long_roots() + SHORT
assert len(SHORT) == 24 and len(ROOTS) == 48
SIDX = {r: i for i, r in enumerate(SHORT)}

def dot(a, b): return sum(x * y for x, y in zip(a, b))

def refl_vec(r, v):
    d = 2 * dot(v, r) // dot(r, r)
    assert 2 * dot(v, r) % dot(r, r) == 0
    return tuple(x - d * y for x, y in zip(v, r))

def perm_of_root(r):
    return tuple(SIDX[refl_vec(r, v)] for v in SHORT)

# simple roots (scaled by 2): a0 = e2 - e3, a1 = e3 - e4, a2 = e4, a3 = (e1 - e2 - e3 - e4)/2
SIMPLE_ROOTS = [(0, 2, -2, 0), (0, 0, 2, -2), (0, 0, 0, 2), (1, -1, -1, -1)]
S = [perm_of_root(r) for r in SIMPLE_ROOTS]
ID = tuple(range(24))

def mul(p, q): return tuple(p[q[i]] for i in range(len(q)))

def inv(p):
    q = [0] * len(p)
    for i, j in enumerate(p): q[j] = i
    return tuple(q)

def order(p):
    k, x = 1, p
    while x != ID: x = mul(x, p); k += 1
    return k

M = [[1, 3, 2, 2], [3, 1, 4, 2], [2, 4, 1, 3], [2, 2, 3, 1]]
for i in range(4):
    for j in range(4):
        assert order(mul(S[i], S[j])) == M[i][j]

# positive roots: reflection perms, one per pair ±r
REFL_PERMS = sorted(set(perm_of_root(r) for r in ROOTS))
assert len(REFL_PERMS) == 24
LONG_PERMS = set(perm_of_root(r) for r in _long_roots())
