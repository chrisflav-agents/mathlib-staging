"""The Coxeter group of type H₄ as permutations of its 120 roots (the vertices of the 600-cell).

Roots are computed in floating point and matched to the nearest root, which is exact enough
since distinct roots are at distance at least 0.6. The simple roots follow the Coxeter matrix
`CoxeterMatrix.H₄` of mathlib: m(0,1) = 3, m(1,2) = 3, m(2,3) = 5. Permutations are tuples `p`
with `p[i]` the image of `i`; `mul(p, q)` is `p ∘ q` (as in `Equiv.Perm`).
"""
import itertools, math

PHI = (1 + 5 ** 0.5) / 2

def _even_perms(n):
    for p in itertools.permutations(range(n)):
        inv = sum(1 for i in range(n) for j in range(i + 1, n) if p[i] > p[j])
        if inv % 2 == 0: yield p

def _roots():
    rs = []
    for i in range(4):
        for s in (1, -1):
            v = [0.0] * 4; v[i] = s; rs.append(tuple(v))
    for signs in itertools.product((0.5, -0.5), repeat=4): rs.append(signs)
    base = (PHI / 2, 0.5, 1 / (2 * PHI), 0.0)
    for p in _even_perms(4):
        for signs in itertools.product((1, -1), repeat=3):
            v = [0.0] * 4
            for k in range(4): v[p[k]] = base[k] * (signs[k] if k < 3 else 1)
            rs.append(tuple(v))
    return rs

ROOTS = _roots()
assert len(ROOTS) == 120

def dot(a, b): return sum(x * y for x, y in zip(a, b))

def _key(v): return tuple(round(x * 1000) for x in v)
RIDX = {_key(r): i for i, r in enumerate(ROOTS)}
assert len(RIDX) == 120

def refl_vec(r, v):
    d = 2 * dot(v, r) / dot(r, r)
    return tuple(x - d * y for x, y in zip(v, r))

def perm_of_root(r):
    return tuple(RIDX[_key(refl_vec(r, v))] for v in ROOTS)

def _simple_roots():
    f = (1.0, 0.31, 0.097, 0.0131)
    pos = [r for r in ROOTS if dot(r, f) > 0]
    posk = set(_key(r) for r in pos)
    # r is simple iff its reflection permutes the other positive roots
    simple = [r for r in pos
              if all(_key(refl_vec(r, s)) in posk for s in pos if _key(s) != _key(r))]
    assert len(simple) == 4
    def m(a, b):
        c = -dot(a, b)
        for k in (2, 3, 5):
            if abs(c - math.cos(math.pi / k)) < 1e-9: return k
        raise ValueError
    # order as a path 0 - 1 - 2 =5= 3
    for p in itertools.permutations(simple):
        if [m(p[0], p[1]), m(p[1], p[2]), m(p[2], p[3]), m(p[0], p[2]), m(p[0], p[3]),
                m(p[1], p[3])] == [3, 3, 5, 2, 2, 2]:
            return list(p)
    raise ValueError

SIMPLE_ROOTS = _simple_roots()
S = [perm_of_root(r) for r in SIMPLE_ROOTS]
ID = tuple(range(120))

def mul(p, q): return tuple([p[i] for i in q])

def inv(p):
    q = [0] * len(p)
    for i, j in enumerate(p): q[j] = i
    return tuple(q)

def order(p):
    k, x = 1, p
    while x != ID: x = mul(x, p); k += 1
    return k

M = [[1, 3, 2, 2], [3, 1, 3, 2], [2, 3, 1, 5], [2, 2, 5, 1]]
for i in range(4):
    for j in range(4):
        assert order(mul(S[i], S[j])) == M[i][j]

REFL_PERMS = sorted(set(perm_of_root(r) for r in ROOTS))
assert len(REFL_PERMS) == 60
