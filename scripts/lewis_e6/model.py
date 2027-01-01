"""The Coxeter group of type E₆ as permutations of its 72 roots.

Roots are integer vectors in the basis of simple roots, generated from the simple roots by the
simple reflections `s_i(v) = v - <v, α_i^∨> α_i` (Cartan matrix of the simply laced diagram). The
simple roots follow the Coxeter matrix `CoxeterMatrix.E₆` of mathlib (Bourbaki numbering): the
edges are 0-2, 1-3, 2-3, 3-4, 4-5. Permutations are tuples `p` with `p[i]` the image of `i`;
`mul(p, q)` is `p ∘ q` (as in `Equiv.Perm`).
"""
RANK = 6
M = [[1, 2, 3, 2, 2, 2], [2, 1, 2, 3, 2, 2], [3, 2, 1, 3, 2, 2], [2, 3, 3, 1, 3, 2],
     [2, 2, 2, 3, 1, 3], [2, 2, 2, 2, 3, 1]]
CARTAN = [[2 if i == j else (-1 if M[i][j] == 3 else 0) for j in range(RANK)]
          for i in range(RANK)]

def srefl(i, v):
    c = sum(v[j] * CARTAN[j][i] for j in range(RANK))   # <v, α_i^∨>
    w = list(v); w[i] -= c
    return tuple(w)

def _roots():
    simple = [tuple(1 if j == i else 0 for j in range(RANK)) for i in range(RANK)]
    rs = list(simple); seen = set(rs)
    for v in rs:
        for i in range(RANK):
            w = srefl(i, v)
            if w not in seen: seen.add(w); rs.append(w)
    # positive roots first (in order of height), then their negatives
    pos = sorted((r for r in rs if sum(r) > 0), key=lambda r: (sum(r), [-x for x in r]))
    return pos + [tuple(-x for x in r) for r in pos]

ROOTS = _roots()
NROOTS = len(ROOTS)
assert NROOTS == 72
RIDX = {r: i for i, r in enumerate(ROOTS)}

S = [tuple(RIDX[srefl(i, v)] for v in ROOTS) for i in range(RANK)]
ID = tuple(range(NROOTS))
ORDER = 51840

def mul(p, q): return tuple([p[i] for i in q])

def inv(p):
    q = [0] * len(p)
    for i, j in enumerate(p): q[j] = i
    return tuple(q)

def order(p):
    k, x = 1, p
    while x != ID: x = mul(x, p); k += 1
    return k

for i in range(RANK):
    for j in range(RANK):
        assert order(mul(S[i], S[j])) == M[i][j]
