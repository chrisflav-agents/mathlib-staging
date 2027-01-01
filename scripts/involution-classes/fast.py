"""Bitmask implementation of cc2 (same definition as coxeter.py, faster).

Subsets of the vertex set are bitmasks.  `central(mask)` tells whether every
component of the induced diagram is of a type with central longest element;
the result depends only on the induced labels and is cached on them.
"""

from itertools import combinations

from coxeter import INF, connected_type, components, is_central_type, edges

_cache = {}


def _induced_key(verts, m):
    return tuple(m(a, b) for a, b in combinations(verts, 2))


def central(verts, m):
    key = (len(verts), _induced_key(verts, m))
    r = _cache.get(key)
    if r is None:
        r = True
        for c in components(verts, m):
            t = connected_type(c, m)
            if t is None or not is_central_type(t):
                r = False
                break
        _cache[key] = r
    return r


def cc2_terms_fast(n, m, full_infinite=True):
    """Return [|pi_0(Gamma^k)| for k = 1..n].  If `full_infinite` the whole
    diagram is known to be non-spherical, so Gamma^n is empty."""
    verts_of = {}
    for mask in range(1, 1 << n):
        vs = [i for i in range(n) if mask >> i & 1]
        k = len(vs)
        if k == n and full_infinite:
            continue
        if central(vs, m):
            verts_of.setdefault(k, []).append(mask)
    comm = [sum(1 << j for j in range(n) if j != i and m(i, j) == 2) for i in range(n)]
    oddpairs = [(i, j) for i in range(n) for j in range(i + 1, n)
                if m(i, j) != INF and m(i, j) % 2 == 1]
    terms = []
    for k in range(1, n + 1):
        vs = verts_of.get(k, [])
        if not vs:
            terms.append(0)
            continue
        present = set(vs)
        parent = {v: v for v in vs}

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        for i, j in oddpairs:
            both = comm[i] & comm[j]
            for J in vs:
                if J >> i & 1 and not J >> j & 1:
                    Y = J & ~(1 << i)
                    if Y & ~both == 0:
                        K = Y | (1 << j)
                        if K in present:
                            parent[find(J)] = find(K)
        terms.append(len({find(v) for v in vs}))
    return terms
