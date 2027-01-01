"""Coxeter diagrams, spherical types and the involution-count formula of
Reimann--Santos Rego--Schwer--Varghese (Algebr. Represent. Theory 28 (2025),
arXiv 2404.03283, Thm 1.1):

    cc2(W_Gamma) = sum_k |pi_0(Gamma^k)|.

A diagram of rank n is a tuple of labels for the edges (i, j), i < j, in the
order given by `edges(n)`.  A label is an int >= 2 or INF (= 0, as in
mathlib's `CoxeterMatrix`).  Label 2 means "no edge" (commuting generators).
"""

import math
from itertools import combinations

INF = 0
REP_LABELS = (2, 3, 4, 5, 6, 7, INF)


def edges(n):
    return [(i, j) for i in range(n) for j in range(i + 1, n)]


def label_fn(n, labels):
    """Return m(i, j) for the diagram given by the label tuple."""
    idx = {e: t for t, e in enumerate(edges(n))}

    def m(i, j):
        if i == j:
            return 1
        return labels[idx[(min(i, j), max(i, j))]]

    return m


def components(verts, m):
    """Connected components of the Coxeter graph (edges = labels != 2)."""
    verts = list(verts)
    seen, comps = set(), []
    for v in verts:
        if v in seen:
            continue
        comp, stack = [], [v]
        seen.add(v)
        while stack:
            x = stack.pop()
            comp.append(x)
            for y in verts:
                if y not in seen and m(x, y) != 2:
                    seen.add(y)
                    stack.append(y)
        comps.append(sorted(comp))
    return comps


def connected_type(comp, m):
    """Type of a connected diagram on the vertex list `comp`, or None if the
    Coxeter group is infinite.  Uses the classification of finite Coxeter
    groups (Coxeter 1935; Bourbaki, Lie VI sec. 4 Thm 1)."""
    r = len(comp)
    if r == 1:
        return ("A", 1)
    if r == 2:
        a = m(comp[0], comp[1])
        return None if a == INF else ("I", a)
    es = [(x, y) for x, y in combinations(comp, 2) if m(x, y) != 2]
    if any(m(x, y) not in (3, 4, 5) for x, y in es):
        return None
    if len(es) != r - 1:  # connected with r-1 edges <=> tree
        return None
    deg = {v: 0 for v in comp}
    for x, y in es:
        deg[x] += 1
        deg[y] += 1
    if max(deg.values()) > 3:
        return None
    branch = [v for v in comp if deg[v] == 3]
    if len(branch) > 1:
        return None
    if branch:
        if any(m(x, y) != 3 for x, y in es):
            return None
        c = branch[0]
        arms = []
        for start in [y for y in comp if y != c and m(c, y) != 2]:
            length, prev, cur = 1, c, start
            while True:
                nxt = [y for y in comp if y not in (prev, cur) and m(cur, y) != 2]
                if not nxt:
                    break
                prev, cur = cur, nxt[0]
                length += 1
            arms.append(length)
        a, b, cc = sorted(arms)
        if a == 1 and b == 1:
            return ("D", r)
        if a == 1 and b == 2 and cc in (2, 3, 4):
            return ("E", r)
        return None
    # a path: list its labels in order
    end = [v for v in comp if deg[v] == 1][0]
    path, prev, cur = [end], None, end
    while len(path) < r:
        nxt = [y for y in comp if y != cur and y != prev and m(cur, y) != 2][0]
        prev, cur = cur, nxt
        path.append(cur)
    labs = [m(path[t], path[t + 1]) for t in range(r - 1)]
    big = [t for t, a in enumerate(labs) if a != 3]
    if not big:
        return ("A", r)
    if len(big) > 1:
        return None
    t, a = big[0], labs[big[0]]
    at_end = t in (0, r - 2)
    if a == 4:
        if at_end:
            return ("B", r)
        if r == 4:
            return ("F", 4)
        return None
    # a == 5
    if at_end and r <= 4:
        return ("H", r)
    return None


def is_central_type(t):
    """Irreducible spherical types whose longest element is central
    (C4, Lemma 'Center of a Coxeter group' / Fig. 'Tabelle')."""
    kind, r = t
    if kind == "A":
        return r == 1
    if kind == "I":
        return r % 2 == 0  # I2(m), m even (B2 = I2(4), G2 = I2(6))
    if kind == "B":
        return True
    if kind == "D":
        return r % 2 == 0
    if kind == "E":
        return r in (7, 8)
    if kind == "F":
        return True
    if kind == "H":
        return True
    return False


def is_spherical(verts, m):
    return all(connected_type(c, m) is not None for c in components(verts, m))


def is_central_spherical(verts, m):
    for c in components(verts, m):
        t = connected_type(c, m)
        if t is None or not is_central_type(t):
            return False
    return True


def is_odd(a):
    return a != INF and a % 2 == 1


def odd_graph(n, m, k):
    """The k-odd graph: vertices are k-subsets J with every component of a
    central type; J ~ K iff J = Y + l, K = Y + m with m(l, m) odd and both
    l, m commuting with every element of Y.  (C4 Def. 'odd-adjacent'
    unfolds to this: l and m lie in the (Z/2)^l factors, which commute with
    the complementary factor X and with the rest of L resp. M.)"""
    verts = [J for J in combinations(range(n), k) if is_central_spherical(J, m)]
    vs = set(verts)
    es = []
    for J in verts:
        for K in verts:
            if J < K:
                d1 = set(J) - set(K)
                d2 = set(K) - set(J)
                if len(d1) == 1:
                    (l,), (mm,) = d1, d2
                    Y = set(J) & set(K)
                    if is_odd(m(l, mm)) and all(m(l, y) == 2 and m(mm, y) == 2 for y in Y):
                        es.append((J, K))
    return verts, es


def count_components(verts, es):
    parent = {v: v for v in verts}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for a, b in es:
        parent[find(a)] = find(b)
    return len({find(v) for v in verts})


def cc2_terms(n, labels):
    m = label_fn(n, labels)
    return [count_components(*odd_graph(n, m, k)) for k in range(1, n + 1)]


def cc2(n, labels):
    return sum(cc2_terms(n, labels))


def is_irreducible(n, labels):
    return len(components(range(n), label_fn(n, labels))) == 1


def gram_positive_definite(verts, m):
    """Sylvester/Cholesky test of the cosine matrix -cos(pi/m_ij)."""
    verts = list(verts)
    r = len(verts)
    g = [[0.0] * r for _ in range(r)]
    for a in range(r):
        for b in range(r):
            if a == b:
                g[a][b] = 1.0
            else:
                x = m(verts[a], verts[b])
                g[a][b] = -1.0 if x == INF else -math.cos(math.pi / x)
    # Cholesky
    L = [[0.0] * r for _ in range(r)]
    for i in range(r):
        for j in range(i + 1):
            s = g[i][j] - sum(L[i][t] * L[j][t] for t in range(j))
            if i == j:
                if s <= 1e-9:
                    return False
                L[i][i] = math.sqrt(s)
            else:
                L[i][j] = s / L[j][j]
    return True
