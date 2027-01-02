"""Refined Condition IV (the HKS shortcut, arXiv:1304.5990 Lemmas 3.35-3.37, used by Jeong Thm 11):
F passes the shortcut test if for every chamber C there are opposite universal vertices v, w
such that F+{v,w} lies in an apartment and C+{v,w} lies in an apartment.
Apartments = non-crossing spanning trees T; vertex P lies in A_T iff every block of P is connected in T."""
import sys, itertools, pickle, jeong

def nc_trees(n):
    pts = list(range(n))
    edges = [(a, b) for a, b in itertools.combinations(pts, 2)]
    def cr(e, f):
        a, b = e; c, d = f
        if len({a, b, c, d}) < 4: return False
        return (a < c < b) != (a < d < b)
    res = []
    def find(par, x):
        while par[x] != x: x = par[x]
        return x
    def rec(k, chosen, par):
        if len(chosen) == n - 1:
            res.append(tuple(chosen)); return
        if k == len(edges): return
        if len(edges) - k < n - 1 - len(chosen): return
        e = edges[k]
        ra, rb = find(par, e[0]), find(par, e[1])
        if ra != rb and not any(cr(e, f) for f in chosen):
            p2 = list(par); p2[ra] = rb
            chosen.append(e); rec(k + 1, chosen, p2); chosen.pop()
        rec(k + 1, chosen, par)
    rec(0, [], list(range(n)))
    return res

def connected_in(block, tree_adj):
    b = set(block); start = next(iter(b)); seen = {start}; st = [start]
    while st:
        x = st.pop()
        for y in tree_adj[x]:
            if y in b and y not in seen: seen.add(y); st.append(y)
    return seen == b

def setup(n):
    nc = jeong.NC(n)
    trees = nc_trees(n)
    N = len(nc.inner)
    elt_trees = [0] * N  # bitset over trees
    for t, T in enumerate(trees):
        adj = {i: [] for i in range(n)}
        for a, b in T: adj[a].append(b); adj[b].append(a)
        for k, p in enumerate(nc.inner):
            if all(len(b) < 2 or connected_in(b, adj) for b in p):
                elt_trees[k] |= 1 << t
    # opposite universal pairs: sigma=[a..b], tau=[b..a-1] cyclic arcs, |sigma|,|tau|>=2
    pairs = []
    for a in range(n):
        for s in range(2, n):
            b = (a + s - 1) % n
            sigma = frozenset((a + k) % n for k in range(s))
            tau = frozenset((b + k) % n for k in range(n + 1 - s))
            v = jeong.canon([sigma] + [frozenset([x]) for x in range(n) if x not in sigma])
            w = jeong.canon([tau] + [frozenset([x]) for x in range(n) if x not in tau])
            pairs.append((nc.idx[v], nc.idx[w]))
    pairs = sorted(set(tuple(sorted(p)) for p in pairs))
    return nc, trees, elt_trees, pairs

def goodmask(F, elt_trees, pairs, full):
    t = full
    for k in F: t &= elt_trees[k]
    m = 0
    if t == 0: return 0
    for j, (v, w) in enumerate(pairs):
        if t & elt_trees[v] & elt_trees[w]: m |= 1 << j
    return m

def main(n):
    nc, trees, elt_trees, pairs = setup(n)
    full = (1 << len(trees)) - 1
    print("n", n, "trees", len(trees), "opposite universal pairs", len(pairs))
    byrank = {}
    for k, r in enumerate(nc.rk): byrank.setdefault(r, []).append(k)
    cm = set()
    def rec(chain, t):
        if len(chain) == n - 2:
            m = 0
            for j, (v, w) in enumerate(pairs):
                if t & elt_trees[v] & elt_trees[w]: m |= 1 << j
            cm.add(m); return
        for q in byrank[len(chain) + 1]:
            if not chain or nc.lt[chain[-1]][q]:
                chain.append(q); rec(chain, t & elt_trees[q]); chain.pop()
    rec([], full)
    print("distinct chamber masks", len(cm), "min popcount", min(bin(m).count('1') for m in cm))
    bad = pickle.load(open(f'bad{n}.pkl', 'rb'))[0] if n == 8 else None
    if bad is None:
        bad = [F for F in nc.chains()]
    surv = []
    for F in bad:
        mF = goodmask(F, elt_trees, pairs, full)
        Fd = [nc.dualidx[k] for k in F]
        mD = goodmask(Fd, elt_trees, pairs, full)
        sF = any(m & mF == 0 for m in cm)   # refined IV holds for F
        sD = any(m & mD == 0 for m in cm)
        if sF and sD: surv.append(F)
    print("chains tested", len(bad), "survive refined IV (F and F*)", len(surv))
    def show(F): return [sorted(sorted(x + 1 for x in b) for b in nc.inner[k] if len(b) > 1) for k in F]
    for F in surv[:30]: print(show(F), "dual", show([nc.dualidx[k] for k in F]))
    pickle.dump(surv, open(f'surv{n}.pkl', 'wb'))

if __name__ == "__main__":
    main(int(sys.argv[1]))
