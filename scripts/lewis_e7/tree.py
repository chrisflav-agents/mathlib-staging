"""Backtrack trees for the stabilizer chain certificate (see `blueprint/lewis-e7.md`).

For a representative with invariants x = (p, H, O) and a base b_0, ..., b_{m-1}, a node is a
partial map π = (b_j ↦ y_j)_{j<i}; S_π is the set of g in Stab(x) with g b_j = y_j. The candidates
for the image of a root r under g ∈ S_π are the roots z with colour(z) = colour(r) and
<z, p^k y_j> = <r, p^k b_j> for all j < i and all k. A node is *dead* if some root has no
candidate. The identity node of level i (y_j = b_j) has the candidates Y_i of b_i; each is
either in the orbit of b_i under the stabilizer chain of E (then it is reduced to the identity
node of level i + 1) or dead, with a subtree of dead nodes. Reports the tree sizes."""
import os, sys, pickle, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from chaintest import *

REFINE = os.environ.get('REFINE') == '1'
KMAX = int(os.environ.get('KMAX', '1000'))

class Rep:
    def __init__(self, p, H, O):
        self.ps = powers(p)[:KMAX]; self.H = H; self.O = O
        self.col = [colour(y, self.ps, H, O) for y in range(NR)]
        if REFINE:
            c1 = self.col
            self.col = [(c1[y], tuple(sorted((c1[z], IP[y][z]) for z in range(NR))))
                        for y in range(NR)]
        # rel[y][z] = (<y, p^k z>)_k
        self.rel = [[tuple(IP[y][q[z]] for q in self.ps) for z in range(NR)] for y in range(NR)]
        self.bycol = {}
        for y in range(NR): self.bycol.setdefault(self.col[y], []).append(y)
    def cands(self, r, pi):
        rel = self.rel
        return [z for z in self.bycol[self.col[r]]
                if all(rel[z][y] == rel[r][b] for b, y in pi)]
    def dead(self, pi, roots=range(NR)):
        return any(not self.cands(r, pi) for r in roots)

def greedy2(R):
    base = []; sizes = []
    while True:
        pi = [(b, b) for b in base]
        ys = {b: len(R.cands(b, pi)) for b in range(NR)}
        if all(ys[i] == 1 for i in range(RANK)): return base, sizes
        b = min((b for b in ys if ys[b] > 1), key=lambda b: (ys[b], b))
        base.append(b); sizes.append(ys[b])

def search(R, base, pi, budget):
    """(live, nodes): whether some g in S_π could exist (a full consistent leaf), nodes used"""
    nodes = 1
    if R.dead(pi): return False, nodes
    i = len(pi)
    ext = base + [a for a in range(RANK) if a not in base]
    if i == len(ext): return True, nodes
    for z in R.cands(ext[i], pi):
        live, n = search(R, base, pi + [(ext[i], z)], budget)
        nodes += n
        if live: return True, nodes
        if nodes > budget: return True, nodes
    return False, nodes

def analyse(R, base):
    """per level: (|Y_i|, live candidates, dead nodes)"""
    out = []
    for i in range(len(base)):
        pi = [(b, b) for b in base[:i]]
        Y = R.cands(base[i], pi)
        live = 0; deadn = 0
        for z in Y:
            if z == base[i]: live += 1; continue
            ok, n = search(R, base, pi + [(base[i], z)], 10 ** 5)
            if ok: live += 1
            else: deadn += n
        out.append((len(Y), live, deadn))
    return out

if __name__ == '__main__':
    levels = pickle.load(open('keys16.pkl', 'rb'))
    mins = pickle.load(open('mins.pkl', 'rb'))
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    t0 = time.time(); tot = Counter(); worst = []
    res = {}
    for idx in range(lo, min(hi, len(mins))):
        L, k = mins[idx]
        w = tuple_of(levels, L, k)
        p, H, O = invariants(w)
        R = Rep(p, H, O)
        base, sz = greedy2(R)
        a = analyse(R, base)
        prod = 1
        for _, live, _ in a: prod *= live
        assert prod == stabsize(k), (k, a, stabsize(k))
        dn = sum(x[2] for x in a); tot['dead'] += dn; tot['cands'] += sum(x[0] for x in a)
        res[idx] = (w, base, a)
        worst.append((dn, idx, a))
    worst.sort(reverse=True)
    print(lo, hi, dict(tot), 'worst', worst[:5], round(time.time() - t0, 1), flush=True)
    pickle.dump(res, open(f'tree{int(REFINE)}k{KMAX}_{lo}_{hi}.pkl', 'wb'))
