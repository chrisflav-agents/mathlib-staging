"""The stabilizers of the invariants x = (p, H, O) of the representatives, by the stabilizer
chain of `tree.py` (refined colours, relations with p^0 and p^1): for each level a transversal
(an element of the stabilizer fixing the earlier base points for every live candidate, from a
consistent leaf of the search), so the stabilizer is U_0 U_1 ... U_{m-1}. Writes `stabs.pkl`:
dict rep index -> (base, ord, transversals (list of dicts candidate -> perm), order)."""
import os, sys, time
os.environ.setdefault('REFINE', '1'); os.environ.setdefault('KMAX', '2')
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
import tree

SIMPLE_VEC = [tuple(1 if j == i else 0 for j in range(RANK)) for i in range(RANK)]

def perm_from_simple(ys):
    """the permutation mapping the simple root i to the root ys[i] (linear extension)"""
    vs = [ROOTS[y] for y in ys]
    out = []
    for r in ROOTS:
        v = tuple(sum(r[i] * vs[i][c] for i in range(RANK)) for c in range(RANK))
        if v not in RIDX: return None
        out.append(RIDX[v])
    return bytes(out) + TAIL

def leaf(R, ord_, pi):
    """a consistent leaf extending pi (all points of ord_ assigned), or None"""
    if R.dead(pi): return None
    i = len(pi)
    if i == len(ord_): return pi
    for z in R.cands(ord_[i], pi):
        l = leaf(R, ord_, pi + [(ord_[i], z)])
        if l is not None: return l
    return None

def stabilizer(w):
    p, H, c = key(w); O = oddmask(w)
    R = tree.Rep(p, H, O)
    base, _ = tree.greedy2(R)
    ord_ = base + [a for a in range(RANK) if a not in base]
    trans = []
    for i, b in enumerate(base):
        pi = [(bb, bb) for bb in base[:i]]
        U = {}
        for z in R.cands(b, pi):
            l = leaf(R, ord_, pi + [(b, z)])
            if l is None: continue
            img = dict(l)
            g = perm_from_simple([img[a] for a in range(RANK)])
            assert g is not None and all(g[bb] == bb for bb in base[:i]) and g[b] == z
            assert mul(mul(g, p), inv(g)) == p and cjm(g, H) == H and cjm(g, O) == O
            U[z] = g
        trans.append(U)
    order = 1
    for U in trans: order *= len(U)
    return base, ord_, trans, order

def elements(st):
    base, ord_, trans, order = st
    els = [ID]
    for U in reversed(trans):
        els = [mul(u, e) for u in U.values() for e in els]
    return els

if __name__ == '__main__':
    reps, rks, rgs = pickle.load(open('reps.pkl', 'rb'))
    t0 = time.time(); out = {}
    for i, w in enumerate(reps):
        out[i] = stabilizer(w)
        assert out[i][3] == stabsize(rks[i]), (i, out[i][3], stabsize(rks[i]))
    print('stabilizers', sum(v[3] for v in out.values()), 'transversal elements',
          sum(len(U) for v in out.values() for U in v[2]), round(time.time() - t0, 1))
    pickle.dump(out, open('stabs.pkl', 'wb'))
