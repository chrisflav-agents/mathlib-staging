"""Tightness of the root invariants for the stabilizer chain: for each minimal orbit (tuple w with
invariants x = (p, H, O)) and a base b_0, ..., b_6 of roots, the candidates Y_i for the image of
b_i under an element of Stab(x) fixing b_0, ..., b_{i-1} are the roots with the same colour as b_i
and the same inner products with the p^k b_j (j < i). Reports prod |Y_i| / |Stab(x)| (1 = tight)."""
import os, sys, pickle, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from model import *
from canon import canon_conj, canon, REPS, stabsize, pdata, repcls
from collections import Counter

_tup = {}
def tuple_of(levels, L, k):
    """a tuple of reflections with key in the orbit k: if g conjugates the key of the parent
    tuple w to the canonical state of the parent orbit, then w + [g^-1 t g] has a key in the orbit k"""
    if L == 0: return ()
    if (L, k) in _tup: return _tup[(L, k)]
    kp, t = levels[L][k]
    wp = tuple_of(levels, L - 1, kp)
    p, H, O = invariants(wp)
    key, g = canon_conj(p, H, counts(wp, H))
    assert key == kp
    w = wp + (pos(inv(g)[t]),)
    _tup[(L, k)] = w
    return w

def counts(w, H):
    return tuple(sum(1 for t in w if c >> t & 1) for c in classes(H))

def invariants(w):
    p = prodw(w); H = conjclose(sum(1 << t for t in set(w)))
    O = 0
    for c in classes(H):
        if sum(1 for t in w if c >> t & 1) % 2: O |= c
    return p, H, O

def powers(p):
    ps = [ID]; x = p
    while x != ID: ps.append(x); x = mul(x, p)
    return ps

def colour(y, ps, H, O):
    k = pos(y)
    return (H >> k & 1, O >> k & 1, tuple(IP[y][q[y]] for q in ps[1:]))

def chain(ps, H, O, base):
    sizes = []
    for i, b in enumerate(base):
        cb = colour(b, ps, H, O)
        sig = lambda y: tuple(IP[y][q[bj]] for bj in base[:i] for q in ps)
        sb = sig(b)
        Y = [y for y in range(NR) if colour(y, ps, H, O) == cb and sig(y) == sb]
        sizes.append(len(Y))
    return sizes

if __name__ == '__main__':
    levels = pickle.load(open('keys16.pkl', 'rb'))
    mins = pickle.load(open('mins.pkl', 'rb'))
    base = list(range(RANK))
    ratios = Counter(); bad = []
    t0 = time.time()
    for L, k in mins:
        w = tuple_of(levels, L, k)
        p, H, O = invariants(w)
        assert canon(p, H, counts(w, H)) == k
        ps = powers(p)
        sz = chain(ps, H, O, base)
        prod = 1
        for s in sz: prod *= s
        st = stabsize(k)
        assert prod >= st, (k, sz, st)
        ratios[round(prod / st, 2)] += 1
        if prod != st: bad.append((L, k, sz, st))
    print('ratios', sorted(ratios.items()), round(time.time() - t0, 1))
    for b in bad[:20]: print(b)

def cands(b, base, ps, H, O):
    cb = colour(b, ps, H, O)
    sb = tuple(IP[b][q[bj]] for bj in base for q in ps)
    return [y for y in range(NR) if colour(y, ps, H, O) == cb and
            tuple(IP[y][q[bj]] for bj in base for q in ps) == sb]

def greedy(ps, H, O, pool=range(NR), pick=min):
    """base chosen greedily: the root with the fewest (but > 1) candidates, until all simple roots
    are determined"""
    base = []; sizes = []
    while True:
        ys = {b: len(cands(b, base, ps, H, O)) for b in pool}
        if all(ys[i] == 1 for i in range(RANK)): return base, sizes
        b = pick((b for b in ys if ys[b] > 1), key=lambda b: (ys[b], b))
        base.append(b); sizes.append(ys[b])

def run_greedy():
    levels = pickle.load(open('keys16.pkl', 'rb'))
    mins = pickle.load(open('mins.pkl', 'rb'))
    ratios = Counter(); bad = []; t0 = time.time(); blen = Counter()
    for L, k in mins:
        w = tuple_of(levels, L, k)
        p, H, O = invariants(w); ps = powers(p)
        base, sz = greedy(ps, H, O)
        prod = 1
        for s in sz: prod *= s
        st = stabsize(k)
        assert prod >= st
        ratios[round(prod / st, 2)] += 1; blen[len(base)] += 1
        if prod != st: bad.append((L, k, sz, st))
    print('greedy ratios', sorted(ratios.items()), 'base lengths', sorted(blen.items()),
          round(time.time() - t0, 1))
    for b in bad[:10]: print(b)
