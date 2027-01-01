"""Orbits of the minimal keys under simultaneous conjugation by W. A key (p, H, c) is turned
into (p, H, f) with f the mask-indexed count function (class mask -> count), which is canonical."""
import os, sys, pickle
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen import *
from collections import Counter, defaultdict

def cjmask(g, m):
    """conjugate a mask of reflections by the element g"""
    r = 0
    gi = inv(G[g])
    for k in range(n):
        if m >> k & 1:
            r |= 1 << ridx[idx[mul(mul(G[g], G[refl[k]]), gi)]]
    return r

cjE = [[ridx[idx[mul(mul(G[g], G[refl[k]]), inv(G[g]))]] for k in range(n)] for g in range(NG)]
def cjm(g, m):
    r = 0
    for k in range(n):
        if m >> k & 1: r |= 1 << cjE[g][k]
    return r
cjP = [[idx[mul(mul(G[g], G[p]), inv(G[g]))] for p in range(NG)] for g in range(NG)]

def canon(key):
    p, H, c = key
    cls = subdata(H)['classes']
    return (p, H, frozenset((cls[i], c[i]) for i in range(len(c))))

def act(g, ck):
    p, H, f = ck
    return (cjP[g][p], cjm(g, H), frozenset((cjm(g, m), x) for m, x in f))

def pkey(ck):
    p, H, f = ck
    return (p, H, frozenset((m, x % 2) for m, x in f))

if __name__ == '__main__':
    mins = pickle.load(open('mins.pkl', 'rb'))
    cks = set(canon(k) for k in mins)
    seen = set(); orbs = []
    for ck in sorted(cks, key=lambda k: (sum(x for _, x in k[2]), k[0], k[1])):
        if ck in seen: continue
        orb = set(act(g, ck) for g in range(NG))
        assert orb <= cks
        seen |= orb; orbs.append((ck, len(orb)))
    print('conjugation orbits of minimal keys', len(orbs))
    print('by length', sorted(Counter(sum(x for _, x in ck[2]) for ck, _ in orbs).items()))
    print('sum of stabilizer orders', sum(NG // s for _, s in orbs))
    # does the stabilizer of the parity key fix the counts?
    bad = 0
    for ck, s in orbs:
        stp = [g for g in range(NG) if pkey(act(g, ck)) == pkey(ck)]
        stf = [g for g in range(NG) if act(g, ck) == ck]
        if len(stp) != len(stf): bad += 1; print('parity stabilizer larger', ck, len(stp), len(stf))
    print('orbits with larger parity stabilizer', bad)
    pickle.dump(orbs, open('orbs.pkl', 'wb'))
