"""Distinctness of the orbits of the representatives by a conjugation invariant: the multiset of
root colours (membership of the reflection in H and in O, and the inner products <r, p^k r>)."""
import os, sys, pickle, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from chaintest import *
from collections import defaultdict

if __name__ == '__main__':
    levels = pickle.load(open('keys16.pkl', 'rb'))
    mins = pickle.load(open('mins.pkl', 'rb'))
    fp = defaultdict(list)
    for idx, (L, k) in enumerate(mins):
        w = tuple_of(levels, L, k)
        p, H, O = invariants(w); ps = powers(p)
        col = [colour(y, ps, H, O) for y in range(NR)]
        col2 = [(col[y], tuple(sorted((col[z], IP[y][z]) for z in range(NR)))) for y in range(NR)]
        f = tuple(sorted(col2))
        fp[f].append(idx)
    coll = [v for v in fp.values() if len(v) > 1]
    print('fingerprints', len(fp), 'collision classes', len(coll), 'sizes',
          sorted(len(v) for v in coll))
    print([[mins[i] for i in v] for v in coll[:10]])
