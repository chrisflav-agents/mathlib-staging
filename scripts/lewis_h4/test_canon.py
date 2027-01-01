"""Sanity check: canonical forms are invariant under conjugation and the recorded tuples have
the recorded keys."""
import os, sys, random, pickle
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen import *
from keys import ckey, tuple_of
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
for _ in range(2000):
    L = random.randrange(0, 9)
    t = tuple(random.randrange(n) for _ in range(L))
    g = random.randrange(NG)
    assert ckey(t) == ckey(tuple(cjE[g][x] for x in t)), t
print('conjugation invariance ok')
if len(sys.argv) > 2:
    levels = pickle.load(open(sys.argv[2], 'rb'))
    for L, lev in enumerate(levels):
        for k in random.sample(list(lev), min(200, len(lev))):
            assert ckey(tuple_of(levels, L, k)) == k
    print('tuples ok')
