"""Cheap conjugation invariants of the representatives (product p, subgroup H, parity mask π):
numbers of reflections in H, in π, commuting with p, and their intersections, and the number of
roots fixed by p. Reports whether they separate the representatives."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
from collections import Counter

reps, cks, stabs = pickle.load(open(os.path.join(HERE, 'reps.pkl'), 'rb'))

def pc(m): return bin(m).count('1')

def inv(w):
    p, H, f = fkey(w)
    pi = 0
    for m, x in f:
        if x % 2: pi |= m
    C = sum(1 << k for k in range(n) if cjE[p][k] == k)
    fix = sum(1 for i in range(120) if G[p][i] == i)
    return (pc(H), pc(pi), pc(C), pc(C & H), pc(C & pi), fix)

if __name__ == '__main__':
    invs = [inv(w) for w in reps]
    c = Counter(invs)
    print('distinct invariants', len(c), 'of', len(reps))
    for k, v in c.items():
        if v > 1: print(k, [i for i in range(len(reps)) if invs[i] == k])
