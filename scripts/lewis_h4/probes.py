"""Base points and probes for the orbit counting.

* Three roots `β = (b₁, b₂, b₃)` with trivial pointwise stabilizer in W (no two roots have
  one), so that an element is determined by the images of `b₁, b₂, b₃`.
* A global probe function `F` on invariants (p, H, π) (product, subgroup, odd classes):
  F = (p b₁, p b₂, p b₃, [k ∈ H] for k in KH, [k ∈ π] for k in KP), chosen greedily so that F is
  injective on every orbit of invariants of representatives, and the minima of F over the orbits
  are distinct. Writes `probes.pkl`."""
import os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *

reps, cks, stabs = pickle.load(open(os.path.join(HERE, 'reps.pkl'), 'rb'))
orb = pickle.load(open(os.path.join(HERE, 'orbits.pkl'), 'rb'))

def oddmask(f):
    m = 0
    for c, x in f:
        if x % 2: m |= c
    return m

def find_base():
    b1 = 0
    for b2 in range(1, 120):
        st = [g for g in range(NG) if G[g][b1] == b1 and G[g][b2] == b2]
        for b3 in range(b2 + 1, 120):
            if sum(1 for g in st if G[g][b3] == b3) == 1:
                return (b1, b2, b3)

if __name__ == '__main__':
    beta = find_base()
    print('base pair', beta)
    b1, b2, b3 = beta
    orbits = [[] for _ in reps]
    for (p, H, f), (j, g) in orb.items():
        orbits[j].append((p, H, oddmask(f)))
    KH, KP = [], []
    def F(x):
        p, H, O = x
        return (G[p][b1], G[p][b2], G[p][b3]) + tuple(H >> k & 1 for k in KH) + tuple(O >> k & 1 for k in KP)
    def bad():
        """number of collisions within orbits, and of equal minima"""
        c = 0
        for o in orbits:
            c += len(o) - len(set(map(F, o)))
        mins = [min(map(F, o)) for o in orbits]
        return c, len(mins) - len(set(mins))
    cur = bad(); print('without mask probes', cur)
    while cur != (0, 0):
        best = None
        for kind in (0, 1):
            for k in range(n):
                (KH if kind == 0 else KP).append(k)
                b = bad()
                (KH if kind == 0 else KP).pop()
                if best is None or b < best[0]: best = (b, kind, k)
        b, kind, k = best
        (KH if kind == 0 else KP).append(k); cur = b
        print('probe', 'H' if kind == 0 else 'pi', k, cur, flush=True)
    print('KH', KH, 'KP', KP)
    pickle.dump(dict(beta=beta, KH=KH, KP=KP), open('probes.pkl', 'wb'))
