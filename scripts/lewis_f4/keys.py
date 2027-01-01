"""The realizable invariants of F₄: for each length L the set of keys (product, subgroup, class
counts) of tuples of reflections of length L, computed by appending one reflection at a time.
Class counts are indexed by the classes of `gen.subdata(H)['classes']`."""
import os, sys, time, pickle
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen import *

_join = {}
def join(H, t):
    """(H', map from classes of H to classes of H', class of t in H')"""
    key = (H, t)
    if key not in _join:
        H2 = conjclose(H | 1 << t)
        c1 = subdata(H)['classes']; c2 = subdata(H2)['classes']
        def cl(k): return next(i for i, c in enumerate(c2) if c >> k & 1)
        mp = tuple(cl((c & -c).bit_length() - 1) for c in c1)
        _join[key] = (H2, mp, cl(t), len(c2))
    return _join[key]

def step(state, t):
    p, H, c = state
    H2, mp, ct, m = join(H, t)
    c2 = [0] * m
    for i, x in enumerate(c): c2[mp[i]] += x
    c2[ct] += 1
    return (rmul[p][t], H2, tuple(c2))

if __name__ == '__main__':
    B = int(sys.argv[1])
    levels = [{(0, 0, ())}]
    t0 = time.time()
    for L in range(1, B + 1):
        nxt = set()
        for s in levels[-1]:
            for t in range(n): nxt.add(step(s, t))
        levels.append(nxt)
        print(L, len(nxt), round(time.time() - t0, 1), flush=True)
    pickle.dump(levels, open(f'keys{B}.pkl', 'wb'))
