"""The realizable keys of E₇ up to simultaneous conjugation: for each length L the canonical
forms (`canon.canon`) of the keys of tuples of reflections of length L, computed by appending a
reflection to a representative of each orbit of length L - 1. For each orbit the parent orbit and
the appended reflection are recorded. Writes `keys<B>.pkl`: the list of levels, each a dict
key -> (parent key, reflection)."""
import os, sys, time, pickle
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from model import *
from canon import canon, REPS, repcls, pdata, stabsize, state

_join = {}
def join(H, t):
    """(H', map from classes of H to classes of H', class of t in H')"""
    key = (H, t)
    if key not in _join:
        H2 = conjclose(H | 1 << t)
        c1 = classes(H); c2 = classes(H2)
        def cl(k): return next(i for i, c in enumerate(c2) if c >> k & 1)
        mp = tuple(cl((c & -c).bit_length() - 1) for c in c1)
        _join[key] = (H2, mp, cl(t), len(c2))
    return _join[key]

def _state_unused(k):
    j, oi, d = k
    return (pdata[j]['orbits'][oi][0], REPS[j], d)

def step(st, t):
    p, H, c = st
    H2, mp, ct, m = join(H, t)
    c2 = [0] * m
    for i, x in enumerate(c): c2[mp[i]] += x
    c2[ct] += 1
    return (mul(p, REFL[t]), H2, tuple(c2))

if __name__ == '__main__':
    B = int(sys.argv[1])
    levels = [{canon(ID, 0, ()): None}]
    t0 = time.time()
    for L in range(1, B + 1):
        nxt = {}
        for k in levels[-1]:
            st = state(k)
            for t in range(NP):
                c = canon(*step(st, t))
                if c not in nxt: nxt[c] = (k, t)
        levels.append(nxt)
        print(L, 'orbits', len(nxt), 'keys', sum(ORDER // stabsize(k) for k in nxt),
              round(time.time() - t0, 1), flush=True)
        pickle.dump(levels, open(f'keys{B}.pkl', 'wb'))
