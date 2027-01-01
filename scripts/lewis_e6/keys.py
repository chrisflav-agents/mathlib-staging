"""The realizable keys of E₆ up to simultaneous conjugation: for each length L the canonical
forms (`canon.canon`) of the keys (product, generated subgroup, class counts) of tuples of
reflections of length L, computed by appending one reflection to a representative of each orbit
of length L - 1 (conjugation commutes with appending, so every orbit is reached). For each orbit
the parent orbit and the appended reflection are recorded, which gives a tuple with that key.
Writes `keys<B>.pkl`: the list of levels, each a dict key -> (parent key, reflection)."""
import os, sys, time, pickle
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen import *
from canon import canon, REPS, stabsize

_join = {}
def join(H, t):
    """(H', map from classes of H to classes of H', class of t in H', number of classes)"""
    key = (H, t)
    if key not in _join:
        H2 = conjclose(H | 1 << t)
        c1 = classes(H); c2 = classes(H2)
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

def ckey(tup):
    s = (0, 0, ())
    for t in tup: s = step(s, t)
    return canon(*s)

def tuple_of(levels, L, k):
    t = []
    while L > 0:
        k, r = levels[L][k]; t.append(r); L -= 1
    return tuple(reversed(t))

if __name__ == '__main__':
    B = int(sys.argv[1])
    levels = [{canon(0, 0, ()): None}]
    t0 = time.time()
    for L in range(1, B + 1):
        nxt = {}
        for k in levels[-1]:
            j, q, d = k
            for t in range(n):
                c = canon(*step((q, REPS[j], d), t))
                if c not in nxt: nxt[c] = (k, t)
        levels.append(nxt)
        print(L, 'orbits', len(nxt), 'keys', sum(NG // stabsize(k) for k in nxt),
              round(time.time() - t0, 1), flush=True)
    pickle.dump(levels, open(f'keys{B}.pkl', 'wb'))
