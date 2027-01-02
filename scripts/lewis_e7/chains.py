"""The stabilizer chains of the representatives, as the Lean checker will compute them
(`leancert.py`): the base (greedy, the point with the fewest but more than one candidates, until
all simple roots are determined), the branching order (the base, then the other simple roots),
for each level the candidates, the live ones (images of the base point under the elements of the
stabilizer fixing the earlier base points, from `stabs.pkl`) and the hints of the dead ones
(checked with the mirror of the Lean check `dead`). Writes `chains.pkl`: dict rep index ->
(base, ord, levels: list of list of (candidate, live, hints)), fingerprint, or None for the
representatives whose stabilizer is the whole group."""
import os, sys, time, pickle
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
import leancert as LC
import stabs as SS

STABS = pickle.load(open(os.path.join(HERE, 'stabs.pkl'), 'rb'))
reps, rks, rgs = pickle.load(open(os.path.join(HERE, 'reps.pkl'), 'rb'))
DFUEL = 64

def ctx(w):
    p, H, c = key(w)
    return LC.Ctx(H, oddmask(w), p)

def chain(i):
    w = reps[i]; C = ctx(w)
    if STABS[i][3] == ORDER: return None, C.fp
    base = []
    while True:
        pi = [(b, b) for b in base]
        ys = {b: bin(C.cmask(pi, b)).count('1') for b in range(NR)}
        if all(ys[s] == 1 for s in range(RANK)): break
        b = min((b for b in ys if ys[b] > 1), key=lambda b: (ys[b], b))
        base.append(b)
    ord_ = base + [a for a in range(RANK) if a not in base]
    els = SS.elements(STABS[i])
    levels = []
    for lv, b in enumerate(base):
        pi = [(bb, bb) for bb in base[:lv]]
        live = {g[b] for g in els if all(g[bb] == bb for bb in base[:lv])}
        row = []
        for z in C.cands(pi, b):
            if z in live:
                row.append((z, True, None))
            else:
                hs = LC.dead_hints(C, pi + [(b, z)], ord_[lv + 1:])
                assert hs is not None, (i, lv, z)
                assert LC.run_dead(C, DFUEL, pi + [(b, z)], ord_[lv + 1:], hs) == [], (i, lv, z)
                row.append((z, False, hs))
        assert live <= {z for z, _, _ in row}
        levels.append(row)
    # the final check: the simple roots have no other candidates
    pi = [(bb, bb) for bb in base]
    assert all(C.cmask(pi, s) == 1 << s for s in range(RANK))
    prod_ = 1
    for row in levels: prod_ *= sum(1 for _, l, _ in row if l)
    assert prod_ == STABS[i][3], (i, prod_, STABS[i][3])
    return (base, ord_, levels), C.fp

if __name__ == '__main__':
    t0 = time.time(); out = {}
    for i in range(len(reps)):
        out[i] = chain(i)
    pickle.dump(out, open('chains.pkl', 'wb'))
    fps = [v[1] for v in out.values()]
    from collections import Counter
    cc = Counter(fps)
    print('fingerprint collisions', [(i, reps[i]) for i, v in out.items() if cc[v[1]] > 1][:20])
    assert len(set(fps)) == len(fps), 'equal fingerprints'
    ch = [v[0] for v in out.values() if v[0] is not None]
    print('chains', len(ch), 'candidates', sum(len(r) for c in ch for r in c[2]),
          'live', sum(1 for c in ch for r in c[2] for e in r if e[1]),
          'dead hints', sum(len(e[2]) for c in ch for r in c[2] for e in r if not e[1]),
          'max base', max(len(c[0]) for c in ch), round(time.time() - t0, 1))
    pickle.dump(out, open('chains.pkl', 'wb'))
