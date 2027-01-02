"""The table of braid words: for every representative w (index i) and reflection t, a braid word
taking w ++ [t] to conj g w' ++ pairs ps, with w' a representative (index j) and ps in the
subgroup of conj g w'. Checkpointed to `table.pkl`, a dict (i, t) -> (j, g, ps, word).

Entries are found (1) directly, if w ++ [t] is a representative, (2) by composition, for
w = w₁ ++ [x] (representatives are closed under prefixes):
  w ++ [t] ∼ w₁ ++ [t, t x t]                          (one move σ, or σ⁻¹ giving [x t x, x])
          ∼ conj_g r' ++ pairs ps ++ [t x t]            (entry of w₁ and t)
          ∼ conj_g r' ++ [t x t] ++ pairs ps            (moving the entry past the pairs)
          ∼ conj_{g h} r'' ++ pairs ps' ++ pairs ps     (entry of r' and g⁻¹ (t x t) g),
and (3) by search (`search.py`)."""
import os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *

reps, rks, rgs = pickle.load(open(os.path.join(HERE, 'reps.pkl'), 'rb'))
repidx = {w: i for i, w in enumerate(reps)}
PATH = os.path.join(HERE, 'table.pkl')

def load():
    return pickle.load(open(PATH, 'rb')) if os.path.exists(PATH) else {}

def save(known):
    pickle.dump(known, open(PATH + '.tmp', 'wb')); os.replace(PATH + '.tmp', PATH)

def check(i, t, e):
    j, g, ps, word = e
    return run(reps[i] + (t,), word) == conjt(g, reps[j]) + pairs(ps)

def past_pairs(L, nps):
    """moves taking the last entry in front of nps pairs after a prefix of length L"""
    word = []
    for q in reversed(range(nps)):
        pos_ = L + 2 * q
        word += [2 * (pos_ + 1), 2 * pos_]
    return word

def compose(known, i, t):
    w = reps[i]
    if not w: return None
    w1 = w[:-1]; x = w[-1]; i1 = repidx[w1]
    best = None
    for first, a, b in ((2 * len(w1) + 1, t, CJ[t][x]), (2 * len(w1), CJ[x][t], x)):
        if (i1, a) not in known: continue
        j, g, ps, p1 = known[(i1, a)]
        x3 = pos(inv(g)[b])
        if (j, x3) not in known: continue
        j2, h, ps2, p2 = known[(j, x3)]
        word = [first] + list(p1) + past_pairs(len(reps[j]), len(ps)) + list(p2)
        e = (j2, mul(g, h), tuple(pos(g[y]) for y in ps2) + tuple(ps), tuple(word))
        if best is None or len(e[3]) < len(best[3]): best = e
    return best

def compose_all(known):
    changed = True; cnt = 0
    while changed:
        changed = False
        for i in range(len(reps)):
            for t in range(NP):
                if (i, t) in known: continue
                e = compose(known, i, t)
                if e is not None: known[(i, t)] = e; changed = True; cnt += 1
    return cnt

def direct(known):
    for i, w in enumerate(reps):
        for t in range(NP):
            s = w + (t,)
            if s in repidx and (i, t) not in known:
                known[(i, t)] = (repidx[s], ID, (), ())

if __name__ == '__main__':
    t0 = time.time()
    known = load()
    direct(known)
    print('direct', len(known), flush=True)
    print('composed', compose_all(known), round(time.time() - t0, 1), flush=True)
    for e in list(known.items())[:2000]: assert check(e[0][0], e[0][1], e[1])
    save(known)
    miss = [(i, t) for i in range(len(reps)) for t in range(NP) if (i, t) not in known]
    from collections import Counter
    print('known', len(known), 'missing', len(miss), 'by length',
          sorted(Counter(len(reps[i]) for i, _ in miss).items()))
