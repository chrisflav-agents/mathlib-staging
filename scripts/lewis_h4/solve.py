"""Completes the table of braid words (see `table.py`), checkpointing to `table.pkl` (a dict
(rep index, t) -> (target rep, conjugator, pair elements, braid word)).

Usage: `python3 solve.py SECONDS MAXN [LO HI]`. Each pass first completes entries by composing
other entries, then searches the missing entries of the rows LO..HI-1 with bidirectional
breadth-first search limited to MAXN states, until SECONDS have passed. Composition, for
w = w₁ ++ [x] (representatives are closed under prefixes):
  w ++ [t] ∼ w₁ ++ [t, t x t]                          (one move σ, or σ⁻¹ giving [x t x, x])
          ∼ conj_g r' ++ pairs ps ++ [t x t]            (entry of w₁ and t)
          ∼ conj_g r' ++ [t x t] ++ pairs ps            (moving the entry past the pairs)
          ∼ conj_{g h} r'' ++ pairs ps' ++ pairs ps     (entry of r' and g⁻¹ (t x t) g)."""
import os, sys, time, glob
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
import table as T

reps = T.reps
repidx = {w: i for i, w in enumerate(reps)}
PATH = os.path.join(HERE, 'table.pkl')

def load():
    known = pickle.load(open(PATH, 'rb')) if os.path.exists(PATH) else {}
    for f in glob.glob(os.path.join(HERE, 'table_*.pkl')):
        for i, row in pickle.load(open(f, 'rb')).items():
            for t, e in enumerate(row):
                if e is not None and (i, t) not in known: known[(i, t)] = e
    return known

def check(i, t, e):
    j, g, ps, word = e
    s = reps[i] + (t,)
    return run(s, word) == conjt(g, reps[j]) + tuple(y for r in ps for y in (r, r))

def compose(known, i, t):
    w = reps[i]
    if not w: return None
    w1 = w[:-1]; x = w[-1]; i1 = repidx[w1]
    best = None
    for first, a, b in ((2 * len(w1) + 1, t, conj[t][x]), (2 * len(w1), conj[x][t], x)):
        if (i1, a) not in known: continue
        j, g, ps, p1 = known[(i1, a)]
        x3 = cjE[invE[g]][b]
        if (j, x3) not in known: continue
        j2, h, ps2, p2 = known[(j, x3)]
        L = len(reps[j])
        word = [first] + list(p1)
        for q in reversed(range(len(ps))):
            pos = L + 2 * q
            word += [2 * (pos + 1), 2 * pos]
        word += list(p2)
        e = (j2, mul_idx(g, h), tuple(cjE[g][y] for y in ps2) + tuple(ps), tuple(word))
        assert check(i, t, e)
        if best is None or len(e[3]) < len(best[3]): best = e
    return best

def compose_all(known):
    changed = True; cnt = 0
    while changed:
        changed = False
        for i in range(len(reps)):
            for t in range(n):
                if (i, t) in known: continue
                e = compose(known, i, t)
                if e is not None: known[(i, t)] = e; changed = True; cnt += 1
    return cnt

if __name__ == '__main__':
    secs, maxn = float(sys.argv[1]), int(sys.argv[2])
    lo, hi = (int(sys.argv[3]), int(sys.argv[4])) if len(sys.argv) > 4 else (0, len(reps))
    t0 = time.time()
    known = load()
    print('known', len(known), 'composed', compose_all(known), flush=True)
    todo = [(i, t) for i in range(lo, hi) for t in range(n) if (i, t) not in known]
    for i, t in todo:
        if (i, t) in known: continue
        if time.time() - t0 > secs: break
        e = T.entry(reps[i], t, maxn)
        if e is not None:
            known[(i, t)] = e
            compose_all(known)
    pickle.dump(known, open(PATH + '.tmp', 'wb')); os.replace(PATH + '.tmp', PATH)
    miss = [(i, t) for i in range(len(reps)) for t in range(n) if (i, t) not in known]
    print('known', len(known), 'missing', len(miss), 'rows with missing',
          sorted(set(i for i, _ in miss))[:40], round(time.time() - t0, 1))
