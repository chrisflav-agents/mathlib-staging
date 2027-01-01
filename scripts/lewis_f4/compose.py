"""Table entries that the breadth-first search misses, obtained by composing other entries:
for w = w₁ ++ [x] (representatives are closed under prefixes),
  w ++ [t] ∼ w₁ ++ [t, t x t]                          (one move σ, or σ⁻¹ giving [x t x, x])
          ∼ conj_g r' ++ pairs ps ++ [t x t]            (entry of w₁ and t)
          ∼ conj_g r' ++ [t x t] ++ pairs ps            (moving the entry past the pairs)
          ∼ conj_{g h} r'' ++ pairs ps' ++ pairs ps     (entry of r' and g⁻¹ (t x t) g).
Usage: `python3 compose.py LO HI` completes the rows LO..HI-1 into `table_LO_HI.pkl`, using the
other `table_*.pkl` files."""
import os, sys, glob, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
import table as T

reps, orbit_of = T.reps, T.orbit_of
repidx = {w: i for i, w in enumerate(reps)}

def mul_idx(a, b): return idx[mul(G[a], G[b])]

if __name__ == '__main__':
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    known = {}
    for f in glob.glob('table_*.pkl'):
        for i, row in pickle.load(open(f, 'rb')).items():
            for t, e in enumerate(row): known[(i, t)] = e
    todo = [(i, t) for i in range(lo, hi) for t in range(n)]
    t0 = time.time()
    for (i, t) in todo:
        if (i, t) in known: continue
        s = reps[i] + (t,)
        tg = dict(T.targets_for(s))
        pth = bibfs(s, set(tg), maxn=1_000_000)
        if pth is not None:
            known[(i, t)] = tg[run(s, pth)] + (tuple(pth),)
    changed = True
    while changed:
        changed = False
        for (i, t) in todo:
            if (i, t) in known: continue
            w = reps[i]; w1 = w[:-1]; x = w[-1]; i1 = repidx[w1]
            # option A: σ, (x, t) -> (t, t x t); option B: σ⁻¹, (x, t) -> (x t x, x)
            for first, a, b in ((2 * len(w1) + 1, t, conj[t][x]), (2 * len(w1), conj[x][t], x)):
                if (i1, a) not in known: continue
                j, g, ps, p1 = known[(i1, a)]
                x3 = cjE[invE[g]][b]
                if (j, x3) not in known: continue
                j2, h, ps2, p2 = known[(j, x3)]
                L = len(reps[j])
                word = [first] + list(p1)
                for q in reversed(range(len(ps))):   # move the last entry left past each pair
                    pos = L + 2 * q
                    word += [2 * (pos + 1), 2 * pos]
                word += list(p2)
                s = w + (t,)
                res = run(s, word)
                gh = mul_idx(g, h)
                tail = tuple(cjE[g][y] for y in ps2) + tuple(ps)
                exp = conjt(gh, reps[j2]) + tuple(y for r in tail for y in (r, r))
                assert res == exp, (s, res, exp)
                known[(i, t)] = (j2, gh, tail, tuple(word))
                changed = True
                break
    rows = {}
    for i in range(lo, hi):
        row = [known.get((i, t)) for t in range(n)]
        assert all(e is not None for e in row), ('unresolved', i, [t for t in range(n) if row[t] is None])
        rows[i] = row
        print(i, max(len(e[3]) for e in row), flush=True)
    pickle.dump(rows, open(f'table_{lo}_{hi}.pkl', 'wb'))
    print('done', round(time.time() - t0, 1))
