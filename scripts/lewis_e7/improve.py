"""Shortens the braid words of the table (`table.pkl`) by bidirectional breadth-first search from
w ++ [t] to the conjugates of the target representative (with pairs), limited to MAXN states.
Usage: `python3 improve.py LO HI MAXN SECONDS` handles the rows LO..HI-1 and checkpoints the
improved entries to `improve_LO_HI.pkl` after every row (rows already done are skipped)."""
import os, sys, time, pickle
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
import search as SE
from solve import reps, check

if __name__ == '__main__':
    lo, hi, maxn, secs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
    T = pickle.load(open('table.pkl', 'rb'))
    path = f'improve_{lo}_{hi}.pkl'
    done = pickle.load(open(path, 'rb')) if os.path.exists(path) else {}
    t0 = time.time()
    for i in range(lo, min(hi, len(reps))):
        if i in done: continue
        if time.time() - t0 > secs: break
        row = {}
        for t in range(NP):
            e = T[(i, t)]
            if len(e[3]) <= 2: continue
            s = reps[i] + (t,)
            tg = SE.targets_for(s)
            pth = bibfs(s, set(tg), maxn)
            if pth is not None and len(pth) < len(e[3]):
                j, a, ps = tg[run(s, pth)]
                e2 = (j, a, tuple(ps), tuple(pth))
                assert check(i, t, e2)
                row[t] = e2
        done[i] = row
        pickle.dump(done, open(path + '.tmp', 'wb')); os.replace(path + '.tmp', path)
    print(lo, hi, 'rows done', len(done), round(time.time() - t0, 1), flush=True)
