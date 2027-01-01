"""Completes the table (`table.pkl`, see `solve.py`) by normal forms of tuples near w ++ [t]
computed from known entries (`normalize.py`). Usage: `python3 complete.py SECONDS MAXN`."""
import os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
from normalize import search
import solve

if __name__ == '__main__':
    secs, maxn = float(sys.argv[1]), int(sys.argv[2])
    t0 = time.time()
    known = solve.load(); reps = solve.reps
    miss = [(i, t) for i in range(len(reps)) for t in range(n) if (i, t) not in known]
    print('missing', len(miss), flush=True)
    progress = True
    while progress and time.time() - t0 < secs:
        progress = False
        for i, t in miss:
            if (i, t) in known or time.time() - t0 > secs: continue
            e = search(reps[i] + (t,), known, reps, maxn)
            if e is not None:
                assert solve.check(i, t, e)
                known[(i, t)] = e; progress = True
                solve.compose_all(known)
        miss = [k for k in miss if k not in known]
        print('missing', len(miss), round(time.time() - t0, 1), flush=True)
    pickle.dump(known, open(solve.PATH + '.tmp', 'wb')); os.replace(solve.PATH + '.tmp', solve.PATH)
    print('known', len(known), 'max moves', max(len(e[3]) for e in known.values()),
          'total moves', sum(len(e[3]) for e in known.values()))
