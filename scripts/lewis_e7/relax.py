"""Merges the improved entries (`improve_*.pkl`, `near_*.pkl`) into the table and relaxes it:
every entry is replaced by the shortest of its current braid word and the two compositions of
`solve.compose` with the current entries, until nothing changes. Writes `table.pkl`."""
import os, sys, time, pickle, glob
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
import solve
from solve import reps, check
from collections import defaultdict

def merge(T):
    n = 0
    for f in glob.glob(os.path.join(HERE, 'improve_*.pkl')) + glob.glob(os.path.join(HERE, 'near_*.pkl')):
        for i, row in pickle.load(open(f, 'rb')).items():
            for t, e in row.items():
                if len(e[3]) < len(T[(i, t)][3]): T[(i, t)] = e; n += 1
    return n

def relax(T):
    rounds = 0
    while True:
        changed = 0
        for i in range(len(reps)):
            for t in range(NP):
                e = solve.compose(T, i, t)
                if e is not None and len(e[3]) < len(T[(i, t)][3]):
                    T[(i, t)] = e; changed += 1
        rounds += 1
        if not changed: return rounds

def report(T):
    byL = defaultdict(int)
    for (i, t), e in T.items(): byL[len(reps[i])] += len(e[3])
    print('moves', sum(byL.values()), 'max', max(len(e[3]) for e in T.values()),
          'by length', dict(sorted(byL.items())), flush=True)

if __name__ == '__main__':
    t0 = time.time()
    T = solve.load()
    print('merged', merge(T)); report(T)
    print('rounds', relax(T), round(time.time() - t0, 1)); report(T)
    for (i, t), e in T.items(): assert check(i, t, e)
    solve.save(T)
