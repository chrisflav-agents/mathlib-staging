"""Relaxation of the table with a larger neighbourhood than `solve.compose`: for w ++ [t] and a
position k, move t to position k, either unchanged (moves σ, the entries passed are conjugated by
t) or conjugated (moves σ⁻¹), then normalize from position k with the current entries (the prefix
w[:k] is a representative, since representatives are closed under prefixes). Every entry is
replaced by the shortest of these, until nothing changes. Usage: `python3 relax2.py SECONDS`."""
import os, sys, time, pickle
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
import solve
from solve import reps, repidx, check, past_pairs
from relax import merge, relax, report

def normalize_from(T, j, g, ps, word, rest, budget):
    """continue the normalization of conj g w_j ++ pairs ps with the entries rest"""
    for y in rest:
        word = word + past_pairs(len(reps[j]), len(ps))
        y3 = pos(inv(g)[y])
        e = T.get((j, y3))
        if e is None: return None
        j2, h, ps2, p2 = e
        word = word + list(p2)
        if len(word) >= budget: return None
        ps = [pos(g[z]) for z in ps2] + ps
        g = mul(g, h); j = j2
    return (j, g, tuple(ps), tuple(word))

def best_entry(T, i, t):
    w = reps[i]; L = len(w)
    cur = T[(i, t)]; best = cur
    for k in range(L):
        rk = repidx[w[:k]]
        # type A: t moves unchanged, the passed entries become t a t
        moves = [2 * p + 1 for p in range(L - 1, k - 1, -1)]
        e0 = T[(rk, t)]
        rest = [CJ[t][a] for a in w[k:]]
        r = normalize_from(T, e0[0], e0[1], list(e0[2]), moves + list(e0[3]), rest, len(best[3]))
        if r is not None and len(r[3]) < len(best[3]): best = r
        # type B: t moves conjugated, the passed entries stay
        tt = t
        for a in reversed(w[k:]): tt = CJ[a][tt]
        moves = [2 * p for p in range(L - 1, k - 1, -1)]
        e0 = T[(rk, tt)]
        r = normalize_from(T, e0[0], e0[1], list(e0[2]), moves + list(e0[3]), list(w[k:]),
                           len(best[3]))
        if r is not None and len(r[3]) < len(best[3]): best = r
    return best

if __name__ == '__main__':
    secs = float(sys.argv[1]); t0 = time.time()
    T = solve.load(); merge(T); relax(T); report(T)
    rounds = 0
    while time.time() - t0 < secs:
        changed = 0
        for i in range(len(reps)):
            for t in range(NP):
                e = best_entry(T, i, t)
                if len(e[3]) < len(T[(i, t)][3]): T[(i, t)] = e; changed += 1
        relax(T); rounds += 1
        print('round', rounds, 'changed', changed, round(time.time() - t0, 1)); report(T)
        if not changed: break
    for (i, t), e in T.items(): assert check(i, t, e), (i, t)
    solve.save(T)
