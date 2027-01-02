"""Chains of parabolic subgroups W = P_m ⊃ … ⊃ P_0 = 1 of E₇ for the nested coset model: each step
P_{i+1} ⊃ P_i needs a root x₀ fixed by the simple reflections of P_i whose orbit under P_{i+1} has
|P_{i+1} : P_i| elements (so that the cosets are separated by the labels c⁻¹ x₀). Prints the
cheapest chain, with cost the number of coset certificates Σ |P_{i+1} : P_i| · rank(P_{i+1})."""
import os, sys, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from model import S, ID, mul, RANK, NR, ORDER

def orbit(L, x):
    seen = {x}; fr = [x]
    while fr:
        y = fr.pop()
        for j in L:
            z = S[j][y]
            if z not in seen: seen.add(z); fr.append(z)
    return seen

def closure_order(L):
    els = {ID}; fr = [ID]
    while fr:
        x = fr.pop()
        for j in L:
            y = mul(x, S[j])
            if y not in els: els.add(y); fr.append(y)
    return len(els)

order = {}
for k in range(RANK + 1):
    for L in itertools.combinations(range(RANK), k):
        order[L] = ORDER if k == RANK else closure_order(L)

def step_ok(L, L2):
    """a root fixed by L2 whose orbit under P_L has |P_L : P_L2| elements"""
    idx = order[L] // order[L2]
    for x in range(NR):
        if all(S[j][x] == x for j in L2) and len(orbit(L, x)) == idx: return x
    return None

if __name__ == '__main__':
    best = {(): (0, [()], [])}
    for k in range(1, RANK + 1):
        for L in itertools.combinations(range(RANK), k):
            cands = []
            for k2 in range(k):
                for L2 in itertools.combinations(L, k2):
                    if L2 not in best: continue
                    x = step_ok(L, L2)
                    if x is None: continue
                    c0, ch, xs = best[L2]
                    cands.append((c0 + order[L] // order[L2] * k, ch + [L], xs + [x]))
            if cands: best[L] = min(cands)
    print('best chain', best.get(tuple(range(RANK))))
