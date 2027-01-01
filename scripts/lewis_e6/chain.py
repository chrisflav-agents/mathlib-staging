"""Chains of parabolic subgroups W = P_m ⊃ … ⊃ P_0 = 1 of E₆ for the nested coset model: each
step P_{i+1} ⊃ P_i needs a root x₀ fixed by the simple reflections of P_i whose orbit under P_{i+1}
has |P_{i+1} : P_i| elements (so that the cosets are separated by the labels c⁻¹ x₀). Prints the
cheapest chains, with cost the number of coset certificates Σ |P_{i+1} : P_i| · rank(P_{i+1})."""
import os, sys, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from model import S, ID, mul, RANK, NROOTS

def closure(L):
    els = {ID}; fr = [ID]
    while fr:
        x = fr.pop()
        for j in L:
            y = mul(x, S[j])
            if y not in els: els.add(y); fr.append(y)
    return els

order = {}
for k in range(RANK + 1):
    for L in itertools.combinations(range(RANK), k):
        order[L] = len(closure(L))

def step_ok(L, L2):
    """a root fixed by L2 with orbit of size |P_L : P_L2| under P_L"""
    idx = order[L] // order[L2]
    els = None
    for x in range(NROOTS):
        if all(S[j][x] == x for j in L2):
            if els is None: els = closure(L)
            if len({g[x] for g in els}) == idx: return x
    return None

best = {(): (0, [()], [])}
for k in range(1, RANK + 1):
    for L in itertools.combinations(range(RANK), k):
        cands = []
        for L2 in itertools.combinations(L, k - 1):
            x = step_ok(L, L2)
            if x is None: continue
            c0, ch, xs = best[L2]
            cands.append((c0 + order[L] // order[L2] * k, ch + [L], xs + [x]))
        # also allow dropping more than one letter
        for k2 in range(k - 1):
            for L2 in itertools.combinations(L, k2):
                x = step_ok(L, L2)
                if x is None or L2 not in best: continue
                c0, ch, xs = best[L2]
                cands.append((c0 + order[L] // order[L2] * k, ch + [L], xs + [x]))
        if cands: best[L] = min(cands)
full = tuple(range(RANK))
print('orders', {L: o for L, o in order.items() if len(L) >= 5})
print('best chain', best.get(full))
