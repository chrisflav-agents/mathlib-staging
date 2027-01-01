"""The minimal realizable keys: keys (p, H, c) such that no (p, H, c - 2 e_C) is realizable.
Under Lewis's conjecture these are exactly the pair-free Hurwitz orbits. Checks that there is
one minimal key for each (p, H, parities of c) and that it is below every realizable key with
the same (p, H, parities)."""
import os, sys, pickle
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collections import Counter, defaultdict

def minimal_keys(levels):
    allkeys = set().union(*levels)
    mins = []
    for L, lev in enumerate(levels):
        for (p, H, c) in lev:
            red = False
            for i, x in enumerate(c):
                if x >= 2:
                    c2 = list(c); c2[i] -= 2
                    if (p, H, tuple(c2)) in allkeys: red = True; break
            if not red: mins.append((p, H, c))
    return mins

if __name__ == '__main__':
    B = int(sys.argv[1])
    levels = pickle.load(open(f'keys{B}.pkl', 'rb'))
    mins = minimal_keys(levels)
    print('minimal keys by length', sorted(Counter(sum(c) for _, _, c in mins).items()))
    print('total', len(mins))
    bypar = defaultdict(list)
    for (p, H, c) in mins: bypar[(p, H, tuple(x % 2 for x in c))].append(c)
    bad = {k: v for k, v in bypar.items() if len(v) > 1}
    print('parity keys with several minimal count vectors:', len(bad))
    for k, v in list(bad.items())[:10]: print(k, v)
    # every realizable key lies above the minimal key of its parity class
    ok = 0; missing = 0
    for lev in levels:
        for (p, H, c) in lev:
            k = (p, H, tuple(x % 2 for x in c))
            if k not in bypar: missing += 1; continue
            if any(all(a <= b for a, b in zip(m, c)) for m in bypar[k]): ok += 1
    print('keys above a minimal key', ok, 'without', missing)
    pickle.dump(mins, open('mins.pkl', 'wb'))
