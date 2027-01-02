"""The minimal realizable keys of E₇ up to conjugation: orbits of keys (p, H, c) such that no
(p, H, c - 2 e_C) is realizable. Under Lewis's conjecture these are exactly the conjugation
orbits of pair-free Hurwitz orbits. Reports their number by length, the number of minimal keys
(sum of the orbit sizes), the stabilizer sizes, and the keys (p, H, parities) with several
minimal count vectors. Writes `mins.pkl`: list of (length, key)."""
import os, sys, pickle
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from model import ORDER
from canon import canon, REPS, stabsize, pdata, SUB
from collections import Counter, defaultdict

def minimal_orbits(levels):
    mins = []
    for L, lev in enumerate(levels):
        for k in lev:
            j, q, d = k
            red = False
            for i, x in enumerate(d):
                if x >= 2:
                    d2 = list(d); d2[i] -= 2
                    p = pdata[j]['orbits'][q][0]
                    if canon(p, REPS[j], tuple(d2)) in levels[L - 2]: red = True; break
            if not red: mins.append((L, k))
    return mins

if __name__ == '__main__':
    B = int(sys.argv[1])
    levels = pickle.load(open(f'keys{B}.pkl', 'rb'))
    mins = minimal_orbits(levels)
    byL = Counter(L for L, _ in mins)
    keysL = Counter()
    for L, k in mins: keysL[L] += ORDER // stabsize(k)
    print('minimal orbits by length', sorted(byL.items()))
    print('minimal keys by length', sorted(keysL.items()))
    print('total orbits', len(mins), 'keys', sum(keysL.values()))
    st = [stabsize(k) for _, k in mins]
    print('stabilizer sizes: total', sum(st), 'max', max(st), 'max without W',
          max(s for s in st if s < ORDER), 'number = |W|', st.count(ORDER))
    print('distribution', sorted(Counter(st).items()))
    print('by subgroup class (index, type, #refl): orbits, keys')
    for j in range(len(REPS)):
        ks = [k for _, k in mins if k[0] == j]
        print(' ', j, SUB['reps'][j]['type'], bin(REPS[j]).count('1'), len(ks),
              sum(ORDER // stabsize(k) for k in ks))
    byjq = defaultdict(list)
    for L, k in mins: byjq[(k[0], k[1])].append(k[2])
    several = 0
    for (j, q), ds in byjq.items():
        grp = list(pdata[j]['orbits'][q][2])
        seen = {}
        for d in ds:
            pars = min(tuple(x % 2 for x in [d[sp.index(i)] for i in range(len(d))])
                       for sp in grp)
            seen.setdefault(pars, []).append(d)
        for pars, v in seen.items():
            if len(v) > 1: several += 1; print('several minimal count vectors', j, q, v)
    print('parity classes with several minimal count vectors (up to conjugation):', several)
    pickle.dump(mins, open('mins.pkl', 'wb'))
