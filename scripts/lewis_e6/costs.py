"""Size estimates for the certificate: shortest words in the reflections for all elements, the
transversals (orbit elements) with the sizes of the sparse masks to conjugate, and the
stabilizers. Writes `ewords.pkl` (shortest reflection words of all elements)."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
from collections import Counter

reps, cks, stabs = pickle.load(open(os.path.join(HERE, 'reps.pkl'), 'rb'))

if __name__ == '__main__':
    ew = [None] * NG; ew[0] = (); fr = [0]
    while fr:
        nf = []
        for e in fr:
            for k in range(n):
                f = rmul[e][k]
                if ew[f] is None: ew[f] = ew[e] + (k,); nf.append(f)
        fr = nf
    print('reflection length distribution', sorted(Counter(map(len, ew)).items()))
    pickle.dump(ew, open('ewords.pkl', 'wb'))
    tot = 0; totA = 0; totL = 0
    for i, w in enumerate(reps):
        p, H, f = fkey(w)
        O = 0
        for c, x in f:
            if x % 2: O |= c
        A = NG // len(stabs[i])
        full = H == (1 << n) - 1
        mh = 0 if full else bin(H).count('1')
        mo = 0 if O in (0, H) else bin(O).count('1')
        tot += A * (mh + mo)
        totA += A
    print('transversal elements', totA, 'sparse mask entries to conjugate', tot)
    print('stabilizer elements (without the reps with stabilizer W)',
          sum(len(s) for s in stabs if len(s) < NG))
