"""Representatives of the conjugation orbits of minimal keys, each obtained by appending a
reflection to an earlier representative (so they are closed under prefixes), and the stabilizers
of their keys. Writes `reps.pkl`: (reps, canonical keys, stabilizers)."""
import os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *

if __name__ == '__main__':
    mins = pickle.load(open('mins.pkl', 'rb'))
    minks = {k for _, k in mins}
    reps = [()]; found = {ckey(()): 0}
    i = 0
    while i < len(reps):
        for t in range(n):
            s = reps[i] + (t,); k = ckey(s)
            if k in minks and k not in found:
                found[k] = len(reps); reps.append(s)
        i += 1
    assert len(found) == len(minks), (len(found), len(minks))
    t0 = time.time()
    stabs = [stabilizer(fkey(w)) for w in reps]
    print('reps', len(reps), 'by length', [sum(1 for w in reps if len(w) == L) for L in range(13)],
          'stabilizers', sum(map(len, stabs)), round(time.time() - t0, 1))
    pickle.dump((reps, [ckey(w) for w in reps], stabs), open('reps.pkl', 'wb'))
