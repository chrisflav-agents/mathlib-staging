"""Representatives of the conjugation orbits of minimal keys, closed under prefixes: each is a
representative with a reflection appended. Writes `reps.pkl`: (reps, canonical keys, g) with g
conjugating the key of the representative to the canonical state of its orbit (`canon.state`)."""
import os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *

if __name__ == '__main__':
    mins = pickle.load(open('mins.pkl', 'rb'))
    minks = {k for _, k in mins}
    t0 = time.time()
    reps = [()]; ks = [ckey(())]; found = {ks[0]: 0}; gs = [ID]
    i = 0
    while i < len(reps):
        for t in range(NP):
            s = reps[i] + (t,)
            k, g = canon_conj(*key(s))
            if k in minks and k not in found:
                s2 = conjt(g, s)
                assert key(s2) == state(k)
                found[k] = len(reps); reps.append(s); ks.append(k); gs.append(g)
        i += 1
    assert len(found) == len(minks), (len(found), len(minks))
    print('reps', len(reps), 'by length', [sum(1 for w in reps if len(w) == L) for L in range(15)],
          round(time.time() - t0, 1))
    pickle.dump((reps, ks, gs), open('reps.pkl', 'wb'))
