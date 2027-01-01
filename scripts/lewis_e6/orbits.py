"""For every representative, its orbit of keys under conjugation, with a conjugator for each key.
Writes `orbits.pkl`: dict fkey -> (rep index, g) with act(g, fkey(rep)) = fkey."""
import os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *

if __name__ == '__main__':
    reps, cks, stabs = pickle.load(open('reps.pkl', 'rb'))
    t0 = time.time(); orb = {}
    for j, w in enumerate(reps):
        fk = fkey(w); n0 = len(orb)
        for g in range(NG):
            k = act(g, fk)
            if k not in orb: orb[k] = (j, g)
        assert len(orb) - n0 == NG // len(stabs[j])
    print('keys', len(orb), round(time.time() - t0, 1))
    pickle.dump(orb, open('orbits.pkl', 'wb'))
