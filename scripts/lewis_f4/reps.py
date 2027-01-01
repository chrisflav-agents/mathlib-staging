"""Representatives of the conjugation orbits of minimal keys, built by appending reflections to
earlier representatives (breadth first)."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *

if __name__ == '__main__':
    mins = pickle.load(open('mins.pkl', 'rb'))
    mincks = set(canon(k) for k in mins)
    reps = [()]; orbit_of = {}   # canonical key -> (rep index, conjugator g with act(g, ckey(rep)) = key)
    def register(i):
        ck = ckey(reps[i])
        for g in range(NG):
            k2 = act(g, ck)
            if k2 not in orbit_of: orbit_of[k2] = (i, g)
    register(0)
    i = 0
    while i < len(reps):
        w = reps[i]
        for t in range(n):
            s = w + (t,); ck = ckey(s)
            if ck in mincks and ck not in orbit_of:
                reps.append(s); register(len(reps) - 1)
        i += 1
    print('reps', len(reps), 'covered', len(orbit_of), 'of', len(mincks))
    pickle.dump((reps, orbit_of), open('reps.pkl', 'wb'))
