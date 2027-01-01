"""The reflection subgroups of E₆ and their conjugacy classes. Writes `subgroups.pkl`: the list
`subs` of masks, and for each conjugacy class a representative with the class size, the order of
the group, its reflection classes and the size of its normalizer."""
import os, sys, pickle, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen import *
from collections import Counter

if __name__ == '__main__':
    t0 = time.time()
    subs = all_subgroups()
    print('reflection subgroups', len(subs), round(time.time() - t0, 1), flush=True)
    sset = set(subs); seen = set(); reps = []
    for m in subs:
        if m in seen: continue
        orb = set(cjm(g, m) for g in range(NG))
        assert orb <= sset
        seen |= orb
        els = elements(m)
        reps.append(dict(mask=m, nrefl=bin(m).count('1'), order=len(els), size=len(orb),
                         normalizer=NG // len(orb), classes=classes(m)))
    print('up to conjugacy', len(reps), round(time.time() - t0, 1))
    for r in reps:
        print(r['nrefl'], r['order'], 'classes', [bin(c).count('1') for c in r['classes']],
              'conjugates', r['size'], 'normalizer', r['normalizer'])
    pickle.dump(dict(subs=subs, reps=reps), open('subgroups.pkl', 'wb'))
