"""Joins: for representatives i < j whose keys have the same parities up to conjugation, a
conjugator g, pair lists x, y (reflection indices) and a braid word taking w_i ++ pairs x to
conj_g w_j ++ pairs y, where both sides have the class counts max(counts w_i, counts conj_g w_j)."""
import os, sys, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *

HERE = os.path.dirname(os.path.abspath(__file__))
reps, orbit_of = pickle.load(open(os.path.join(HERE, 'reps.pkl'), 'rb'))
repck = [ckey(w) for w in reps]

def members(m): return [k for k in range(n) if m >> k & 1]

if __name__ == '__main__':
    pk_orbit = {}
    for i in range(len(reps)):
        for g in range(NG):
            pk_orbit.setdefault(pkey(act(g, repck[i])), set()).add(i)
    pairs_ = sorted(set(tuple(sorted(s)) for s in pk_orbit.values() if len(s) > 1))
    print('rep sets sharing a parity key', pairs_)
    joins = []
    for s in pairs_:
        for i, j in itertools.combinations(s, 2):
            fi = dict(repck[i][2]); pk = pkey(repck[i])
            gs = [g for g in range(NG) if pkey(act(g, repck[j])) == pk]
            fj = dict(act(gs[0], repck[j])[2])
            H = repck[i][1]
            cls = subdata(H)['classes']
            sup = {m: max(fi.get(m, 0), fj.get(m, 0)) for m in cls}
            xm = [m for m in cls for _ in range((sup[m] - fi.get(m, 0)) // 2)]
            src = reps[i] + tuple(x for m in xm for x in (members(m)[0],) * 2)
            tg = {}
            for g in gs:
                fj2 = dict(act(g, repck[j])[2]); assert fj2 == fj
                ym = [m for m in cls for _ in range((sup[m] - fj.get(m, 0)) // 2)]
                for order in set(itertools.permutations(ym)):
                    for ps in itertools.product(*[members(m) for m in order]):
                        tg[conjt(g, reps[j]) + tuple(x for r in ps for x in (r, r))] = (g, ps)
            pth = bibfs(src, set(tg))
            assert pth is not None
            y = run(src, pth)
            g, ps = tg[y]
            joins.append((i, j, g, tuple(members(m)[0] for m in xm), ps, tuple(pth)))
            print(i, j, reps[i], reps[j], joins[-1][2:5], len(pth))
    pickle.dump(joins, open('joins.pkl', 'wb'))
