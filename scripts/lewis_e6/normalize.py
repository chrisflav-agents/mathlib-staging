"""Normal forms of arbitrary tuples from the known entries of the table (the process of
`Hurwitz.exists_equiv_of_table`): starting from the empty representative, the entries of the
tuple are appended one at a time, each moved in front of the pairs and then rewritten by the
table entry of the current representative. Used to complete the table (`complete.py`) and to
find stabilizer generators (`stab2.py`)."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *

def normalize(s, known, reps):
    """(j, g, ps, word) with run(s, word) == conjt(g, reps[j]) + pairs(ps), or None if an entry
    of the table is missing"""
    j, g, ps, word = 0, 0, [], []
    for x in s:
        L = len(reps[j])
        for q in reversed(range(len(ps))):
            pos = L + 2 * q
            word += [2 * (pos + 1), 2 * pos]
        x3 = cjE[invE[g]][x]
        e = known.get((j, x3))
        if e is None: return None
        j2, h, ps2, p2 = e
        word += list(p2)
        ps = [cjE[g][y] for y in ps2] + ps
        g = mul_idx(g, h); j = j2
    return (j, g, tuple(ps), word)

def search(s, known, reps, maxn, first=20):
    """breadth first search from s; the shortest of the first `first` successful normal forms"""
    fa = {s: None}; fr = [s]; best = None; found = 0
    while fr and len(fa) < maxn:
        nf = []
        for x in fr:
            r = normalize(x, known, reps)
            if r is not None:
                p = []; y = x
                while fa[y] is not None:
                    y0, m = fa[y]; p.append(m); y = y0
                p.reverse()
                e = (r[0], r[1], r[2], tuple(p + r[3]))
                if best is None or len(e[3]) < len(best[3]): best = e
                found += 1
                if found >= first: return best
            for m, y in neighbors(x):
                if y not in fa: fa[y] = (x, m); nf.append(y)
        fr = nf
        if best is not None: return best
    return best
