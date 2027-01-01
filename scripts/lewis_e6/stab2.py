"""Stabilizer generators from the table: for an element g, the normal form of conj g w (from the
known table entries, `normalize.py`) is conj h w, by a braid word P; conjugating by g⁻¹, the same
braid word takes w to conj (g⁻¹ h) w. So a = g⁻¹ h is in E = {a | conj a w ∼ w}. Elements are
added until they generate the stabilizer of the invariants of w. If the stabilizer is the whole
group, braid words for the simple reflections are composed from those of the generators (the
word of a * b is the word of a followed by the word of b). Writes `stab.pkl` (dict rep index ->
list of (reflection word, braid word)), the format of `stab.py`."""
import os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
from model import RANK
from normalize import normalize
import solve

reps, cks, stabs = pickle.load(open(os.path.join(HERE, 'reps.pkl'), 'rb'))
ew = pickle.load(open(os.path.join(HERE, 'ewords.pkl'), 'rb'))
known = solve.load()
SIMPLE = [refl.index(smul[0][j]) for j in range(RANK)]

def conj_word(u, k):
    for x in reversed(u): k = conj[x][k]
    return k

def closure_elems(gens):
    S_ = {0: ()}; fr = [0]
    while fr:
        nf = []
        for e in fr:
            for gi, u in enumerate(gens):
                f = prod(u, e)
                if f not in S_: S_[f] = S_[e] + (gi,); nf.append(f)
        fr = nf
    return S_

def element_path(w, g):
    """(a, braid word from w to conj a w)"""
    r = normalize(conjt(g, w), known, reps)
    j, h, ps, word = r
    assert reps[j] == w and not ps
    a = mul_idx(invE[g], h)
    assert run(w, word) == conjt(a, w)
    return a, word

NEAR = 3000
ORDER = sorted(range(NG), key=lambda g: (len(ew[g]), g))

def stab_row(i, tries=400):
    w = reps[i]
    target = len(stabs[i])
    best = {}
    def add(a, word):
        if a != 0 and (a not in best or len(word) < len(best[a])): best[a] = word
    for g in ORDER[:2000]:
        add(*element_path(w, g))
    # normal forms of tuples near w: w ~ x ~ conj h w
    fa = {w: None}; fr = [w]
    while fr and len(fa) < NEAR:
        nf = []
        for x in fr:
            r = normalize(x, known, reps)
            j, h, ps, word = r
            assert reps[j] == w and not ps
            p = []; y = x
            while fa[y] is not None:
                y0, m = fa[y]; p.append(m); y = y0
            p.reverse()
            add(h, tuple(p) + tuple(word))
            for m, y in neighbors(x):
                if y not in fa: fa[y] = (x, m); nf.append(y)
        fr = nf
    # the stabilizer elements that are missing in the generated subgroup, by search
    gens = []; cur = {0: ()}
    while len(cur) < target:
        for a, word in sorted(best.items(), key=lambda c: len(c[1])):
            if a not in cur: break
        else:
            a = next(a for a in sorted(stabs[i], key=lambda a: (len(ew[a]), a)) if a not in cur)
            word = bibfs(w, {conjt(a, w)}, 3_000_000)
            assert word is not None, ('no path', i)
        gens.append((tuple(ew[a]), tuple(word)))
        cur = closure_elems([u for u, _ in gens])
    assert len(cur) == target and set(cur) == set(stabs[i]), (i, len(cur), target)
    if target < NG:
        return gens
    # whole group: braid words for the simple reflections
    out = []
    for k in SIMPLE:
        e = refl[k]
        word = [x for gi in cur[e] for x in gens[gi][1]]
        assert run(w, tuple(word)) == tuple(conj[k][x] for x in w)
        out.append(((k,), tuple(word)))
    return out

if __name__ == '__main__':
    t0 = time.time(); done = {}
    for i in range(len(reps)):
        if not reps[i]:
            done[i] = [((k,), ()) for k in SIMPLE]; continue
        done[i] = stab_row(i)
    pickle.dump(done, open('stab.pkl', 'wb'))
    print('reps', len(done), 'gens', sum(len(v) for v in done.values()), 'max gens',
          max(len(v) for v in done.values()), 'moves', sum(len(p) for v in done.values() for _, p in v),
          'max moves', max(len(p) for v in done.values() for _, p in v), round(time.time() - t0, 1))
