"""For every representative w: generators of the subgroup E = {g | conj g w ∼ w} (as shortest
words in the reflections), each with a braid word taking w to its conjugate, such that E is the
stabilizer of the invariants of w. If the stabilizer is the whole group, the generators are the
simple reflections. Checkpoints to `stab.pkl` (dict rep index -> list of (word, braid word)).
Usage: `python3 stab.py SECONDS [MAXN]`."""
import os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
from model import RANK

reps, cks, stabs = pickle.load(open(os.path.join(HERE, 'reps.pkl'), 'rb'))
ew = pickle.load(open(os.path.join(HERE, 'ewords.pkl'), 'rb'))
PATH = os.path.join(HERE, 'stab.pkl')
SIMPLE = [refl.index(smul[0][j]) for j in range(RANK)]

def conj_word(u, k):
    for x in reversed(u): k = conj[x][k]
    return k

def closure_elems(gens):
    S_ = {0}; fr = [0]
    while fr:
        nf = []
        for e in fr:
            for u in gens:
                f = prod(u, e)
                if f not in S_: S_.add(f); nf.append(f)
        fr = nf
    return S_

def stab_row(i, maxn):
    w = reps[i]
    if len(stabs[i]) == NG:
        cands = [(SIMPLE[j],) for j in range(RANK)]
    else:
        cands = None
    gens = []; cur = {0}
    order = cands if cands else [ew[g] for g in sorted(stabs[i], key=lambda g: (len(ew[g]), g))]
    for u in order:
        g = prod(u)
        if cands is None and g in cur: continue
        tgt = tuple(conj_word(u, x) for x in w)
        assert tgt == conjt(g, w)
        pth = bibfs(w, {tgt}, maxn)
        if pth is None: continue
        gens.append((u, tuple(pth)))
        if cands is None:
            cur = closure_elems([u for u, _ in gens])
            if len(cur) == len(stabs[i]): break
    if cands is None and cur != set(stabs[i]): return None
    return gens

if __name__ == '__main__':
    secs = float(sys.argv[1]); maxn = int(sys.argv[2]) if len(sys.argv) > 2 else 1_000_000
    t0 = time.time()
    done = pickle.load(open(PATH, 'rb')) if os.path.exists(PATH) else {}
    for i in range(len(reps)):
        if i in done: continue
        if time.time() - t0 > secs: break
        r = stab_row(i, maxn)
        if r is None: print('incomplete', i, flush=True); continue
        done[i] = r
        print(i, len(reps[i]), len(stabs[i]), 'gens', len(r), 'max moves',
              max((len(p) for _, p in r), default=0), round(time.time() - t0, 1), flush=True)
    pickle.dump(done, open(PATH + '.tmp', 'wb')); os.replace(PATH + '.tmp', PATH)
    print('done', len(done), 'of', len(reps))
