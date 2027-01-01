"""Stabilizer generators with braid words, one per non-trivial live candidate of the chains of
`chains.py`: for the representative w, level i and live candidate z, a bidirectional search from w
to the conjugates conj a w by the elements a of the stabilizer fixing the base points b_0, ...,
b_{i-1} and mapping b_i to z (so the covering word of z is the generator alone). For the
representatives with the whole group as stabilizer: the simple reflections. Usage:
`python3 stabgens.py LO HI MAXN SECONDS`; checkpoints `stabgens_LO_HI.pkl` (dict rep index ->
list of (level, candidate, element, braid word) or the simple reflections' braid words)."""
import os, sys, time, pickle
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
import stabs as SS

STABS = pickle.load(open(os.path.join(HERE, 'stabs.pkl'), 'rb'))
reps, rks, rgs = pickle.load(open(os.path.join(HERE, 'reps.pkl'), 'rb'))

CHAINS = pickle.load(open(os.path.join(HERE, 'chains.pkl'), 'rb'))

def row(i, maxn):
    w = reps[i]; st = STABS[i]
    if st[3] == ORDER:
        out = []
        for k in range(RANK):
            word = [] if not w else bibfs(w, {conjt(S[k], w)}, maxn)
            out.append(('simple', k, S[k], word))
        return out
    base, ord_, levels = CHAINS[i][0]
    els = SS.elements(st)
    out = []
    for lv, lev in enumerate(levels):
        b = base[lv]
        fix = [g for g in els if all(g[bb] == bb for bb in base[:lv])]
        for z, live, _ in lev:
            if not live or z == b: continue
            tg = {}
            for a in fix:
                if a[b] == z: tg.setdefault(conjt(a, w), a)
            word = bibfs(w, set(tg), maxn)
            a = tg[run(w, word)] if word is not None else None
            out.append((lv, z, a, word))
    return out

if __name__ == '__main__':
    lo, hi, maxn, secs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
    path = f'stabgens_{lo}_{hi}.pkl'
    done = pickle.load(open(path, 'rb')) if os.path.exists(path) else {}
    t0 = time.time()
    for i in range(lo, min(hi, len(reps))):
        if i in done: continue
        if time.time() - t0 > secs: break
        done[i] = row(i, maxn)
        pickle.dump(done, open(path + '.tmp', 'wb')); os.replace(path + '.tmp', path)
    fails = sum(1 for v in done.values() for g in v if g[3] is None)
    print(lo, hi, 'rows done', len(done), 'gens', sum(len(v) for v in done.values()), 'fails',
          fails, 'moves', sum(len(g[3]) for v in done.values() for g in v if g[3]),
          round(time.time() - t0, 1), flush=True)
