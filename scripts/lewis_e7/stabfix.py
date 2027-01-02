"""Completes the stabilizer generators of `stabgens.py` where its search failed: the normal form
(from the table, `search.normalize`) of conj x w for an element x of the stabilizer is conj h w
by a braid word P; conjugating by x⁻¹, the same braid word takes w to conj (x⁻¹ h) w, so x⁻¹ h is
in E. Such elements are added (x running through the failed cosets, then through the stabilizer)
until the generators generate the stabilizer. Usage: `python3 stabfix.py LO HI SECONDS`;
checkpoints `stabfix_LO_HI.pkl` (dict rep index -> list of (element, braid word))."""
import os, sys, time, pickle, glob, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
import stabs as SS
import solve
from search import normalize
from common import _path

STABS = pickle.load(open(os.path.join(HERE, 'stabs.pkl'), 'rb'))
CHAINS = pickle.load(open(os.path.join(HERE, 'chains.pkl'), 'rb'))
reps, rks, rgs = pickle.load(open(os.path.join(HERE, 'reps.pkl'), 'rb'))
GENS = {}
for f in glob.glob(os.path.join(HERE, 'stabgens_*.pkl')):
    GENS.update(pickle.load(open(f, 'rb')))
TABLE = solve.load()

def closure_size(gens, limit):
    S_ = {ID}; fr = [ID]
    while fr:
        x = fr.pop()
        for g in gens:
            y = mul(g, x)
            if y not in S_:
                S_.add(y); fr.append(y)
                if len(S_) > limit: return len(S_)
    return len(S_)

def closure_set(gens):
    S_ = {ID}; fr = [ID]
    while fr:
        x = fr.pop()
        for g in gens:
            y = mul(g, x)
            if y not in S_: S_.add(y); fr.append(y)
    return S_

def closure_words(gens):
    """the generated group, with a word in the generators (indices) for each element"""
    S_ = {ID: ()}; fr = [ID]
    while fr:
        nf = []
        for x in fr:
            for gi, g in enumerate(gens):
                y = mul(x, g)
                if y not in S_: S_[y] = S_[x] + (gi,); nf.append(y)
        fr = nf
    return S_

def bibfs_multi(sources, targets, maxn):
    """a braid word from one of the sources to one of the targets: (source, word)"""
    fa = {s: None for s in sources}; fb = {t: None for t in targets}
    for s in sources:
        if s in fb: return s, []
    qa = list(sources); qb = list(targets)
    while qa and qb:
        if len(qa) <= len(qb):
            nq = []
            for x in qa:
                for m, y in neighbors(x):
                    if y not in fa:
                        fa[y] = (x, m); nq.append(y)
                        if y in fb:
                            p = _path(fa, fb, y); z = y
                            while fa[z] is not None: z = fa[z][0]
                            return z, p
            qa = nq
        else:
            nq = []
            for x in qb:
                for m, y in neighbors(x):
                    if y not in fb:
                        fb[y] = (x, m ^ 1); nq.append(y)
                        if y in fa:
                            p = _path(fa, fb, y); z = y
                            while fa[z] is not None: z = fa[z][0]
                            return z, p
            qb = nq
        if len(fa) + len(fb) > maxn: return None
    return None

def element_path(w, x):
    r = normalize(conjt(x, w), TABLE)
    j, h, ps, word = r
    assert reps[j] == w and not ps
    a = mul(inv(x), h)
    assert run(w, tuple(word)) == conjt(a, w)
    return a, tuple(word)

def fix(i):
    w = reps[i]; st = STABS[i]
    gens = [g[2] for g in GENS[i] if g[3] is not None]
    failed = [g for g in GENS[i] if g[3] is None]
    if not failed or st[3] == ORDER: return []
    order = st[3]
    els = SS.elements(st) if order < ORDER else []
    rnd = random.Random(i)
    extra = []
    cur = closure_size(gens, order)
    base = CHAINS[i][0][0] if CHAINS[i][0] is not None else []
    cands = []
    for lv, z, _, _ in failed:
        if lv == 'simple':
            cands.append(S[z]); continue
        cands += [g for g in els if g[base[lv]] == z and all(g[b] == b for b in base[:lv])][:3]
    cands += rnd.sample(els, min(len(els), 400)) if len(els) < 10 ** 6 else []
    for x in cands:
        if cur >= order: break
        a, word = element_path(w, x)
        if a == ID: continue
        new = closure_size(gens + [e for e, _ in extra] + [a], order)
        if new > cur:
            extra.append((a, word)); cur = new
    # normal forms of tuples near w: w ∼ x ∼ conj h w
    if cur < order:
        fa = {w: None}; fr = [w]
        while fr and len(fa) < 20000 and cur < order:
            nf = []
            for x in fr:
                r = normalize(x, TABLE)
                j, h, ps, word = r
                assert reps[j] == w and not ps
                if h != ID:
                    p = []; y = x
                    while fa[y] is not None:
                        y0, m = fa[y]; p.append(m); y = y0
                    p.reverse()
                    new = closure_size(gens + [e for e, _ in extra] + [h], order)
                    if new > cur:
                        pw = tuple(p) + tuple(word)
                        assert run(w, pw) == conjt(h, w)
                        extra.append((h, pw)); cur = new
                        if cur >= order: break
                for m, y in neighbors(x):
                    if y not in fa: fa[y] = (x, m); nf.append(y)
            fr = nf
    # normal forms of tuples far from w (random walks): w ∼ x ∼ conj h w
    walks = 0
    while cur < order and walks < 3000:
        walks += 1
        R = rnd.choice([20, 40, 80, 160])
        x = w; p = []
        for _ in range(R):
            m = rnd.randrange(2 * (len(w) - 1)); x = apply(x, m); p.append(m)
        r = normalize(x, TABLE)
        j, h, ps, word = r
        assert reps[j] == w and not ps
        if h == ID: continue
        new = closure_size(gens + [e for e, _ in extra] + [h], order)
        if new > cur:
            pw = tuple(p) + tuple(word)
            assert run(w, pw) == conjt(h, w)
            extra.append((h, pw)); cur = new
    # bidirectional search from the conjugates by the generated group to the others
    tries = 0
    while cur < order and tries < 10:
        tries += 1
        allg = gens + [e for e, _ in extra]
        words = [None] * len(gens) + [p for _, p in extra]
        for gi, g in enumerate(GENS[i]):
            pass
        gw = [tuple(g[3]) for g in GENS[i] if g[3] is not None] + [tuple(p) for _, p in extra]
        E0 = closure_words(allg)
        src = {}
        for e, wd in E0.items():
            src.setdefault(conjt(e, w), e)
        tg = {}
        for a in els:
            if a not in E0: tg.setdefault(conjt(a, w), a)
        r = bibfs_multi(set(src), set(tg), 3_000_000)
        if r is None: break
        s0, path = r
        e = src[s0]
        pe = [m for gi in E0[e] for m in gw[gi]]
        word = tuple(pe) + tuple(path)
        y = run(w, word)
        a = tg[y]
        assert y == conjt(a, w)
        extra.append((a, word))
        cur = closure_size(allg + [a], order)
    tries = 0
    while cur < order and tries < 20:
        # search from w to the conjugates by the stabilizer elements outside the generated group
        E0 = closure_set(gens + [e for e, _ in extra])
        tg = {}
        for a in els:
            if a not in E0: tg.setdefault(conjt(a, w), a)
        word = bibfs(w, set(tg), 2_000_000)
        tries += 1
        if word is None: break
        a = tg[run(w, word)]
        extra.append((a, tuple(word)))
        cur = closure_size(gens + [e for e, _ in extra], order)
    assert cur == order, (i, cur, order)
    return extra

if __name__ == '__main__':
    lo, hi, secs = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
    path = f'stabfix_{lo}_{hi}.pkl'
    done = pickle.load(open(path, 'rb')) if os.path.exists(path) else {}
    t0 = time.time()
    for i in range(lo, min(hi, len(reps))):
        if i in done: continue
        if time.time() - t0 > secs: break
        done[i] = fix(i)
        pickle.dump(done, open(path + '.tmp', 'wb')); os.replace(path + '.tmp', path)
    print(lo, hi, 'rows done', len(done), 'extra gens', sum(len(v) for v in done.values()),
          'moves', sum(len(p) for v in done.values() for _, p in v), round(time.time() - t0, 1),
          flush=True)

def inverse_word(word):
    return tuple(m ^ 1 for m in reversed(word))

def fix_full(i, cap=60000):
    """braid words w -> conj s_k w for the simple reflections missing in `stabgens.py`, for a
    representative whose stabilizer is the whole group"""
    w = reps[i]
    have = {g[1]: tuple(g[3]) for g in GENS[i] if g[3] is not None}
    gens = [S[k] for k in have]; gw = [have[k] for k in have]
    rnd = random.Random(i)
    def closure(gl, limit):
        S_ = {ID: ()}; fr = [ID]
        while fr:
            nf = []
            for x in fr:
                for gi, g in enumerate(gl):
                    y = mul(x, g)
                    if y not in S_:
                        S_[y] = S_[x] + (gi,); nf.append(y)
                        if len(S_) > limit: return None
            fr = nf
        return S_
    E0 = closure(gens, cap)
    for _ in range(400):
        R = rnd.choice([20, 40, 80])
        x = w; p = []
        for _ in range(R):
            m = rnd.randrange(2 * (len(w) - 1)); x = apply(x, m); p.append(m)
        j, h, ps, word = normalize(x, TABLE)
        if h in E0: continue
        E1 = closure(gens + [h], cap)
        if E1 is None: continue
        gens.append(h); gw.append(tuple(p) + tuple(word)); E0 = E1
    print('E0', len(E0), flush=True)
    def bw(e): return tuple(m for gi in E0[e] for m in gw[gi])
    src = {}
    for e in E0: src.setdefault(conjt(e, w), e)
    out = []
    for k in range(RANK):
        if k in have: out.append((k, have[k])); continue
        tg = {}
        for e in E0: tg.setdefault(conjt(mul(S[k], e), w), e)
        r = bibfs_multi(set(src), set(tg), 4_000_000)
        assert r is not None, ('no path', i, k)
        s0, path = r
        e = src[s0]; y = run(w, bw(e) + tuple(path)); e2 = tg[y]
        word = bw(e) + tuple(path) + inverse_word(bw(e2))
        assert run(w, word) == conjt(S[k], w)
        out.append((k, word))
    return out

def fix_full2(i, nwalks=60):
    """as `fix_full`: elements of W with braid words from random walks and normal forms, then
    each missing simple reflection as a shortest word in them (breadth first over W), with the
    concatenated braid word"""
    w = reps[i]
    have = {g[1]: tuple(g[3]) for g in GENS[i] if g[3] is not None}
    gens = [S[k] for k in have]; gw = [have[k] for k in have]
    rnd = random.Random(i)
    for _ in range(nwalks):
        x = w; p = []
        for _ in range(rnd.choice([40, 80, 160])):
            m = rnd.randrange(2 * (len(w) - 1)); x = apply(x, m); p.append(m)
        j, h, ps, word = normalize(x, TABLE)
        assert reps[j] == w and not ps
        gens.append(h); gw.append(tuple(p) + tuple(word))
    need = {S[k]: k for k in range(RANK) if k not in have}
    par = {ID: None}; fr = [ID]; found = {}
    while fr and len(found) < len(need):
        nf = []
        for x in fr:
            for gi, g in enumerate(gens):
                y = mul(x, g)
                if y not in par:
                    par[y] = (x, gi); nf.append(y)
                    if y in need: found[need[y]] = y
        fr = nf
    out = []
    for k in range(RANK):
        if k in have: out.append((k, have[k])); continue
        wd = []; y = found[k]
        while par[y] is not None:
            x, gi = par[y]; wd.append(gi); y = x
        wd.reverse()
        word = tuple(m for gi in wd for m in gw[gi])
        assert run(w, word) == conjt(S[k], w)
        out.append((k, word))
    return out
