"""Assembles the certificate for the checker `Hurwitz.ChainCertificate` (Lean) from the
representatives, the table (`table.pkl`), the chains (`chains.pkl`) and the stabilizer generators
(`stabgens_*.pkl`), reindexing the representatives by increasing fingerprint, and checks it by
simulating the Lean checks. Writes `cert.pkl`.

Per subgroup: mask, reflections, classes (least element, mask), base points γ (a pair of roots
if one separates the subgroup from the other reflections, else four roots) and the codes of the
images of γ under the subgroup. Per representative: the tuple, the subgroup index, the
reflections in odd classes, the permutation code of the product, the stabilizer generators
(reflection words with braid words) and the chain (branching order, levels, fingerprint)."""
import os, sys, time, pickle, glob
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
import leancert as LC
import twords

reps0, rks0, rgs0 = pickle.load(open(os.path.join(HERE, 'reps.pkl'), 'rb'))
TABLE = pickle.load(open(os.path.join(HERE, 'table.pkl'), 'rb'))
CHAINS = pickle.load(open(os.path.join(HERE, 'chains.pkl'), 'rb'))
GENS = {}
for f in glob.glob(os.path.join(HERE, 'stabgens_*.pkl')):
    GENS.update(pickle.load(open(f, 'rb')))
FULL = pickle.load(open(os.path.join(HERE, 'stabfull.pkl'), 'rb'))
for i_, r_ in FULL.items():
    GENS[i_] = [('simple', k, S[k], word) for k, word in r_]
FIX = {}
for f in glob.glob(os.path.join(HERE, 'stabfix_*.pkl')):
    FIX.update(pickle.load(open(f, 'rb')))

def cover_words(gens, base, needed):
    """shortest words in the generators (indices) whose products fix base[:lv] and map base[lv]
    to z, for the (lv, z) in needed (breadth first over the generated group)"""
    seen = {ID: []}; fr = [ID]; out = {}
    todo = set(needed)
    def hit(e, wd):
        for lv, z in list(todo):
            if e[base[lv]] == z and all(e[b] == b for b in base[:lv]):
                out[(lv, z)] = wd; todo.discard((lv, z))
    while fr and todo:
        nf = []
        for e in fr:
            for gi, g in enumerate(gens):
                f = mul(e, g)
                if f not in seen:
                    seen[f] = seen[e] + [gi]; nf.append(f); hit(f, seen[f])
        fr = nf
    assert not todo, todo
    return out
D = NR; n = NP
BETA = [0, 1, 2, 4]
SIMPLE = list(range(RANK))

def bitsOf(l):
    m = 0
    for k in l: m |= 1 << k
    return m

def code(pts):
    c = 0
    for x in reversed(pts): c = x + D * c
    return c

def conjU(u, k):
    for x in reversed(u): k = CJ[x][k]
    return k

def orbit_steps(gens, start):
    """the number of steps of `Tables.orbit` to reach the closure"""
    cur = start; k = 0
    while True:
        nxt = cur
        for x in bits(cur):
            for s in gens: nxt |= 1 << CJ[s][x]
        if nxt == cur: return cur, k
        cur = nxt; k += 1

def pair_orbit(H, gamma, limit):
    gens = list(bits(H))
    start = tuple(gamma); seen = {start}; fr = [start]
    while fr:
        x = fr.pop()
        for k in gens:
            y = tuple(REFL[k][c] for c in x)
            if y not in seen:
                seen.add(y); fr.append(y)
                if len(seen) > limit: return None
    return seen

def sub_data(H):
    hl = list(bits(H))
    cls = [((c & -c).bit_length() - 1, c) for c in classes(H)]
    if H == (1 << n) - 1:
        return dict(mask=H, hl=hl, cls=cls, gamma=[0], Y=[0])
    best = None
    for c1 in range(D):
        for c2 in range(c1 + 1, D):
            Y = pair_orbit(H, [c1, c2], 20000 if best is None else len(best[1]) - 1)
            if Y is None: continue
            Ys = set(Y)
            if all(tuple(REFL[k][c] for c in (c1, c2)) not in Ys for k in range(n)
                   if not H >> k & 1):
                best = ([c1, c2], Y)
                if len(Y) <= 4096: break
        if best is not None and len(best[1]) <= 4096: break
    if best is None:
        # greedy: add the root separating the most remaining reflections
        outside = [k for k in range(n) if not H >> k & 1]
        gamma = []
        while True:
            def bad(g):
                Y = pair_orbit(H, g, 10 ** 6)
                return [k for k in outside if tuple(REFL[k][c] for c in g) in Y], Y
            cand = []
            for c in range(D):
                if c in gamma: continue
                b, Y = bad(gamma + [c])
                cand.append((len(b), len(Y), c))
            nb, ny, c = min(cand)
            gamma.append(c)
            if nb == 0: break
        Y = pair_orbit(H, gamma, 10 ** 6)
        best = (gamma, Y)
    gens = []
    if len(best[0]) > 2 and len(best[1]) > 40:
        # a large point set with a base of three roots: closed under a simple system of H, with
        # membership by the mask of the codes (at most 126³ bits)
        assert len(best[0]) == 3, best[0]
        from canon import simple_system
        gens = sorted(pos(r) for r in simple_system(H))
    return dict(mask=H, hl=hl, cls=cls, gamma=best[0], Y=sorted(code(list(y)) for y in best[1]),
                gens=gens)

def parmask(cls, w):
    m = 0
    for r, c in cls:
        if sum(1 for k in w if c >> k & 1) % 2: m |= c
    return m

if __name__ == '__main__':
    t0 = time.time()
    fps = {i: CHAINS[i][1] for i in range(len(reps0))}
    order = sorted(range(len(reps0)), key=lambda i: fps[i])
    new = {old: k for k, old in enumerate(order)}
    hmasks = []
    for i in order:
        H = key(reps0[i])[1]
        if H not in hmasks: hmasks.append(H)
    subs = []
    for H in hmasks:
        subs.append(sub_data(H))
        if len(subs) % 20 == 0: print('subgroups', len(subs), round(time.time() - t0, 1), flush=True)
    print('subgroups', len(subs), 'points', sum(len(s['Y']) for s in subs), 'pairs',
          sum(1 for s in subs if len(s['gamma']) == 2), round(time.time() - t0, 1), flush=True)
    fuel = 0
    for s in subs:
        for r, c in s['cls']:
            cl, k = orbit_steps(s['hl'], 1 << r); assert cl == c; fuel = max(fuel, k)
    R = []; mfuel = 0; tw = {}
    def tword(g):
        if g not in tw: tw[g] = twords.tword(g)
        return tw[g]
    for i in order:
        w = reps0[i]
        p, H, c = key(w)
        j = hmasks.index(H); s = subs[j]
        cl, k = orbit_steps(list(w), bitsOf(w)); assert cl == H; fuel = max(fuel, k)
        om = parmask(s['cls'], w); ol = list(bits(om))
        pcode = sum(p[y] << (7 * y) for y in range(D))
        g = [x for x in GENS[i] if x[3] is not None]
        g += [('fix', None, a, word) for a, word in FIX.get(i, [])]
        gens = []; gidx = {}; gel = []
        for lv, z, a, word in g:
            u = tword(a)
            assert run(w, tuple(word)) == tuple(conjU(u, x) for x in w)
            if lv != 'fix': gidx[(lv, z)] = len(gens)
            gens.append((u, list(word))); gel.append(a); mfuel = max(mfuel, len(word))
        assert len(gens) <= 63
        ch = CHAINS[i][0]
        if ch is None:
            chain = dict(ord=[], levels=[], fp=fps[i])
            assert [u for u, _ in gens] == [[k] for k in SIMPLE]
        else:
            base, ord_, levels = ch
            need = [(lv, z) for lv, lev in enumerate(levels) for z, live, hs in lev
                    if live and z != base[lv] and (lv, z) not in gidx]
            cw = cover_words(gel, base, need) if need else {}
            lv_out = []
            for lv, lev in enumerate(levels):
                row = []
                for z, live, hs in lev:
                    if not live: row.append((0, hs))
                    elif z == base[lv]: row.append((0, []))
                    elif (lv, z) in gidx: row.append((LC.encode(64, [gidx[(lv, z)]]), []))
                    else:
                        assert len(cw[(lv, z)]) <= 32
                        row.append((LC.encode(64, cw[(lv, z)]), []))
                lv_out.append(row)
            chain = dict(ord=ord_, levels=lv_out, fp=fps[i])
        R.append(dict(w=list(w), sub=j, ol=ol, pcode=pcode, gens=gens, chain=chain))
    print('reps', len(R), 'gens', sum(len(r['gens']) for r in R), 'gen moves',
          sum(len(p) for r in R for _, p in r['gens']), round(time.time() - t0, 1), flush=True)
    T = []
    for i in order:
        w = reps0[i]; row = []
        for t in range(n):
            j, g, ps, word = TABLE[(i, t)]
            u = tword(g); assert len(u) <= 8
            assert run(w + (t,), word) == tuple(conjU(u, x) for x in reps0[j]) + pairs(ps)
            H = subs[R[new[j]]['sub']]['mask']
            ur = list(reversed(u))
            assert all(H >> conjU(ur, pp) & 1 for pp in ps)
            row.append((new[j], u, list(ps), list(word))); mfuel = max(mfuel, len(word))
        T.append(row)
    rwords = []
    for y in range(D):
        # a word in the reflections taking the root 0 to y: breadth first over short words
        fr = [()]; found = None
        while found is None:
            nf = []
            for u in fr:
                if LC.applyU(list(u), 0) == y: found = list(u); break
                for k in range(n): nf.append(u + (k,))
            fr = nf
        rwords.append(found)
    print('table ok, fuel', fuel, 'mfuel', mfuel, 'moves', sum(len(e[3]) for r in T for e in r),
          round(time.time() - t0, 1))
    pickle.dump(dict(subs=subs, reps=R, table=T, rwords=rwords, fuel=fuel, mfuel=mfuel,
                     beta=BETA, order=order), open('cert.pkl', 'wb'))
