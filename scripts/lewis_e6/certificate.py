"""Assembles the certificate for the orbit checker (`Hurwitz.OrbitCertificate` in Lean) from the
representatives, the table (`table.pkl`) and the stabilizer generators (`stab.pkl`), and checks it
by simulating the Lean checks. Writes `data/cert.json`.

Per representative w (with invariants x = (product p, subgroup H, odd classes π)):
* the subgroup index, the list `ol` of reflections in odd classes, the permutation of the
  product on the roots;
* stabilizer generators (reflection words with braid words);
* either the simple reflections are generators (the stabilizer is the whole group) and the
  transversal is [[]], or a list S of products of generators with strictly increasing images of
  the base roots β, and a transversal A of reflection words with strictly increasing orbit keys F,
  with |S| · |A| ≥ |W|.
Per subgroup: mask, elements, classes (least element, mask), a base pair γ and the set of its
images under H (for the check that the mask contains every reflection of H)."""
import os, sys, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *

reps, cks, stabs = pickle.load(open(os.path.join(HERE, 'reps.pkl'), 'rb'))
ew = pickle.load(open(os.path.join(HERE, 'ewords.pkl'), 'rb'))
table = pickle.load(open(os.path.join(HERE, 'table.pkl'), 'rb'))
stabgens = pickle.load(open(os.path.join(HERE, 'stab.pkl'), 'rb'))
from model import RANK, NROOTS
D = NROOTS
BETA = tuple(pickle.load(open(os.path.join(HERE, 'cosets.pkl'), 'rb'))['base'])
SIMPLE = [refl.index(smul[0][j]) for j in range(RANK)]
rp = [[G[refl[k]][i] for i in range(D)] for k in range(n)]

def conjU(u, k):
    for x in reversed(u): k = conj[x][k]
    return k

def applyU(u, y):
    for x in reversed(u): y = rp[x][y]
    return y

def applyURev(u, y):
    for x in u: y = rp[x][y]
    return y

def bitsOf(l):
    m = 0
    for k in l: m |= 1 << k
    return m

def enc(b, hm, om):
    c = hm + 2 ** n * om
    for x in reversed(b): c = x + D * c
    return c

def parmask(cls, w):
    m = 0
    for r, c in cls:
        if sum(1 for k in w if c >> k & 1) % 2: m |= c
    return m

def sub_data(H):
    els = elements(H)
    hl = list(bits(H))
    cls = [((c & -c).bit_length() - 1, c) for c in classes(H)]
    if H == (1 << n) - 1:
        return dict(mask=H, hl=hl, cls=cls, gamma=[0], Y=[0])
    def code(pts): return sum(x * D ** i for i, x in enumerate(pts))
    def attempt(gamma):
        Y = sorted(set(code([G[h][c] for c in gamma]) for h in els))
        Ys = set(Y)
        if all(code([rp[k][c] for c in gamma]) not in Ys for k in range(n) if not H >> k & 1):
            return Y
    best = None
    for c1 in range(D):
        for c2 in range(D):
            if c1 != c2:
                Y = attempt([c1, c2])
                if Y is not None and (best is None or len(Y) < len(best[1])): best = ([c1, c2], Y)
        if best is not None and len(best[1]) == len(els): break
    # no pair of roots works: the base roots (the checker then searches the list of points)
    if best is None: best = (list(BETA), attempt(list(BETA)))
    assert best[1] is not None
    return dict(mask=H, hl=hl, cls=cls, gamma=best[0], Y=best[1])

if __name__ == '__main__':
    t0 = time.time()
    hmasks = []
    for w in reps:
        H = key(w)[1]
        if H not in hmasks: hmasks.append(H)
    subs = [sub_data(H) for H in hmasks]
    print('subgroups', len(subs), 'point sets', sum(len(s['Y']) for s in subs), round(time.time() - t0, 1), flush=True)
    R = []
    for i, w in enumerate(reps):
        p, H, c = key(w)
        j = hmasks.index(H); s = subs[j]
        om = parmask(s['cls'], w); ol = list(bits(om))
        pc = G[p]
        gens = [(list(u), list(pth)) for u, pth in stabgens[i]]
        fk = fkey(w)
        def F(u):
            b = [applyU(u, pc[applyURev(u, bb)]) for bb in BETA]
            return enc(b, bitsOf(conjU(u, k) for k in s['hl']), bitsOf(conjU(u, k) for k in ol))
        full = len(stabs[i]) == NG
        if full:
            assert [u for u, _ in gens] == [[k] for k in SIMPLE]
            Sl = []; A = [[]]
        else:
            # transversal: for each orbit element the conjugator with the shortest reflection word
            best = {}
            for g in range(NG):
                k = act(g, fk)
                if k not in best or len(ew[g]) < len(ew[best[k]]): best[k] = g
            A = sorted((list(ew[g]) for g in best.values()), key=F)
            Fs = [F(u) for u in A]
            assert all(a < b for a, b in zip(Fs, Fs[1:])), ('F not injective', i)
            # the stabilizer as products of generators (breadth first), sorted by base images
            gw = [u for u, _ in gens]
            seen = {0: []}; fr = [0]
            while fr:
                nf = []
                for e in fr:
                    for gi, u in enumerate(gw):
                        f = prod(u, e)
                        if f not in seen: seen[f] = seen[e] + [gi]; nf.append(f)
                fr = nf
            assert len(seen) == len(stabs[i])
            def img(word):
                u = [x for gi in word for x in gw[gi]]
                return tuple(applyU(u, bb) for bb in BETA)
            Sl = sorted(seen.values(), key=lambda wd: enc(img(wd), 0, 0))
            ims = [enc(img(wd), 0, 0) for wd in Sl]
            assert all(a < b for a, b in zip(ims, ims[1:]))
            assert len(Sl) * len(A) >= NG
        R.append(dict(w=list(w), sub=j, ol=ol, pcode=pc, gens=gens, S=Sl, A=A,
                      canon=F(A[0])))
    canons = [r['canon'] for r in R]
    assert len(set(canons)) == len(canons), 'equal canonical keys'
    print('reps ok', round(time.time() - t0, 1), flush=True)
    # the table, with conjugators as shortest reflection words
    T = []
    for i, w in enumerate(reps):
        row = []
        for t in range(n):
            j, g, ps, word = table[(i, t)]
            u = list(ew[g])
            s = w + (t,)
            assert run(s, word) == tuple(conjU(u, x) for x in reps[j]) + tuple(y for r in ps for y in (r, r))
            H = hmasks.index(key(reps[j])[1])
            ur = list(reversed(u))
            assert all(subs[H]['mask'] >> conjU(ur, pp) & 1 for pp in ps)
            row.append([j, u, list(ps), list(word)])
        T.append(row)
    print('table ok', round(time.time() - t0, 1))
    json.dump(dict(beta=BETA, simple=SIMPLE, subs=subs, reps=R, table=T), open('data/cert.json', 'w'),
              separators=(',', ':'))
    print('sizes: transversal', sum(len(r['A']) for r in R), 'stabilizer lists', sum(len(r['S']) for r in R),
          'gens', sum(len(r['gens']) for r in R), 'gen moves', sum(len(p) for r in R for _, p in r['gens']))
