"""The nested coset model of E₆ for the chain of parabolic subgroups found by `chain.py`:
E₆ ⊃ A₅ = ⟨s0, s2, s3, s4, s5⟩ ⊃ A₂ × A₂ = ⟨s0, s2, s4, s5⟩ ⊃ A₂ = ⟨s0, s2⟩ ⊃ A₁ = ⟨s0⟩ ⊃ 1.
For each level: the minimal representatives c of the cosets P c of the smaller subgroup P in the
larger one (breadth first over the labels c⁻¹ x₀, for a root x₀ fixed by P), with certificates
turning `c ++ [j]` into `[k] ++ c'` (k a letter of P) or `c'` (Deodhar's lemma). Also base roots
separating all elements, and the reflections as a tree of conjugates of simple reflections.
Steps as in F₄'s `words.py`: braid paths between reduced words built as in the proof of
Matsumoto's theorem. Writes `cosets.pkl`."""
import os, sys, pickle
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen import *
from model import M, mul

words = [()]
for e in range(1, NG):
    p, g = tree[e]; words.append(words[p] + (g,))
length = [len(w) for w in words]
idx = {g: i for i, g in enumerate(G)}

def alt(i, j, m):
    if m == 0: return ()
    return alt(j, i, m - 1) + (j,)

def wprod(w, e=0):
    for g in w: e = smul[e][g]
    return e

def apply_op(op, w):
    p, i, j = op
    if i == j:
        assert w[p:p + 2] == (i, i); return w[:p] + w[p + 2:]
    m = M[i][j]
    assert w[p:p + m] == alt(i, j, m), (op, w)
    return w[:p] + alt(j, i, m) + w[p + m:]

memo = {}
def path(u, v):
    """braid steps from the reduced word u to the reduced word v of the same element"""
    if u == v: return []
    key = (u, v)
    if key in memo: return memo[key]
    a, b = u[-1], v[-1]
    if a == b:
        res = path(u[:-1], v[:-1])
    else:
        m = M[a][b]
        y = wprod(alt(a, b, m), wprod(u))
        z = words[y]
        assert length[y] == len(u) - m
        za = z + alt(b, a, m); zb = z + alt(a, b, m)
        res = path(u, za) + [(len(z), b, a)] + path(zb, v)
    memo[key] = res
    return res

def cert(src, dst):
    """steps from the word src (reduced, or reduced up to a last letter) to the reduced dst"""
    e = wprod(src)
    assert e == wprod(dst)
    if len(src) == len(dst):
        ops = path(src, dst)
    else:
        assert len(src) == len(dst) + 2 or len(src) == len(dst) + 1 + 1
        i = src[-1]
        ops = path(src[:-1], dst + (i,)) + [(len(dst), i, i)]
    w = src
    for op in ops: w = apply_op(op, w)
    assert w == dst
    return ops


from model import RANK, NROOTS
CHAIN = [(0, 1, 2, 3, 4, 5), (0, 2, 3, 4, 5), (0, 2, 4, 5), (0, 2), (0,), ()]
X0 = [35, 1, 4, 3, 0]

def level(Lg, pl, x0):
    assert all(G[smul[0][k]][x0] == x0 for k in pl)
    def label(e): return G[invE[e]][x0]
    cw = [()]; cidx = {label(0): 0}
    for c in range(10 ** 6):
        if c >= len(cw): break
        for j in Lg:
            e = wprod(cw[c] + (j,))
            if label(e) not in cidx: cidx[label(e)] = len(cw); cw.append(cw[c] + (j,))
    cel = [wprod(w) for w in cw]
    ctab = {}; ccerts = {}
    for c in range(len(cw)):
        for j in Lg:
            e = smul[cel[c]][j]; c2 = cidx[label(e)]
            if e == cel[c2]:
                k = 0; dst = cw[c2]
            else:
                k = next(k for k in pl if smul[0][k] == idx[mul(G[e], G[invE[cel[c2]]])])
                dst = (k,) + cw[c2]
                k += 1
            ctab[(c, j)] = (k, c2); ccerts[(c, j)] = cert(cw[c] + (j,), dst)
    return dict(pl=pl, nc=len(cw), cw=cw, ctab=ctab, ccerts=ccerts, x0=x0, L=Lg)

if __name__ == '__main__':
    levels = [level(CHAIN[i], CHAIN[i + 1], X0[i]) for i in range(len(X0))]
    prodnc = 1
    for lv in levels: prodnc *= lv['nc']
    assert prodnc == NG, prodnc
    # base roots separating all elements (greedy stabilizer chain)
    base = []; st = list(G)
    while len(st) > 1:
        b = min(range(NROOTS), key=lambda x: (sum(1 for g in st if g[x] == x), x))
        base.append(b); st = [g for g in st if g[b] == b]
    base = tuple(base)
    assert len(set(tuple(g[x] for x in base) for g in G)) == NG
    # reflections as a tree: refl k = s · refl k' · s, or a simple reflection
    SIMPLE = [refl.index(smul[0][j]) for j in range(RANK)]
    par = {k: None for k in SIMPLE}; xw = {SIMPLE[j]: () for j in range(RANK)}
    ik = {SIMPLE[j]: j for j in range(RANK)}
    fr = list(SIMPLE)
    while fr:
        nf = []
        for k in fr:
            for j in range(RANK):
                k2 = conj[SIMPLE[j]][k]
                if k2 not in par:
                    par[k2] = (j, k); xw[k2] = (j,) + xw[k]; ik[k2] = ik[k]; nf.append(k2)
        fr = nf
    assert len(par) == n
    for k in range(n):
        x = wprod(xw[k])
        assert idx[mul(mul(G[x], G[smul[0][ik[k]]]), G[invE[x]])] == refl[k]
    print('levels', [lv['nc'] for lv in levels], 'certificates', sum(len(lv['ccerts']) for lv in levels),
          'steps', sum(len(c) for lv in levels for c in lv['ccerts'].values()),
          'max coset word', max(len(w) for lv in levels for w in lv['cw']),
          'base', base, 'max refl word', max(len(v) for v in xw.values()))
    pickle.dump(dict(levels=levels, base=base, par=par, xw=xw, ik=ik, simple=SIMPLE),
                open('cosets.pkl', 'wb'))
