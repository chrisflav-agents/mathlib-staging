"""The coset model of H₄: the parabolic subgroup P = ⟨s₁, s₂, s₃⟩ (of type H₃) with normal words
(breadth first, letters 1, 2, 3) and rewriting certificates for right multiplication by s₁, s₂,
s₃, and the 120 minimal representatives c of the cosets P c with certificates turning
`c ++ [j]` into `[k] ++ c'` (k ∈ {1, 2, 3}) or `c'` (Deodhar's lemma). Also the root x₀ fixed by
P, base roots separating P, and the reflections as a tree of conjugates of simple reflections.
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

if __name__ == '__main__':
    PL = (1, 2, 3)
    # the parabolic subgroup
    pw = [()]; pidx = {0: 0}
    for h in range(10 ** 6):
        if h >= len(pw): break
        for k in PL:
            f = wprod(pw[h] + (k,))
            if f not in pidx: pidx[f] = len(pw); pw.append(pw[h] + (k,))
    assert len(pw) == 120
    pel = [wprod(w) for w in pw]
    psm = [[pidx[smul[pel[h]][k]] for k in PL] for h in range(120)]
    pcerts = [[cert(pw[h] + (k,), pw[psm[h][ki]]) for ki, k in enumerate(PL)] for h in range(120)]
    # the root fixed by P
    x0 = next(x for x in range(120) if all(G[smul[0][k]][x] == x for k in PL))
    def label(e): return G[invE[e]][x0]
    cw = [()]; cidx = {label(0): 0}
    for c in range(10 ** 6):
        if c >= len(cw): break
        for j in range(4):
            e = wprod(cw[c] + (j,))
            if label(e) not in cidx: cidx[label(e)] = len(cw); cw.append(cw[c] + (j,))
    assert len(cw) == 120
    cel = [wprod(w) for w in cw]
    ctab = []; ccerts = []
    for c in range(120):
        row = []; crow = []
        for j in range(4):
            e = smul[cel[c]][j]; c2 = cidx[label(e)]
            if e == cel[c2]:
                k = 0; dst = cw[c2]
            else:
                # e = s_k c2 with k in P
                k = next(k for k in PL if smul[0][k] == idx[mul(G[e], G[invE[cel[c2]]])])
                dst = (k,) + cw[c2]
                k += 1
            row.append((k, c2)); crow.append(cert(cw[c] + (j,), dst))
        ctab.append(row); ccerts.append(crow)
    # base roots separating P
    import itertools
    base = next(b for b in itertools.combinations(range(120), 3)
                if len(set(tuple(G[p][x] for x in b) for p in pel)) == 120)
    # reflections as a tree: refl k = s · refl k' · s, or a simple reflection
    SIMPLE = [refl.index(smul[0][j]) for j in range(4)]
    par = {k: None for k in SIMPLE}; xw = {SIMPLE[j]: () for j in range(4)}
    ik = {SIMPLE[j]: j for j in range(4)}
    fr = list(SIMPLE)
    while fr:
        nf = []
        for k in fr:
            for j in range(4):
                k2 = conj[SIMPLE[j]][k]
                if k2 not in par:
                    par[k2] = (j, k); xw[k2] = (j,) + xw[k]; ik[k2] = ik[k]; nf.append(k2)
        fr = nf
    assert len(par) == 60
    for k in range(60):
        x = wprod(xw[k])
        assert idx[mul(mul(G[x], G[smul[0][ik[k]]]), G[invE[x]])] == refl[k]
    print('P certs steps', sum(len(c) for r in pcerts for c in r), 'coset certs steps',
          sum(len(c) for r in ccerts for c in r), 'max coset word', max(map(len, cw)),
          'x0', x0, 'base', base, 'max refl word', max(len(v) for v in xw.values()))
    pickle.dump(dict(pw=pw, psm=psm, pcerts=pcerts, cw=cw, ctab=ctab, ccerts=ccerts, x0=x0,
                     base=base, par=par, xw=xw, ik=ik, simple=SIMPLE), open('cosets.pkl', 'wb'))
