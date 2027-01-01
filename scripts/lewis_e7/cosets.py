"""The nested coset model of E₇ for the chain of parabolic subgroups found by `chain.py`:
E₇ ⊃ D₆ = ⟨s1, …, s6⟩ ⊃ A₅ = ⟨s1, s3, s4, s5, s6⟩ ⊃ A₃ × A₁ = ⟨s1, s3, s4, s6⟩ ⊃ A₃ = ⟨s1, s3, s4⟩
⊃ A₂ = ⟨s1, s3⟩ ⊃ A₁ = ⟨s1⟩ ⊃ 1. For each level: the minimal representatives c of the cosets P c
of the smaller subgroup P in the larger one (breadth first over the labels c⁻¹ x₀, for a root x₀
fixed by P), with certificates turning `c ++ [j]` into `[k] ++ c'` (k a letter of P) or `c'`
(Deodhar's lemma), by braid paths between reduced words built as in the proof of Matsumoto's
theorem. Also the reflections as a tree of conjugates of simple reflections. Reduced words are
computed from descents (no table of the group). Writes `cosets.pkl`."""
import os, sys, pickle
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from model import *

MM = [[1 if i == j else (3 if CARTAN[i][j] else 2) for j in range(RANK)] for i in range(RANK)]

def wprod(w, e=ID):
    for g in w: e = mul(e, S[g])
    return e

def length(g): return sum(1 for k in range(NP) if g[k] >= NP)

def reduced_word(g):
    """a reduced word of g: strip right descents (g α_i < 0)"""
    w = []
    while g != ID:
        i = next(i for i in range(RANK) if g[i] >= NP)
        w.append(i); g = mul(g, S[i])
    return tuple(reversed(w))

def alt(i, j, m):
    if m == 0: return ()
    return alt(j, i, m - 1) + (j,)

def apply_op(op, w):
    p, i, j = op
    if i == j:
        assert w[p:p + 2] == (i, i); return w[:p] + w[p + 2:]
    m = MM[i][j]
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
        m = MM[a][b]
        # y = u · (alternating word ending in a, b)^{-1}, of length len(u) - m
        y = wprod(u)
        for g in reversed(alt(a, b, m)): y = mul(y, S[g])
        z = reduced_word(y)
        assert len(z) == len(u) - m
        za = z + alt(b, a, m); zb = z + alt(a, b, m)
        res = path(u, za) + [(len(z), b, a)] + path(zb, v)
    memo[key] = res
    return res

def cert(src, dst):
    """steps from the word src (reduced, or reduced up to a last letter) to the reduced dst"""
    assert wprod(src) == wprod(dst)
    if len(src) == len(dst):
        ops = path(src, dst)
    else:
        assert len(src) == len(dst) + 2
        i = src[-1]
        ops = path(src[:-1], dst + (i,)) + [(len(dst), i, i)]
    w = src
    for op in ops: w = apply_op(op, w)
    assert w == dst
    return ops

CHAIN = [(0, 1, 2, 3, 4, 5, 6), (1, 2, 3, 4, 5, 6), (1, 3, 4, 5, 6), (1, 3, 4, 6), (1, 3, 4),
         (1, 3), (1,), ()]
X0 = [62, 0, 36, 6, 5, 2, 1]

def level(Lg, pl, x0):
    assert all(S[k][x0] == x0 for k in pl)
    def label(e): return inv(e)[x0]
    cw = [()]; cidx = {label(ID): 0}; cel = [ID]
    c = 0
    while c < len(cw):
        for j in Lg:
            e = mul(cel[c], S[j])
            if label(e) not in cidx:
                cidx[label(e)] = len(cw); cw.append(cw[c] + (j,)); cel.append(e)
        c += 1
    ctab = {}; ccerts = {}
    for c in range(len(cw)):
        for j in Lg:
            e = mul(cel[c], S[j]); c2 = cidx[label(e)]
            if e == cel[c2]:
                k = 0; dst = cw[c2]
            else:
                q = mul(e, inv(cel[c2]))
                k = next(k for k in pl if S[k] == q)
                dst = (k,) + cw[c2]
                k += 1
            ctab[(c, j)] = (k, c2); ccerts[(c, j)] = cert(cw[c] + (j,), dst)
    return dict(pl=pl, nc=len(cw), cw=cw, ctab=ctab, ccerts=ccerts, x0=x0, L=Lg)

if __name__ == '__main__':
    levels = [level(CHAIN[i], CHAIN[i + 1], X0[i]) for i in range(len(X0))]
    prodnc = 1
    for lv in levels: prodnc *= lv['nc']
    assert prodnc == ORDER, prodnc
    # reflections as a tree: refl k = s · refl k' · s, or a simple reflection (root k = α_j)
    par = {j: None for j in range(RANK)}; xw = {j: () for j in range(RANK)}
    ik = {j: j for j in range(RANK)}
    fr = list(range(RANK))
    while fr:
        nf = []
        for k in fr:
            for j in range(RANK):
                k2 = CJ[j][k]
                if k2 not in par:
                    par[k2] = (j, k); xw[k2] = (j,) + xw[k]; ik[k2] = ik[k]; nf.append(k2)
        fr = nf
    assert len(par) == NP
    for k in range(NP):
        x = wprod(xw[k])
        assert mul(mul(x, S[ik[k]]), inv(x)) == REFL[k]
    print('levels', [lv['nc'] for lv in levels], 'certificates',
          sum(len(lv['ccerts']) for lv in levels),
          'steps', sum(len(c) for lv in levels for c in lv['ccerts'].values()),
          'max coset word', max(len(w) for lv in levels for w in lv['cw']),
          'max refl word', max(len(v) for v in xw.values()))
    pickle.dump(dict(levels=levels, par=par, xw=xw, ik=ik), open('cosets.pkl', 'wb'))
