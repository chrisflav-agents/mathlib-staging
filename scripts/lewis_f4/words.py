"""Normal words for the 1152 elements of F₄ (the breadth-first tree words, which are shortest)
and, for every element e and simple reflection i, a rewriting certificate turning
words[e] ++ [i] into words[e * s_i], using only s_i s_i = 1 and the braid relations.

A step (p, i, j) is, for i = j, the cancellation of `i i` at position p, and for i ≠ j the
replacement of the alternating word of length m(i, j) ending in j at position p by the one ending
in i (as `applyOp` in the Lean files). Braid paths between reduced words are built recursively
as in the proof of Matsumoto's theorem."""
import os, sys, pickle
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen import *
from model import M

words = [()]
for e in range(1, NG):
    p, g = tree[e]; words.append(words[p] + (g,))
smul = [[idx[mul(G[e], S[g])] for g in range(4)] for e in range(NG)]
length = [len(w) for w in words]

def alt(i, j, m):
    """mathlib's alternatingWord i j m: ends with j"""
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
        y = wprod(alt(a, b, m), wprod(u))  # u * w0(a, b)
        z = words[y]
        assert length[y] == len(u) - m
        za = z + alt(b, a, m); zb = z + alt(a, b, m)
        res = path(u, za) + [(len(z), b, a)] + path(zb, v)
    memo[key] = res
    return res

if __name__ == '__main__':
    certs = {}
    for e in range(NG):
        for i in range(4):
            f = smul[e][i]; src = words[e] + (i,)
            if length[f] == length[e] + 1:
                ops = path(src, words[f])
            else:
                z = words[f] + (i,)
                ops = path(words[e], z) + [(len(words[f]), i, i)]
            w = src
            for op in ops: w = apply_op(op, w)
            assert w == words[f]
            certs[(e, i)] = ops
    tot = sum(len(v) for v in certs.values())
    print('max ops', max(len(v) for v in certs.values()), 'total', tot, 'max length', max(length))
    pickle.dump(dict(words=words, smul=smul, certs=certs), open('words.pkl', 'wb'))
