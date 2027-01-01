"""Shared helpers: keys of tuples, conjugation, stabilizers, braid moves."""
import os, sys, pickle
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from gen import *
from canon import canon, conjE, REPS, idx, mulp
from keys import step, ckey

def mul_idx(a, b): return idx[mulp(G[a], G[b])]

def key(t):
    s = (0, 0, ())
    for x in t: s = step(s, x)
    return s

def fkey(t):
    """(p, H, count function on class masks), a conjugation-equivariant form of the key"""
    p, H, c = key(t)
    cls = classes(H)
    return (p, H, frozenset((cls[i], c[i]) for i in range(len(c)) if c[i]))

def act(g, fk):
    p, H, f = fk
    return (conjE(g, p), cjm(g, H), frozenset((cjm(g, m), x) for m, x in f))

def conjt(g, t): return tuple(cjE[g][x] for x in t)

def stabilizer(fk):
    """all g with act(g, fk) = fk"""
    p, H, f = fk
    return [g for g in range(NG) if cjm(g, H) == H and conjE(g, p) == p and act(g, fk) == fk]

def apply(x, m):
    i, d = divmod(m, 2); a, b = x[i], x[i + 1]
    if d == 0: return x[:i] + (conj[a][b], a) + x[i + 2:]
    return x[:i] + (b, conj[b][a]) + x[i + 2:]

def neighbors(x):
    for i in range(len(x) - 1):
        a, b = x[i], x[i + 1]
        yield 2 * i, x[:i] + (conj[a][b], a) + x[i + 2:]
        yield 2 * i + 1, x[:i] + (b, conj[b][a]) + x[i + 2:]

def _path(fa, fb, y):
    p = []; x = y
    while fa[x] is not None:
        x0, m = fa[x]; p.append(m); x = x0
    p.reverse()
    x = y
    while fb[x] is not None:
        x1, m = fb[x]; p.append(m); x = x1
    return p

def bibfs(src, targets, maxn=3_000_000):
    """A shortest braid word from src to one of the targets (bidirectional BFS)."""
    if src in targets: return []
    fa = {src: None}; fb = {t: None for t in targets}
    qa = [src]; qb = list(targets)
    while qa and qb:
        if len(qa) <= len(qb):
            nq = []
            for x in qa:
                for m, y in neighbors(x):
                    if y not in fa:
                        fa[y] = (x, m); nq.append(y)
                        if y in fb: return _path(fa, fb, y)
            qa = nq
        else:
            nq = []
            for x in qb:
                for m, y in neighbors(x):
                    if y not in fb:
                        fb[y] = (x, m ^ 1); nq.append(y)
                        if y in fa: return _path(fa, fb, y)
            qb = nq
        if len(fa) + len(fb) > maxn: return None
    return None

def run(x, word):
    for m in word: x = apply(x, m)
    return x
