"""Shared helpers for the certificate search of E₇: keys of tuples of reflections (indices of
positive roots), their canonical forms with conjugators, conjugation of tuples and braid moves.
Elements are permutations of the roots (`model.py`)."""
import os, sys, pickle
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from model import *
from canon import canon, canon_conj, state, stabsize, REPS, repcls, pdata

def key(t):
    """(product, subgroup mask, class counts) of a tuple"""
    p = prodw(t)
    H = conjclose(sum(1 << x for x in set(t)))
    cls = classes(H)
    return p, H, tuple(sum(1 for x in t if c >> x & 1) for c in cls)

def oddmask(t):
    p, H, c = key(t)
    O = 0
    for cc, x in zip(classes(H), c):
        if x % 2: O |= cc
    return O

def ckey(t): return canon(*key(t))

def conjt(g, t):
    """the tuple g t g^-1"""
    return tuple(pos(g[x]) for x in t)

def apply(x, m):
    i, d = divmod(m, 2); a, b = x[i], x[i + 1]
    if d == 0: return x[:i] + (CJ[a][b], a) + x[i + 2:]
    return x[:i] + (b, CJ[b][a]) + x[i + 2:]

def neighbors(x):
    for i in range(len(x) - 1):
        a, b = x[i], x[i + 1]
        yield 2 * i, x[:i] + (CJ[a][b], a) + x[i + 2:]
        yield 2 * i + 1, x[:i] + (b, CJ[b][a]) + x[i + 2:]

def run(x, word):
    for m in word: x = apply(x, m)
    return x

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

def pairs(ps): return tuple(y for r in ps for y in (r, r))
