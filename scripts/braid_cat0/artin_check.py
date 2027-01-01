"""Checks for the step-0 analysis, using the faithful Artin action of B_n on the free group F_n.
sigma_i: x_i -> x_i x_{i+1} x_i^{-1}, x_{i+1} -> x_i, others fixed (generators 1-based)."""
from fractions import Fraction
N = 4
def red(w):
    out = []
    for g in w:
        if out and out[-1] == -g: out.pop()
        else: out.append(g)
    return tuple(out)
def inv(w): return tuple(-g for g in reversed(w))
def gen(i, e):
    def img(x):
        if e == 1:
            if x == i: return (i, i + 1, -i)
            if x == i + 1: return (i,)
        else:
            if x == i: return (i + 1,)
            if x == i + 1: return (-(i + 1), i, i + 1)
        return (x,)
    return img
def apply(word, x):
    """word = list of (i, e); braid acts as composition, leftmost first applied last (standard right action ignored: we just compare images)."""
    w = (x,)
    for (i, e) in reversed(word):
        f = gen(i, e); nw = []
        for g in w:
            nw.extend(f(g) if g > 0 else inv(f(-g)))
        w = red(nw)
    return w
def eq(u, v): return all(apply(u, x) == apply(v, x) for x in range(1, N + 1))
s = lambda i: [(i, 1)]; si = lambda i: [(i, -1)]
a, b = s(2), s(3)
c = s(1) + s(1) + s(2) + si(1) + si(1)
def braid(x, y): return eq(x + y + x, y + x + y)
print("a=s2,b=s3,c=s1^2 s2 s1^-2 braid relations:", braid(a, b), braid(b, c), braid(c, a))
print("commute? (sanity, expect False):", eq(a + c, c + a))
# Delta_4^2 = (s1 s2 s3)^4 commutes with a, b, c
D2 = (s(1) + s(2) + s(3)) * 4
print("full twist central:", all(eq(D2 + x, x + D2) for x in (a, b, c, s(1))))
# Prop 3.1 threshold: 3R_3 >= 1 - (3k-4)/((k-1)(k-2)) > 3/4  iff  (3k-4)/((k-1)(k-2)) < 1/4
ks = [k for k in range(3, 60) if Fraction(3 * k - 4, (k - 1) * (k - 2)) < Fraction(1, 4)]
print("smallest k with ratio > 1/2:", ks[0], "-> B_%d" % (2 * ks[0]))

import itertools
letters = [(i, e) for i in (1, 2, 3) for e in (1, -1)]
found = []
for L in range(1, 5):
    for w in itertools.product(letters, repeat=L):
        w = list(w)
        winv = [(i, -e) for (i, e) in reversed(w)]
        cc = w + a + winv
        if braid(a, cc) and braid(b, cc) and not eq(cc, a) and not eq(cc, b):
            if not eq(cc, s(2) + s(3) + si(2)):
                found.append(w)
    if found: break
print("conjugates w s2 w^-1 braiding with s2 and s3 (excluding s2 s3 s2^-1):", found[:6])

def perm(word):
    p = list(range(N + 1))
    for (i, e) in word:
        p[i], p[i + 1] = p[i + 1], p[i]
    return p
found = []
for L in range(1, 6):
    for w in itertools.product(letters, repeat=L):
        w = list(w); winv = [(i, -e) for (i, e) in reversed(w)]
        cc = w + a + winv
        pc = perm(cc)
        if sorted(i for i in range(1, N + 1) if pc[i] != i) == [2, 4] and braid(a, cc) and braid(b, cc):
            found.append(w)
    if found: break
print("triangle third generators w s2 w^-1:", found[:4])
w = found[0]; winv = [(i, -e) for (i, e) in reversed(w)]
c = w + a + winv
print("c =", c, "braids:", braid(a, b), braid(b, c), braid(c, a))
# Delta_4^2 commutes with c
print("full twist commutes with c:", eq(D2 + c, c + D2))

excl = [s(2) + s(3) + si(2), s(3) + s(2) + si(3)]
found = []
for L in range(1, 8):
    for w in itertools.product(letters, repeat=L):
        w = list(w)
        if any(w[k][0] == w[k + 1][0] and w[k][1] == -w[k + 1][1] for k in range(L - 1)): continue
        winv = [(i, -e) for (i, e) in reversed(w)]
        cc = w + b + winv
        pc = perm(cc)
        if sorted(i for i in range(1, N + 1) if pc[i] != i) == [2, 4] and braid(a, cc) and braid(b, cc) \
                and not any(eq(cc, x) for x in excl):
            found.append(w)
    if found: break
print("annular third generators w s3 w^-1:", found[:4])
w = found[0]; winv = [(i, -e) for (i, e) in reversed(w)]
c = w + b + winv
print("c =", c, "braids:", braid(a, b), braid(b, c), braid(c, a), "D2 commutes:", eq(D2 + c, c + D2))

def conj(w, x):
    winv = [(i, -e) for (i, e) in reversed(w)]
    return w + x + winv
rho = None
for L in range(1, 6):
    for w in itertools.product(letters, repeat=L):
        w = list(w)
        if eq(conj(w, a), b) and eq(conj(w, b), c) and eq(conj(w, c), a):
            rho = w; break
    if rho: break
print("rho =", rho, " rho^3 == Delta_4^2:", eq(rho * 3, D2), " rho^3 == Delta_4^-2:", eq(rho * 3 + D2, []))
