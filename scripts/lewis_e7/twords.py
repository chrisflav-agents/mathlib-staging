"""Shortest words in the reflections (Carter): for an element a, a reflection s_r with r in the
image of a - 1 lowers the reflection length rank(a - 1) by one; repeating gives a word of length
rank(a - 1), which is the reflection length."""
import os, sys
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from model import *

def rank(rows):
    m = [list(map(Fraction, r)) for r in rows]
    rk = 0; ncol = len(m[0]) if m else 0
    for c in range(ncol):
        piv = next((i for i in range(rk, len(m)) if m[i][c] != 0), None)
        if piv is None: continue
        m[rk], m[piv] = m[piv], m[rk]
        for i in range(len(m)):
            if i != rk and m[i][c] != 0:
                f = m[i][c] / m[rk][c]
                m[i] = [a - f * b for a, b in zip(m[i], m[rk])]
        rk += 1
    return rk

def cols_minus_id(a):
    """the columns of a - 1 in the basis of simple roots"""
    return [[ROOTS[a[i]][c] - (1 if c == i else 0) for c in range(RANK)] for i in range(RANK)]

def tword(a):
    word = []
    while a != ID:
        cm = cols_minus_id(a); rk = rank(cm)
        for k in range(NP):
            if rank(cm + [list(ROOTS[k])]) == rk:
                b = mul(REFL[k], a)
                if rank(cols_minus_id(b)) == rk - 1:
                    word.append(k); a = b; break
        else:
            raise AssertionError('no reflection')
    return word

if __name__ == '__main__':
    import random
    random.seed(0)
    for _ in range(20):
        w = [random.randrange(NP) for _ in range(9)]
        a = prodw(w); u = tword(a)
        assert prodw(u) == a and len(u) <= RANK
    print('ok')
