"""A Python mirror of the checker `Hurwitz.ChainCertificate` (the functions of
`MathlibStaging/GroupTheory/Hurwitz/ChainCertificate.lean` with the data of E₇: `val z y` is the
inner product of the roots plus 2, `nv = 5`, `rf z = z mod 63`, `K = 2`), used to build the chain
certificates exactly as the kernel will check them: base points, candidates, covering words and
the hints of dead subtrees."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from model import *

NV = 5
K = 2
MIXA, MIXB, MIXC = 0x9E3779B97F4A7C15, 0xBF58476D1CE4E5B9, 0x94D049BB133111EB
M64 = 2 ** 64
def mix(a):
    """the finalizer of SplitMix64, of a + MIXA (as `Hurwitz.ChainCertificate.Data.mix`)"""
    z = (a + MIXA) % M64
    z = (z ^ (z >> 30)) * MIXB % M64
    z = (z ^ (z >> 27)) * MIXC % M64
    return z ^ (z >> 31)
VAL = [[IP[z][y] + 2 for y in range(NR)] for z in range(NR)]
RM = [[sum(1 << z for z in range(NR) if VAL[z][y] == v) for y in range(NR)] for v in range(NV)]
def rf(z): return z % NP

class Ctx:
    """the data of a representative: subgroup mask m, odd mask o, product permutation p"""
    def __init__(self, m, o, p):
        self.m, self.o, self.p = m, o, p
        self.porb = [[y, p[y]][:K] for y in range(NR)]
        cs = []
        for z in range(NR):
            acc = 0
            for y in reversed(self.porb[z]): acc = VAL[z][y] + NV * acc
            cs.append((m >> rf(z) & 1) + 2 * (o >> rf(z) & 1) + 4 * acc)
        self.cols = cs
        self.cols2 = [(cs[z], sum(mix(cs[y] * NV + VAL[z][y]) for y in range(NR)))
                      for z in range(NR)]
        self.fp = sum(mix(mix(a) + b) for a, b in self.cols2)
        self._cm = {}
    def colmask(self, b):
        if b not in self._cm:
            cz = self.cols2[b]
            self._cm[b] = sum(1 << y for y in range(NR) if self.cols2[y] == cz)
        return self._cm[b]
    def cmask(self, pi, b):
        acc = self.colmask(b)
        for e1, e2 in pi:
            for f1, f2 in zip(self.porb[e1], self.porb[e2]):
                acc &= RM[VAL[b][f1]][f2]
        return acc
    def cands(self, pi, b):
        m = self.cmask(pi, b)
        return [z for z in range(NR) if m >> z & 1]

def dead_hints(C, pi, ord_, budget=10 ** 5):
    """hints for the check `dead` at the node pi (branching on ord_), or None if the node may
    contain an element (a leaf with all points of ord_ assigned and no empty candidate set)"""
    for r in range(NR):
        if C.cmask(pi, r) == 0: return [r + 1]
    if not ord_: return None
    hs = [0]
    b = ord_[0]
    for z in C.cands(pi, b):
        h = dead_hints(C, pi + [(b, z)], ord_[1:], budget)
        if h is None: return None
        hs += h
    return hs

def run_dead(C, fuel, pi, ord_, hs):
    """the check `dead` of the Lean file"""
    if fuel == 0 or not hs: return None
    h, hs = hs[0], hs[1:]
    if h == 0:
        if not ord_: return None
        b = ord_[0]; acc = hs
        for z in C.cands(pi, b):
            if acc is None: return None
            acc = run_dead(C, fuel - 1, pi + [(b, z)], ord_[1:], acc)
        return acc
    if h - 1 < NR and C.cmask(pi, h - 1) == 0: return hs
    return None

def decode(b, f, c):
    out = []
    while f > 0 and c != 0:
        out.append(c % b - 1); c //= b; f -= 1
    return out

def encode(b, digits):
    c = 0
    for x in reversed(digits): c = c * b + x + 1
    return c

def applyU(u, y):
    for k in reversed(u): y = REFL[k][y]
    return y
