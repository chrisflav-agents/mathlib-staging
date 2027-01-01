"""Jeong's chain criterion (arXiv:2009.09350, Section 2.7 and Theorem 5/12).

Brute-force reference implementation.  A partition of {0..n-1} (point k stands for k+1 in the paper)
is a tuple of frozensets (its blocks, singletons included), sorted.
"""
import itertools, sys
from functools import lru_cache

def set_partitions(n):
    def rec(i, blocks):
        if i == n:
            yield tuple(sorted(frozenset(b) for b in blocks)) if False else [frozenset(b) for b in blocks]
            return
        for b in blocks:
            b.append(i); yield from rec(i + 1, blocks); b.pop()
        blocks.append([i]); yield from rec(i + 1, blocks); blocks.pop()
    for p in rec(0, []):
        yield canon(p)

def canon(blocks):
    return tuple(sorted((frozenset(b) for b in blocks), key=lambda b: min(b)))

def cross_blocks(s, t):
    if len(s) < 2 or len(t) < 2 or (s & t):
        return False
    for a, b in itertools.combinations(sorted(s), 2):
        inside = [x for x in t if a < x < b]
        outside = [x for x in t if x < a or x > b]
        if inside and outside:
            return True
    return False

def noncrossing(p):
    return not any(cross_blocks(s, t) for s, t in itertools.combinations(p, 2))

def crossing(p, q):
    return any(cross_blocks(s, t) for s in p for t in q)

def leq(p, q):
    return all(any(s <= t for t in q) for s in p)

def rank(p, n):
    return n - len(p)

def consecutive(b, n):
    # cyclically consecutive subset of Z/n
    if len(b) == n: return True
    for start in b:
        if all(((start + k) % n) in b for k in range(len(b))):
            return True
    return False

def universal_vertex(p, n):
    blocks = [b for b in p if len(b) > 1]
    return len(blocks) == 1 and consecutive(blocks[0], n)

def dual(p, n):
    # Kreweras complement: cycles of i -> pi^{-1}(i+1), pi = cyclic successor within a block
    blk = {}
    for b in p:
        for x in b: blk[x] = b
    def pinv(x):
        b = sorted(blk[x]); k = b.index(x); return b[k - 1]
    seen = set(); blocks = []
    for i in range(n):
        if i in seen: continue
        cyc = []; x = i
        while x not in seen:
            seen.add(x); cyc.append(x); x = pinv((x + 1) % n)
        blocks.append(cyc)
    return canon(blocks)

class NC:
    def __init__(self, n):
        self.n = n
        allp = [p for p in set_partitions(n) if noncrossing(p)]
        self.all = allp
        self.inner = [p for p in allp if 1 <= rank(p, n) <= n - 2]
        self.idx = {p: k for k, p in enumerate(self.inner)}
        N = len(self.inner)
        self.rk = [rank(p, n) for p in self.inner]
        self.lt = [[leq(p, q) and p != q for q in self.inner] for p in self.inner]
        self.crossm = [[crossing(p, q) for q in self.inner] for p in self.inner]
        self.univ = [universal_vertex(p, n) for p in self.inner]
        self.dualidx = [self.idx[dual(p, n)] for p in self.inner]
        self.maskv = None

    def Fi(self, F):
        """F: list of indices (a chain). returns list of F_i (frozensets)"""
        n = self.n; res = []
        for i in range(n):
            best = None
            for k in F:
                for b in self.inner[k]:
                    if i in b and len(b) > 1 and (best is None or len(b) < len(best)):
                        best = b
            res.append(best if best is not None else frozenset(range(n)))
        return res

    def mask(self, F):
        n = self.n; m = 0
        for i, b in enumerate(self.Fi(F)):
            if (i - 1) % n in b: m |= 1 << (2 * i)
            if (i + 1) % n in b: m |= 1 << (2 * i + 1)
        return m

    def cond1(self, F):
        rks = {self.rk[k] for k in F}
        cork = set(range(1, self.n - 1)) - rks
        return any(r in cork and r + 1 in cork for r in cork)

    def cond2(self, F):
        return any(not self.univ[k] for k in F)

    def gaps(self, F):
        Fs = sorted(F, key=lambda k: self.rk[k])
        N = len(self.inner)
        res = []
        res.append([q for q in range(N) if self.lt[q][Fs[0]]])
        for a, b in zip(Fs, Fs[1:]):
            res.append([q for q in range(N) if self.lt[a][q] and self.lt[q][b]])
        res.append([q for q in range(N) if self.lt[Fs[-1]][q]])
        return res

    def cond3(self, F):
        for g in self.gaps(F):
            for x, y in itertools.combinations(g, 2):
                if self.crossm[x][y]:
                    return (x, y)
        return None

    def maxchain_masks(self):
        if self.maskv is not None: return self.maskv
        n = self.n
        byrank = {}
        for k, r in enumerate(self.rk): byrank.setdefault(r, []).append(k)
        masks = set()
        def rec(chain):
            if len(chain) == n - 2:
                masks.add(self.mask(chain)); return
            for q in byrank[len(chain) + 1]:
                if not chain or self.lt[chain[-1]][q]:
                    chain.append(q); rec(chain); chain.pop()
        rec([])
        # keep minimal masks
        ms = sorted(masks, key=lambda m: bin(m).count('1'))
        mins = []
        for m in ms:
            if not any((x & m) == x for x in mins): mins.append(m)
        self.maskv = (masks, mins)
        return self.maskv

    def cond4(self, F):
        masks, mins = self.maxchain_masks()
        m = self.mask(F)
        for x in mins:
            if x & m == 0: return x
        return None

    def chains(self):
        N = len(self.inner)
        up = [[q for q in range(N) if self.lt[p][q]] for p in range(N)]
        def rec(chain):
            yield list(chain)
            for q in up[chain[-1]]:
                chain.append(q); yield from rec(chain); chain.pop()
        for p in range(N):
            yield from rec([p])

def main(n):
    nc = NC(n)
    print("n", n, "|NC_n|", len(nc.all), "inner", len(nc.inner))
    masks, mins = nc.maxchain_masks()
    print("distinct maxchain masks", len(masks), "minimal", len(mins))
    tot = 0; cnt = {}; bad = []
    for F in nc.chains():
        tot += 1
        def allc(G):
            return nc.cond1(G) and nc.cond2(G) and nc.cond3(G) is not None and nc.cond4(G) is not None
        a = allc(F)
        if a:
            Fd = [nc.dualidx[k] for k in F]
            if allc(Fd):
                bad.append(F)
    print("chains", tot, "bad", len(bad))
    for F in bad[:50]:
        print([sorted(sorted(x + 1 for x in b) for b in nc.inner[k] if len(b) > 1) for k in sorted(F, key=lambda k: nc.rk[k])])
    return nc, bad

if __name__ == "__main__":
    main(int(sys.argv[1]))
