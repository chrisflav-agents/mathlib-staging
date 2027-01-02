"""Witnesses that a chain F of NCP_8 and its dual satisfy Jeong's Conditions I-IV."""
import sys, jeong, gen_data as g
n = 8
nc = jeong.NC(n)
def minseq(p):
    a = [0] * n
    for b in p:
        m = min(b)
        for x in b: a[x] = m
    return a
def parse(s):
    """'1234|5678 < ...' -> list of indices"""
    out = []
    for part in s.split("<"):
        blocks = [frozenset(int(ch) - 1 for ch in blk) for blk in part.strip().split("|")]
        pts = set().union(*blocks)
        p = jeong.canon(blocks + [frozenset([x]) for x in range(n) if x not in pts])
        out.append(nc.idx[p])
    return out
def max_chain_witness(F):
    m = nc.mask(F)
    byrank = {}
    for k, r in enumerate(nc.rk): byrank.setdefault(r, []).append(k)
    def rec(ch):
        if len(ch) == n - 2:
            return list(ch) if nc.mask(ch) & m == 0 else None
        for q in byrank[len(ch) + 1]:
            if not ch or nc.lt[ch[-1]][q]:
                ch.append(q); r = rec(ch); ch.pop()
                if r: return r
        return None
    return rec([])
def gap_index(F, x, y):
    Fs = sorted(F, key=lambda k: nc.rk[k])
    for i, gp in enumerate(nc.gaps(F)):
        if x in gp and y in gp: return i
def witness(F):
    Fs = sorted(F, key=lambda k: nc.rk[k])
    assert nc.cond1(Fs) and nc.cond2(Fs)
    x, y = nc.cond3(Fs)
    C = max_chain_witness(Fs)
    assert C is not None
    return dict(F=[minseq(nc.inner[k]) for k in Fs], gap=gap_index(Fs, x, y),
                P=minseq(nc.inner[x]), Q=minseq(nc.inner[y]), C=[minseq(nc.inner[k]) for k in C])
if __name__ == "__main__":
    for s in sys.argv[1:]:
        F = parse(s)
        Fd = [nc.dualidx[k] for k in F]
        print(s, witness(F), witness(Fd))
