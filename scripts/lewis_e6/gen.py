"""Group tables of E₆: elements in breadth-first order (right multiplication by the simple
reflections), the 36 reflections ordered by element index, right multiplication by reflections,
conjugation of reflections by reflections and by all elements. Cached in `tables.pkl`."""
import os, sys, pickle
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

def _build():
    from model import S, ID, mul, inv, ORDER
    G = [ID]; tree = [None]; idx = {ID: 0}
    for e, x in enumerate(G):
        for i, s in enumerate(S):
            y = mul(x, s)
            if y not in idx:
                idx[y] = len(G); G.append(y); tree.append((e, i))
    assert len(G) == ORDER
    smul = [[idx[mul(x, s)] for s in S] for x in G]
    refl = sorted(set(idx[mul(mul(x, s), inv(x))] for x in G for s in S))
    assert len(refl) == 36
    ridx = {g: k for k, g in enumerate(refl)}
    rmul = [[idx[mul(x, G[r])] for r in refl] for x in G]
    invE = [idx[inv(x)] for x in G]
    cjE = [[ridx[idx[mul(mul(x, G[r]), xi)]] for r in refl]
           for x, xi in ((x, G[invE[e]]) for e, x in enumerate(G))]
    return dict(G=G, tree=tree, smul=smul, refl=refl, rmul=rmul, invE=invE, cjE=cjE)

_path = os.path.join(HERE, 'tables.pkl')
if os.path.exists(_path):
    T = pickle.load(open(_path, 'rb'))
else:
    T = _build(); pickle.dump(T, open(_path, 'wb'))
G = T['G']; tree = T['tree']; smul = T['smul']; refl = T['refl']; rmul = T['rmul']
invE = T['invE']; cjE = T['cjE']
NG = len(G); n = len(refl)
ridx = {g: k for k, g in enumerate(refl)}
conj = [[cjE[refl[a]][b] for b in range(n)] for a in range(n)]

def prod(t, e=0):
    for k in t: e = rmul[e][k]
    return e

def cjm(g, m):
    """conjugate a mask of reflections by the element g"""
    r = 0; row = cjE[g]
    while m:
        low = m & -m; r |= 1 << row[low.bit_length() - 1]; m ^= low
    return r

def bits(m):
    while m:
        low = m & -m; yield low.bit_length() - 1; m ^= low

def conjclose(mask):
    while True:
        new = mask
        for a in bits(mask):
            for b in bits(mask): new |= 1 << conj[a][b]
        if new == mask: return mask
        mask = new

def elements(mask):
    S_ = {0}; fr = [0]; ks = list(bits(mask))
    while fr:
        x = fr.pop(); row = rmul[x]
        for k in ks:
            y = row[k]
            if y not in S_: S_.add(y); fr.append(y)
    return S_

def classes(mask):
    """the classes of reflections of the subgroup, ordered by least element"""
    cls = []; seen = 0; ks = list(bits(mask))
    for k in ks:
        if not seen >> k & 1:
            orb = 1 << k; fr = [k]
            while fr:
                c = fr.pop()
                for s in ks:
                    d = conj[s][c]
                    if not orb >> d & 1: orb |= 1 << d; fr.append(d)
            cls.append(orb); seen |= orb
    return cls

def all_subgroups():
    """All reflection subgroups, as conjugation closed masks, closing {0} under adding a
    reflection."""
    res = {0}; fr = [0]
    while fr:
        m = fr.pop()
        for k in range(n):
            if not m >> k & 1:
                m2 = conjclose(m | 1 << k)
                if m2 not in res: res.add(m2); fr.append(m2)
    return sorted(res, key=lambda m: (bin(m).count('1'), m))
