"""Writes the data files of the certificate for Lewis's conjecture in type E₆
(`MathlibStaging/GroupTheory/Coxeter/E6/HurwitzData*.lean` and `.../E6/TableData.lean`) from
`data/cert.json` (written by `certificate.py`), after simulating the checks of
`Hurwitz.OrbitCertificate` exactly as the Lean definitions compute them."""
import os, sys, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen import G, refl, conj, n

HERE = os.path.dirname(os.path.abspath(__file__))
OUTDIR = os.path.join(HERE, '..', '..', 'MathlibStaging', 'GroupTheory', 'Coxeter', 'E6')
C = json.load(open(os.path.join(HERE, 'data', 'cert.json')))
subs, reps, table = C['subs'], C['reps'], C['table']
BASE, SIMPLE = C['beta'], C['simple']
D, WD, N = 72, 7, 51840
MFUEL = 1024
rp = [[G[refl[k]][i] for i in range(D)] for k in range(n)]

def enc(word, base):
    c = 0
    for m in reversed(word):
        assert 0 <= m < base - 1
        c = c * base + (m + 1)
    return c

def decode(b, f, c):
    out = []
    while f > 0 and c != 0:
        out.append(c % b - 1); c //= b; f -= 1
    return out

# ------------------------------------------------------------------ the Lean functions
def conjU(u, k):
    for x in reversed(u): k = conj[x][k]
    return k
def applyU(u, y):
    for x in reversed(u): y = rp[x][y]
    return y
def applyInv(u, y):
    for x in u: y = rp[x][y]
    return y
def code(pts):
    c = 0
    for x in reversed(pts): c = x + D * c
    return c
def pval(c, y): return (c >> (WD * y)) % 2 ** WD
def bitsOf(l):
    m = 0
    for k in l: m |= 1 << k
    return m
def conjMask(l, m, u):
    return m if m == 2 ** n - 1 else bitsOf(conjU(u, k) for k in l)
def parMask(cls, w):
    m = 0
    for r, c in reversed(cls):
        if sum(1 for k in w if c >> k & 1) % 2 == 1: m |= c
    return m
def key(r, s, u):
    b = [applyU(u, pval(r['pcode'], applyInv(u, x))) for x in BASE]
    return code(b) + D ** len(BASE) * (conjMask(s['elts'], s['mask'], u) +
                                       2 ** n * conjMask(r['odd'], bitsOf(r['odd']), u))
def word(c): return decode(64, 8, c)
def expand(r, c): return [x for i in decode(8, 32, c) for x in r['gens'][i][0]]
def elemKey(r, c): return code([applyU(expand(r, c), x) for x in BASE])
def increasing(l): return all(a < b for a, b in zip(l, l[1:]))
def move(m, l):
    i = m // 2
    if i + 1 >= len(l): return l
    a, b = l[i], l[i + 1]
    if m % 2 == 0: return l[:i] + [conj[a][b], a] + l[i + 2:]
    return l[:i] + [b, conj[b][a]] + l[i + 2:]
def runBase(b, f, c, l):
    while f > 0 and c != 0:
        l = move(c % b - 1, l); c //= b; f -= 1
    return l
def pairs(ps): return [y for p in ps for y in (p, p)]
def orbit(gens, start, fuel):
    cur = start
    for _ in range(fuel):
        cur |= bitsOf(conj[s][k] for k in range(n) if cur >> k & 1 for s in gens)
    return cur
def orbit_depth(gens, start):
    d = 0; cur = start
    while True:
        nxt = cur | bitsOf(conj[s][k] for k in range(n) if cur >> k & 1 for s in gens)
        if nxt == cur: return d
        cur = nxt; d += 1

# ------------------------------------------------------------------ convert and check
FUEL = 0
for s in subs:
    s['elts'] = s.pop('hl'); s['base'] = s.pop('gamma'); s['pts'] = s.pop('Y')
    for r0, c in s['cls']: FUEL = max(FUEL, orbit_depth(s['elts'], 1 << r0))
for r in reps:
    FUEL = max(FUEL, orbit_depth(r['w'], bitsOf(r['w'])))
    r['odd'] = r.pop('ol')
    r['pcode'] = sum(v << (WD * i) for i, v in enumerate(r['pcode']))
    r['gens'] = [(u, enc(p, 32)) for u, p in r['gens']]
    r['elems'] = [enc(wd, 8) for wd in r['S']]
    r['trans'] = [enc(u, 64) for u in r['A']]
print('fuel', FUEL)

def checkSub(s):
    m = s['mask']; P = bitsOf(s['pts'])
    assert m < 2 ** n and bitsOf(s['elts']) == m
    assert all(sum(1 for r0, c in s['cls'] if c >> k & 1) == 1 for k in s['elts'])
    for r0, c in s['cls']:
        assert c & m == c and c >> r0 & 1
        assert all(c >> conj[t][k] & 1 for t in s['elts'] for k in range(n) if c >> k & 1)
        assert c & orbit(s['elts'], 1 << r0, FUEL) == c
    if m != 2 ** n - 1:
        L = len(s['base'])
        def points(y): return [(y // D ** i) % D for i in range(L)]
        assert all(b < D for b in s['base']) and P >> code(s['base']) & 1
        assert all(P >> code([rp[k][x] for x in points(y)]) & 1 for y in s['pts'] for k in s['elts'])
        assert all(m >> k & 1 or not P >> code([rp[k][x] for x in s['base']]) & 1 for k in range(n))
for s in subs: checkSub(s)

def checkRep(r):
    s = subs[r['sub']]
    assert all(s['mask'] >> k & 1 for k in r['w'])
    assert s['mask'] & orbit(r['w'], bitsOf(r['w']), FUEL) == s['mask']
    assert bitsOf(r['odd']) == parMask(s['cls'], r['w'])
    assert all(pval(r['pcode'], y) == applyU(r['w'], y) for y in range(D))
    for u, c in r['gens']:
        assert all(x < n for x in u) and runBase(32, MFUEL, c, r['w']) == [conjU(u, k) for k in r['w']]
    if all(any(u == [k] for u, _ in r['gens']) for k in SIMPLE) and r['trans'] == [0]:
        return
    assert all(i < len(r['gens']) for c in r['elems'] for i in decode(8, 32, c))
    assert all(len(decode(8, 32, c)) == len(decode(8, 10 ** 6, c)) for c in r['elems'])
    assert increasing([elemKey(r, c) for c in r['elems']])
    assert all(x < n for c in r['trans'] for x in word(c))
    assert all(len(word(c)) == len(decode(64, 10 ** 6, c)) for c in r['trans'])
    assert increasing([key(r, s, word(c)) for c in r['trans']])
    assert N <= len(r['elems']) * len(r['trans'])
for r in reps: checkRep(r)
T = [[(j, enc(u, 64), ps, enc(wd, 32)) for j, u, ps, wd in row] for row in table]
for i, row in enumerate(T):
    assert len(row) == n
    for t, (j, uc, ps, c) in enumerate(row):
        u = word(uc); r = reps[j]
        assert all(x < n for x in u)
        assert runBase(32, MFUEL, c, reps[i]['w'] + [t]) == [conjU(u, k) for k in r['w']] + pairs(ps)
        assert all(p < n and subs[r['sub']]['mask'] >> conjU(list(reversed(u)), p) & 1 for p in ps)
canons = [key(r, subs[r['sub']], word(r['trans'][0])) for r in reps]
assert len(set(canons)) == len(canons) and any(r['w'] == [] for r in reps)
print('all checks pass')

# ------------------------------------------------------------------ write
def L(xs): return "[" + ", ".join(str(x) for x in xs) + "]"
def chunked(name, doc, xs, size, typ):
    out = []
    parts = [xs[i:i + size] for i in range(0, len(xs), size)] or [[]]
    for c, p in enumerate(parts):
        out.append(f"/-- A chunk of `{name}`. -/\ndef {name}c{c} : {typ} := {L(p)}")
    out.append(f"/-- {doc} -/\ndef {name} : {typ} :=\n  " + " ++ ".join(f"{name}c{c}" for c in range(len(parts))))
    return out

assert max(len(decode(32, 10 ** 6, c)) for r in reps for _, c in r['gens']) <= MFUEL
assert max(len(decode(32, 10 ** 6, e[3])) for row in T for e in row) <= MFUEL
hd = open(os.path.join(HERE, 'header_hurwitz.txt')).read()
PARTS = 4
sub_lits = []
for s_ in subs:
    sub_lits.append("  { mask := " + hex(s_['mask']) + ",\n    elts := " + L(s_['elts']) +
                    ",\n    cls := [" + ", ".join(f"({r0}, {hex(c)})" for r0, c in s_['cls']) + "]" +
                    ",\n    base := " + L(s_['base']) + ",\n    pts := " + L(s_['pts']) + " }")
cost = [len(r['trans']) + len(r['elems']) + 10 for r in reps]
tot = sum(cost); bounds = [0]; acc = 0
for i, c in enumerate(cost):
    acc += c
    if acc >= tot * len(bounds) / PARTS and len(bounds) < PARTS: bounds.append(i + 1)
bounds.append(len(reps))
for p in range(PARTS):
    out = []
    for i in range(bounds[p], bounds[p + 1]):
        r = reps[i]
        out += chunked(f"elems{i}", f"The stabilizer elements of the representative `{i}`.", r['elems'], 256, "List ℕ")
        out += chunked(f"trans{i}", f"The transversal of the representative `{i}`.", r['trans'], 256, "List ℕ")
        out.append(f"/-- The representative `{i}`. -/\ndef rep{i} : Hurwitz.OrbitCertificate.Rep where\n"
                   f"  w := {L(r['w'])}\n  sub := {r['sub']}\n  odd := {L(r['odd'])}\n"
                   f"  pcode := {hex(r['pcode'])}\n"
                   f"  gens := [" + ", ".join(f"({L(u)}, {c})" for u, c in r['gens']) + "]\n"
                   f"  elems := elems{i}\n  trans := trans{i}")
    open(os.path.join(OUTDIR, f'HurwitzData{p}.lean'), 'w').write(
        hd.replace('%TITLE%', f'representatives {bounds[p]}–{bounds[p + 1] - 1}') + "\n\n".join(out) + "\n\nend CoxeterMatrix.E₆\n")
out = [f"/-- The subgroup `{j}`. -/\ndef sub{j} : Hurwitz.OrbitCertificate.Sub :=\n" + lit
       for j, lit in enumerate(sub_lits)]
out.append("/-- The subgroups generated by the representatives. -/\n"
           "def subs : List Hurwitz.OrbitCertificate.Sub := [\n  " +
           ",\n  ".join(f"sub{j}" for j in range(len(sub_lits))) + "]")
out.append("/-- The representatives. -/\ndef reps : List Hurwitz.OrbitCertificate.Rep := [\n  " +
           ",\n  ".join(f"rep{i}" for i in range(len(reps))) + "]")
imports = "".join(f"public import MathlibStaging.GroupTheory.Coxeter.E6.HurwitzData{p}\n" for p in range(PARTS))
open(os.path.join(OUTDIR, 'HurwitzData.lean'), 'w').write(
    hd.replace('%TITLE%', 'subgroups and the list of representatives')
      .replace('public import MathlibStaging.GroupTheory.Hurwitz.OrbitCertificate\n',
               'public import MathlibStaging.GroupTheory.Hurwitz.OrbitCertificate\n' + imports)
    + "\n\n".join(out) + "\n\nend CoxeterMatrix.E₆\n")
out = []
for i, row in enumerate(T):
    out.append(f"/-- The row `{i}` of the table. -/\ndef row{i} : List (ℕ × ℕ × List ℕ × ℕ) := [\n  " +
               ",\n  ".join(f"({j}, {uc}, {L(ps)}, {c})" for j, uc, ps, c in row) + "]")
out.append("/-- The table. -/\ndef table : List (List (ℕ × ℕ × List ℕ × ℕ)) := [\n  " +
           ",\n  ".join(f"row{i}" for i in range(len(T))) + "]")
open(os.path.join(OUTDIR, 'TableData.lean'), 'w').write(
    hd.replace('%TITLE%', 'table').replace('public import MathlibStaging.GroupTheory.Hurwitz.OrbitCertificate\n', '')
    + "\n\n".join(out) + "\n\nend CoxeterMatrix.E₆\n")
print('written', bounds)
