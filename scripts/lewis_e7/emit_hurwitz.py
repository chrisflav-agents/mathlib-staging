"""Writes the data files of the certificate for Lewis's conjecture in type E₇
(`MathlibStaging/GroupTheory/Coxeter/E7/HurwitzData*.lean`, `.../E7/TableData*.lean`,
`.../E7/RootData.lean`) and the files of kernel checks (`.../E7/Reps*.lean`, `.../E7/Rows*.lean`)
from `cert.pkl` (written by `certificate.py`), after simulating the checks of
`Hurwitz.ChainCertificate` and `Hurwitz.OrbitCertificate` exactly as the Lean definitions compute
them. Usage: `python3 emit_hurwitz.py [REPS_PARTS ROWS_PARTS]`."""
import os, sys, pickle
sys.set_int_max_str_digits(0)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from model import *
import leancert as LC

HERE = os.path.dirname(os.path.abspath(__file__))
OUTDIR = os.path.join(HERE, '..', '..', 'MathlibStaging', 'GroupTheory', 'Coxeter', 'E7')
C = pickle.load(open(os.path.join(HERE, 'cert.pkl'), 'rb'))
subs, reps, table = C['subs'], C['reps'], C['table']
FUEL, MFUEL, BASE = C['fuel'], C['mfuel'], C['beta']
D, WD, N, n = NR, 7, ORDER, NP
SIMPLE = list(range(RANK)); SROOTS = list(range(RANK))
DFUEL = 64
rp = [[REFL[k][i] for i in range(D)] for k in range(n)]

def enc(word, base):
    c = 0
    for m in reversed(word):
        assert 0 <= m < base - 1
        c = c * base + (m + 1)
    return c
decode = LC.decode

# ------------------------------------------------------------------ the Lean functions
def conjU(u, k):
    for x in reversed(u): k = CJ[x][k]
    return k
def applyU(u, y):
    for x in reversed(u): y = rp[x][y]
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
def parMask(cls, w):
    m = 0
    for r, c in reversed(cls):
        if sum(1 for k in w if c >> k & 1) % 2 == 1: m |= c
    return m
def word(c): return decode(64, 8, c)
def move(m, l):
    i = m // 2
    if i + 1 >= len(l): return l
    a, b = l[i], l[i + 1]
    if m % 2 == 0: return l[:i] + [CJ[a][b], a] + l[i + 2:]
    return l[:i] + [b, CJ[b][a]] + l[i + 2:]
def runBase(b, f, c, l):
    while f > 0 and c != 0:
        l = move(c % b - 1, l); c //= b; f -= 1
    return l
def pairs(ps): return [y for p in ps for y in (p, p)]
def orbit(gens, start, fuel):
    cur = start
    for _ in range(fuel):
        cur |= bitsOf(CJ[s][k] for k in range(n) if cur >> k & 1 for s in gens)
    return cur
def increasing(l): return all(a < b for a, b in zip(l, l[1:]))

# ------------------------------------------------------------------ convert and check
for s in subs:
    s['elts'] = s.pop('hl'); s['base'] = s.pop('gamma'); s['pts'] = s.pop('Y')
for r in reps:
    r['odd'] = r.pop('ol')
    r['gens'] = [(u, enc(p, 32)) for u, p in r['gens']]
print('fuel', FUEL)

def checkSub(s):
    m = s['mask']; P = bitsOf(s['pts']); Ps = set(s['pts'])
    def memPts(y): return (P >> y & 1) if len(s['base']) <= 2 or s['gens'] else (y in Ps)
    pgens = s['gens'] if s['gens'] else s['elts']
    if s['gens']:
        assert all(m >> g & 1 for g in s['gens'])
        assert m & orbit(s['gens'], bitsOf(s['gens']), FUEL) == m
    assert m < 2 ** n and bitsOf(s['elts']) == m
    assert all(sum(1 for r0, c in s['cls'] if c >> k & 1) == 1 for k in s['elts'])
    for r0, c in s['cls']:
        assert c & m == c and c >> r0 & 1
        assert all(c >> CJ[t][k] & 1 for t in s['elts'] for k in range(n) if c >> k & 1)
        assert c & orbit(s['elts'], 1 << r0, FUEL) == c
    if m != 2 ** n - 1:
        L = len(s['base'])
        def points(y): return [(y // D ** i) % D for i in range(L)]
        assert all(b < D for b in s['base']) and memPts(code(s['base']))
        assert all(memPts(code([rp[k][x] for x in points(y)])) for y in s['pts'] for k in pgens)
        assert all(m >> k & 1 or not memPts(code([rp[k][x] for x in s['base']])) for k in range(n))
for s in subs: checkSub(s)

def checkRep(r):
    s = subs[r['sub']]
    assert all(s['mask'] >> k & 1 for k in r['w'])
    assert s['mask'] & orbit(r['w'], bitsOf(r['w']), FUEL) == s['mask']
    assert bitsOf(r['odd']) == parMask(s['cls'], r['w'])
    assert all(pval(r['pcode'], y) == applyU(r['w'], y) for y in range(D))
    for u, c in r['gens']:
        assert all(x < n for x in u) and runBase(32, MFUEL, c, r['w']) == [conjU(u, k) for k in r['w']]
    p = bytes(pval(r['pcode'], y) for y in range(D)) + TAIL
    Cx = LC.Ctx(s['mask'], bitsOf(r['odd']), p)
    ch = r['chain']
    assert ch['fp'] == Cx.fp
    if all(any(u == [k] for u, _ in r['gens']) for k in SIMPLE):
        return
    ord_, levels = ch['ord'], ch['levels']
    assert all(b < D for b in ord_) and len(levels) <= len(ord_)
    for i, lev in enumerate(levels):
        fixed = ord_[:i]; b = ord_[i]
        pi = [(x, x) for x in fixed]
        cl = Cx.cands(pi, b)
        assert len(cl) == len(lev)
        for z, (c, hs) in zip(cl, lev):
            if not hs:
                idx = decode(64, 32, c)
                assert all(x < len(r['gens']) for x in idx)
                u = [x for gi in idx for x in r['gens'][gi][0]]
                assert all(x < n for x in u)
                assert all(applyU(u, x) == x for x in fixed) and applyU(u, b) == z
            else:
                assert LC.run_dead(Cx, DFUEL, pi + [(b, z)], ord_[i + 1:], hs) == []
    pi = [(x, x) for x in ord_[:len(levels)]]
    assert all(Cx.cmask(pi, s_) == 1 << s_ for s_ in SROOTS)
for r in reps: checkRep(r)
CHUNK = 64
def chunks(wd): return [enc(wd[i:i + CHUNK], 32) for i in range(0, len(wd), CHUNK)]
MFUEL = max([CHUNK] + [len(decode(32, 10 ** 7, c)) for r in reps for _, c in r['gens']])
T = [[(j, enc(u, 64), ps, chunks(wd)) for j, u, ps, wd in row] for row in table]
for i, row in enumerate(T):
    assert len(row) == n
    for t, (j, uc, ps, c) in enumerate(row):
        u = word(uc); r = reps[j]
        assert all(x < n for x in u)
        l = reps[i]['w'] + [t]
        for c_ in c: l = runBase(32, MFUEL, c_, l)
        assert l == [conjU(u, k) for k in r['w']] + pairs(ps)
        assert all(x < 64 for x in reps[i]['w'] + [t]) and all(x < 64 for x in l)
        assert all(p < n and subs[r['sub']]['mask'] >> conjU(list(reversed(u)), p) & 1 for p in ps)
# the global checks
VAL = LC.VAL; RM = LC.RM
assert all(VAL[rp[s_][z]][rp[s_][y]] == VAL[z][y] for s_ in SIMPLE for y in range(D) for z in range(D))
assert all(RM[v][y] >> z & 1 == (VAL[z][y] == v) for y in range(D) for v in range(5) for z in range(D))
assert all(rp[s_][z] % n == CJ[s_][z % n] for z in range(D) for s_ in SIMPLE)
assert all(s_ < D and e % n == s_ for s_, e in zip(SIMPLE, SROOTS))
rw = [enc(u, 64) for u in C['rwords']]
assert all(all(x < n for x in word(c)) and applyU(word(c), SROOTS[0]) == y for y, c in enumerate(rw))
assert increasing([r['chain']['fp'] for r in reps]) and any(r['w'] == [] for r in reps)
print('all checks pass, mfuel', MFUEL)

# ------------------------------------------------------------------ write
def L(xs): return "[" + ", ".join(str(x) for x in xs) + "]"
def table_hex(vals, width):
    c = 0
    for v in reversed(vals):
        assert 0 <= v < 2 ** width
        c = (c << width) | v
    return hex(c)
hd = open(os.path.join(HERE, 'header_hurwitz.txt')).read()
def write(name, title, body, imports=''):
    txt = hd.replace('%TITLE%', title)
    if imports:
        txt = txt.replace('public import MathlibStaging.GroupTheory.Hurwitz.ChainCertificate\n',
                          'public import MathlibStaging.GroupTheory.Hurwitz.ChainCertificate\n' + imports)
    open(os.path.join(OUTDIR, name), 'w').write(txt + "\n\n".join(body) + "\n\nend CoxeterMatrix.E₇\n")

def rep_cost(r):
    c = 1 + sum(len(decode(32, 10 ** 7, g[1])) for g in r['gens']) / 500
    c += sum(len(lev) for lev in r['chain']['levels']) / 10
    return c

if __name__ == '__main__':
    PARTS = 8
    # representatives and chains
    cost = [rep_cost(r) for r in reps]
    tot = sum(cost); bounds = [0]; acc = 0
    for i, c in enumerate(cost):
        acc += c
        if acc >= tot * len(bounds) / PARTS and len(bounds) < PARTS: bounds.append(i + 1)
    bounds.append(len(reps))
    for p in range(PARTS):
        out = []
        for i in range(bounds[p], bounds[p + 1]):
            r = reps[i]; ch = r['chain']
            out.append(f"/-- The representative `{i}`. -/\ndef rep{i} : Hurwitz.OrbitCertificate.Rep where\n"
                       f"  w := {L(r['w'])}\n  sub := {r['sub']}\n  odd := {L(r['odd'])}\n"
                       f"  pcode := {hex(r['pcode'])}\n"
                       f"  gens := [" + ", ".join(f"({L(u)}, {c})" for u, c in r['gens']) + "]\n"
                       f"  elems := []\n  trans := []")
            lv = "[" + ", ".join("[" + ", ".join(f"({c}, {L(hs)})" for c, hs in lev) + "]"
                                 for lev in ch['levels']) + "]"
            out.append(f"/-- The chain of the representative `{i}`. -/\n"
                       f"def chain{i} : Hurwitz.ChainCertificate.Chain where\n"
                       f"  ord := {L(ch['ord'])}\n  levels := {lv}\n  fp := {ch['fp']}")
        write(f'HurwitzData{p}.lean', f'representatives {bounds[p]}–{bounds[p + 1] - 1}', out)
    out = []
    for j, s_ in enumerate(subs):
        out.append(f"/-- The subgroup `{j}`. -/\ndef sub{j} : Hurwitz.OrbitCertificate.Sub :=\n"
                   "  { mask := " + hex(s_['mask']) + ",\n    elts := " + L(s_['elts']) +
                   ",\n    cls := [" + ", ".join(f"({r0}, {hex(c)})" for r0, c in s_['cls']) + "]" +
                   ",\n    base := " + L(s_['base']) + ",\n    pts := " + L(s_['pts']) +
                   (",\n    gens := " + L(s_['gens']) if s_['gens'] else "") + " }")
    out.append("/-- The subgroups generated by the representatives. -/\n"
               "def subs : List Hurwitz.OrbitCertificate.Sub := [\n  " +
               ",\n  ".join(f"sub{j}" for j in range(len(subs))) + "]")
    out.append("/-- The representatives. -/\ndef reps : List Hurwitz.OrbitCertificate.Rep := [\n  " +
               ",\n  ".join(f"rep{i}" for i in range(len(reps))) + "]")
    out.append("/-- The chains of the representatives. -/\n"
               "def chains : List Hurwitz.ChainCertificate.Chain := [\n  " +
               ",\n  ".join(f"chain{i}" for i in range(len(reps))) + "]")
    imports = "".join(f"public import MathlibStaging.GroupTheory.Coxeter.E7.HurwitzData{p}\n"
                      for p in range(PARTS))
    write('HurwitzData.lean', 'subgroups, representatives and chains', out, imports)
    # the table, in parts of about equal numbers of moves
    TP = int(sys.argv[2]) if len(sys.argv) > 2 else 24
    mv = [sum(len(table[i][t][3]) + 20 for t in range(n)) for i in range(len(T))]
    tot = sum(mv); tb = [0]; acc = 0
    for i, c in enumerate(mv):
        acc += c
        if acc >= tot * len(tb) / TP and len(tb) < TP: tb.append(i + 1)
    tb.append(len(T))
    for p in range(TP):
        out = []
        for i in range(tb[p], tb[p + 1]):
            out.append(f"/-- The row `{i}` of the table. -/\n"
                       f"def row{i} : List (ℕ × ℕ × List ℕ × List ℕ) := [\n  " +
                       ",\n  ".join(f"({j}, {uc}, {L(ps)}, {L(c)})" for j, uc, ps, c in T[i]) + "]")
        write(f'TableData{p}.lean', f'table, rows {tb[p]}–{tb[p + 1] - 1}', out)
    out = ["/-- The table. -/\ndef table : List (List (ℕ × ℕ × List ℕ × List ℕ)) := [\n  " +
           ",\n  ".join(f"row{i}" for i in range(len(T))) + "]"]
    imports = "".join(f"public import MathlibStaging.GroupTheory.Coxeter.E7.TableData{p}\n" for p in range(TP))
    write('TableData.lean', 'table', out, imports)
    # the root data
    out = [f"/-- The inner products of the roots plus `2`: entry `{D} * z + y`, with `3` bits per "
           "entry, is `⟨z, y⟩ + 2`. -/\n"
           f"def valTab : ℕ := {table_hex([VAL[z][y] for z in range(D) for y in range(D)], 3)}",
           f"/-- The masks of the roots with a given inner product: entry `5 * y + v`, with `{D}` bits "
           "per entry, is the mask of the roots `z` with `⟨z, y⟩ + 2 = v`. -/\n"
           f"def rmTab : ℕ := {table_hex([RM[v][y] for y in range(D) for v in range(5)], D)}",
           "/-- Words in the reflections (base `64`) taking the root `0` to each root. -/\n"
           f"def rwords : List ℕ := {L(rw)}",
           "/-- The number of iterations for the conjugacy orbits of the certificate. -/\n"
           f"def orbitFuel : ℕ := {FUEL}",
           "/-- The maximal number of moves of a braid word of the certificate. -/\n"
           f"def moveFuel : ℕ := {MFUEL}"]
    write('RootData.lean', 'inner products of the roots', out)
    pickle.dump(dict(bounds=bounds, tb=tb, fuel=FUEL, mfuel=MFUEL, nreps=len(reps),
                     rowmoves=mv), open('emit.pkl', 'wb'))
    print('written', bounds, tb)
