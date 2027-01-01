"""Writes `BasicData.lean` and `HurwitzData.lean`, identical to
`MathlibStaging/GroupTheory/Coxeter/F4/BasicData.lean` and `.../F4/HurwitzData.lean`, from the
results of `words.py`, `reps.py`, `table.py`/`compose.py`, `stab.py` and `joins.py`. The checks
of the Lean files are simulated first."""
import os, sys, glob
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
from model import S

HERE = os.path.dirname(os.path.abspath(__file__))
sys.set_int_max_str_digits(0)
def load(name): return pickle.load(open(os.path.join(HERE, name), 'rb'))

W = load('words.pkl'); words, smul, certs = W['words'], W['smul'], W['certs']
reps, orbit_of = load('reps.pkl')
table = {}
for f in sorted(glob.glob(os.path.join(HERE, 'table_*_*.pkl'))): table.update(pickle.load(open(f, 'rb')))
stab = load('stab_0_325.pkl')
joins = load('joins.pkl')
R = len(reps)
assert sorted(table) == list(range(R)) and sorted(stab) == list(range(R))

def L(xs): return "[" + ", ".join(str(x) for x in xs) + "]"
def enc(p, base):
    c = 0
    for m in reversed(p):
        assert 0 <= m < base - 1
        c = c * base + (m + 1)
    return c

# ---------------------------------------------------------------- the finite model
def mulIdx(e, f):
    for g in words[f]: e = smul[e][g]
    return e
assert all(words[idx[G[e]]] == words[e] for e in range(NG))
codes = [G[e] for e in range(NG)]
rc = []
for k in range(n):
    rc.append(next((x, i) for x in range(NG) for i in range(4) if mulIdx(refl[k], x) == smul[x][i]))
smT = 0
for e in range(NG):
    for g in range(4): smT |= smul[e][g] << (11 * (4 * e + g))

out = []
for i in range(4):
    out.append(f"/-- The permutation of the short roots given by the simple reflection `{i}`. -/\n"
               f"def gen{i}Fun : Fin 24 → Fin 24 := ![{', '.join(str(x) for x in S[i])}]")
CH = 96
nch = (NG + CH - 1) // CH
for c in range(nch):
    out.append(f"/-- A chunk of `words`. -/\ndef words{c} : List (List ℕ) := [\n  " +
               ",\n  ".join(L(w) for w in words[c * CH:(c + 1) * CH]) + "]")
out.append("/-- Normal words of the 1152 elements (shortest words, in breadth-first order). -/\n"
           "def words : List (List ℕ) :=\n  " + " ++ ".join(f"words{c}" for c in range(nch)))
out.append("/-- The table of right multiplication by the simple reflections: entry `4 * e + i`, with "
           "`11` bits per entry, is the index of the product of the element `e` and the simple "
           f"reflection `i`. -/\ndef smulTab : ℕ := {smT}")
ops = ["[" + ", ".join(f"({p}, {i}, {j})" for p, i, j in certs[(e, g)]) + "]"
       for e in range(NG) for g in range(4)]
CC = 384
ncc = (len(ops) + CC - 1) // CC
for c in range(ncc):
    out.append(f"/-- A chunk of `certs`. -/\ndef certs{c} : List (List (ℕ × ℕ × ℕ)) := [\n  " +
               ",\n  ".join(ops[c * CC:(c + 1) * CC]) + "]")
out.append("/-- For every element `e` and simple reflection `i`, at index `4 * e + i`, a list of "
           "rewriting steps taking `words[e] ++ [i]` to `words[smul e i]`. -/\n"
           "def certs : List (List (ℕ × ℕ × ℕ)) :=\n  " + " ++ ".join(f"certs{c}" for c in range(ncc)))
for c in range(nch):
    out.append(f"/-- A chunk of `codes`. -/\ndef codes{c} : List (List ℕ) := [\n  " +
               ",\n  ".join(L(x) for x in codes[c * CH:(c + 1) * CH]) + "]")
out.append("/-- The permutations of the short roots given by the elements, as lists of values. -/\n"
           "def codes : List (List ℕ) :=\n  " + " ++ ".join(f"codes{c}" for c in range(nch)))
out.append("/-- The permutations of the simple reflections, as lists of values. -/\n"
           f"def genCodes : List (List ℕ) := [{', '.join(L(S[i]) for i in range(4))}]")
def codeKey(c):
    k = 0
    for x in reversed(c): k = x + 24 * k
    return k
order = sorted(range(NG), key=lambda e: codeKey(codes[e]))
assert len(set(codeKey(c) for c in codes)) == NG
OC = 384
for c in range(NG // OC):
    out.append(f"/-- A chunk of `codeOrder`. -/\ndef codeOrder{c} : List ℕ := {L(order[c * OC:(c + 1) * OC])}")
out.append("/-- The indices of the elements, ordered by the keys of their codes (see "
           "`CoxeterMatrix.FiniteModel.checkOrder`). -/\n"
           "def codeOrder : List ℕ :=\n  " + " ++ ".join(f"codeOrder{c}" for c in range(NG // OC)))
out.append(f"/-- The indices of the 24 reflections. -/\ndef reflIdx : List ℕ := {L(refl)}")
out.append("/-- For each reflection `t`, an element `x` and a simple reflection `i` with "
           "`t * x = x * i`. -/\n"
           f"def reflConj : List (ℕ × ℕ) := [{', '.join(f'({x}, {i})' for x, i in rc)}]")
BASIC_HEADER = open(os.path.join(HERE, 'header_basic.txt')).read()
open(os.path.join(HERE, 'BasicData.lean'), 'w').write(
    BASIC_HEADER + "\n\n".join(out) + "\n\nend CoxeterMatrix.F₄\n")

# ---------------------------------------------------------------- the Hurwitz certificate
sublist = []; subindex = {}
def getsub(rm):
    if rm not in subindex:
        d = subdata(rm)
        els = sum(1 << e for e in d['els'])
        cls = [(min(k for k in range(n) if c >> k & 1), c) for c in d['classes']]
        subindex[rm] = len(sublist); sublist.append((rm, els, cls))
    return subindex[rm]
def tmask(t):
    m = 0
    for k in t: m |= 1 << k
    return conjclose(m)
repj = [getsub(tmask(w)) for w in reps]
print('subgroups', len(sublist))

def cstep(gens, cur):
    new = cur
    for k in range(n):
        if cur >> k & 1:
            for s in gens: new |= 1 << conj[s][k]
    return new
def depth(gens, start):
    d = 0; cur = start
    while True:
        nx = cstep(gens, cur)
        if nx == cur: return d
        cur = nx; d += 1
fuel = 0
for w in reps:
    b = 0
    for k in w: b |= 1 << k
    fuel = max(fuel, depth(w, b))
for rm, els, cls in sublist:
    gens = [k for k in range(n) if rm >> k & 1]
    for r, c in cls: fuel = max(fuel, depth(gens, 1 << r))
print('fuel', fuel)

def prodIdx(w, e=0):
    for k in w: e = rmul[e][k]
    return e
def parMask(cls, w):
    acc = 0
    for r, c in cls:
        if sum(1 for k in w if c >> k & 1) % 2 == 1: acc |= c
    return acc
def keyOf(w, m, pi, e):
    return prodIdx(conjt(e, w)) + NG * (cjm(e, m) + 2 ** n * cjm(e, pi))
canon = []; sfuel = 0; trans = []
stabrows = []
for i, w in enumerate(reps):
    rm, els, cls = sublist[repj[i]]
    pi = parMask(cls, w)
    ks = [keyOf(w, rm, pi, e) for e in range(NG)]
    c = min(ks); canon.append((c, ks.index(c)))
    gens = [u for u, _ in stab[i][0]]
    # a transversal: the first element with each key, starting with 0
    seen = {}; A = []
    for e in range(NG):
        if ks[e] not in seen: seen[ks[e]] = e; A.append(e)
    assert A[0] == 0
    trans.append(A)
    # the breadth-first search of `cover`
    mask = 0
    for a in A: mask |= 1 << a
    front = list(A); it = 0
    while front:
        nf = []
        for e in front:
            for u in gens:
                f = prod(u, e)
                if not mask >> f & 1: mask |= 1 << f; nf.append(f)
        front = nf
        if front: it += 1
    it += 1
    assert mask == 2 ** NG - 1
    sfuel = max(sfuel, it)
    for a in A[1:]: assert ks[a] != ks[0]
    for u, p in stab[i][0]:
        cu = [x for x in w]
        def conjU(u, k):
            for x in reversed(u): k = conj[x][k]
            return k
        assert run(tuple(w), p) == tuple(conjU(u, k) for k in w)
    stabrows.append(stab[i][0])
print('sfuel', sfuel)
# the canonical keys: equal only for joined representatives
joined = set((a, b) for a, b, *_ in joins) | set((b, a) for a, b, *_ in joins)
for a in range(R):
    for b in range(a + 1, R):
        if canon[a][0] == canon[b][0]: assert (a, b) in joined, (a, b)
# the table
for i in range(R):
    for t in range(n):
        i2, g, ps, p = table[i][t]
        assert run(reps[i] + (t,), p) == conjt(g, reps[i2]) + tuple(x for r in ps for x in (r, r))
        m2 = cjm(g, sublist[repj[i2]][0])
        assert all(m2 >> r & 1 for r in ps)
for a, b, g, xs, ys, p in joins:
    u = reps[a]; v = conjt(g, reps[b])
    assert run(u + tuple(x for r in xs for x in (r, r)), p) == v + tuple(x for r in ys for x in (r, r))
    for r, c in sublist[repj[a]][2]:
        cu = sum(1 for k in u if c >> k & 1); cv = sum(1 for k in v if c >> k & 1)
        cx = sum(1 for k in xs if c >> k & 1); cy = sum(1 for k in ys if c >> k & 1)
        assert cu + 2 * cx == max(cu, cv) and cv + 2 * cy == max(cu, cv)
assert max(len(e[3]) for r in table.values() for e in r) <= 256

rmT = 0
for e in range(NG):
    for k in range(n): rmT |= rmul[e][k] << (11 * (n * e + k))
cjT = 0
for a in range(n):
    for b in range(n): cjT |= conj[a][b] << (5 * (n * a + b))
cjET = 0
for e in range(NG):
    for k in range(n): cjET |= cjE[e][k] << (5 * (n * e + k))
out = []
out.append("/-- The table of right multiplication by the reflections: entry `24 * e + k`, with `11` "
           "bits per entry, is the index of the product of the element `e` and the `k`-th "
           f"reflection. -/\ndef rmTab : ℕ := {rmT}")
out.append("/-- The conjugation table of the reflections: entry `24 * a + b`, with `5` bits per "
           f"entry, is the index of `t_a * t_b * t_a⁻¹`. -/\ndef cjTab : ℕ := {cjT}")
out.append("/-- The conjugation of the reflections by the elements: entry `24 * e + k`, with `5` bits "
           "per entry, is the index of `g_e * t_k * g_e⁻¹`. -/\n"
           f"def cjETab : ℕ := {cjET}")
out.append(f"/-- The {len(sublist)} reflection subgroups generated by the representatives: the mask "
           "of their reflections, the mask of their elements and their conjugacy classes of "
           "reflections (a representative and a mask). -/\n"
           "def subs : List (ℕ × ℕ × List (ℕ × ℕ)) := [\n  " +
           ",\n  ".join(f"({rm}, {els}, [{', '.join(f'({r}, {c})' for r, c in cls)}])"
                        for rm, els, cls in sublist) + "]")
RC = 100
rch = (R + RC - 1) // RC
replines = [f"({L(w)}, {j})" for w, j in zip(reps, repj)]
for c in range(rch):
    out.append(f"/-- A chunk of `reps`. -/\ndef reps{c} : List (List ℕ × ℕ) := [\n  " +
               ",\n  ".join(replines[c * RC:(c + 1) * RC]) + "]")
out.append(f"/-- The {R} representatives, with the index of the subgroup they generate. -/\n"
           "def reps : List (List ℕ × ℕ) :=\n  " + " ++ ".join(f"reps{c}" for c in range(rch)))
rows = ["[" + ", ".join(f"({i2}, {g}, {L(ps)}, {enc(p, 32)})" for i2, g, ps, p in table[i]) + "]"
        for i in range(R)]
CT = 25
tch = (R + CT - 1) // CT
for c in range(tch):
    out.append(f"/-- A chunk of `table`. -/\ndef table{c} : List (List (ℕ × ℕ × List ℕ × ℕ)) := [\n  " +
               ",\n  ".join(rows[c * CT:(c + 1) * CT]) + "]")
out.append("/-- For every representative `w` and reflection `t`: the target representative, the "
           "conjugator, the pairs and the braid word (base `32`). -/\n"
           "def table : List (List (ℕ × ℕ × List ℕ × ℕ)) :=\n  " + " ++ ".join(f"table{c}" for c in range(tch)))
trows = [L(trans[i]) for i in range(R)]
for c in range(tch):
    out.append(f"/-- A chunk of `trans`. -/\ndef trans{c} : List (List ℕ) := [\n  " +
               ",\n  ".join(trows[c * CT:(c + 1) * CT]) + "]")
out.append("/-- For every representative: a transversal of the stabilizer of its invariants. -/\n"
           "def trans : List (List ℕ) :=\n  " + " ++ ".join(f"trans{c}" for c in range(tch)))
srows = ["[" + ", ".join(f"({L(u)}, {enc(p, 32)})" for u, p in stabrows[i]) + "]" for i in range(R)]
for c in range(tch):
    out.append(f"/-- A chunk of `stab`. -/\ndef stab{c} : List (List (List ℕ × ℕ)) := [\n  " +
               ",\n  ".join(srows[c * CT:(c + 1) * CT]) + "]")
out.append("/-- For every representative: words in the reflections whose products generate the "
           "stabilizer of its invariants, with braid words (base `32`). -/\n"
           "def stab : List (List (List ℕ × ℕ)) :=\n  " + " ++ ".join(f"stab{c}" for c in range(tch)))
canlines = [f"({c}, {e})" for c, e in canon]
for c in range(rch):
    out.append(f"/-- A chunk of `canon`. -/\ndef canon{c} : List (ℕ × ℕ) := [\n  " +
               ",\n  ".join(canlines[c * RC:(c + 1) * RC]) + "]")
out.append("/-- The canonical keys of the representatives, with an element realising them. -/\n"
           "def canon : List (ℕ × ℕ) :=\n  " + " ++ ".join(f"canon{c}" for c in range(rch)))
out.append("/-- The joins of representatives with the same canonical key. -/\n"
           "def joins : List (ℕ × ℕ × ℕ × List ℕ × List ℕ × ℕ) := [" +
           ", ".join(f"({a}, {b}, {g}, {L(xs)}, {L(ys)}, {enc(p, 32)})" for a, b, g, xs, ys, p in joins) + "]")
HURWITZ_HEADER = open(os.path.join(HERE, 'header_hurwitz.txt')).read()
open(os.path.join(HERE, 'HurwitzData.lean'), 'w').write(
    HURWITZ_HEADER + "\n\n".join(out) + "\n\nend CoxeterMatrix.F₄.HurwitzData\n")
print('fuel', fuel, 'sfuel', sfuel, 'subs', len(sublist))
