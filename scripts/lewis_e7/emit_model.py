"""Writes `MathlibStaging/GroupTheory/Coxeter/E7/ModelData.lean` from `cosets.py` (the nested
coset model): the permutations of the roots given by the simple reflections, for each level of
the chain of parabolic subgroups the coset representatives with their certificates, the
permutations of the roots and the conjugation table of the 63 reflections, and the reflections
as a tree of conjugates of simple reflections. The checks of the Lean files are simulated
first."""
import os, sys, pickle
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from model import *
from cosets import apply_op

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, '..', '..', 'MathlibStaging', 'GroupTheory', 'Coxeter', 'E7',
                   'ModelData.lean')
C = pickle.load(open(os.path.join(HERE, 'cosets.pkl'), 'rb'))
levels = C['levels']
xw, ik, par = C['xw'], C['ik'], C['par']
D = NR; n = NP
SIMPLE = list(range(RANK))
BASE = (0, 1, 2, 4)

def L(xs): return "[" + ", ".join(str(x) for x in xs) + "]"
def ops(o): return "[" + ", ".join(f"({p}, {i}, {j})" for p, i, j in o) + "]"
def table(vals, width):
    c = 0
    for v in reversed(vals):
        assert 0 <= v < 2 ** width
        c = (c << width) | v
    return hex(c)

gv = [[S[j][x] for x in range(D)] for j in range(RANK)]
rp = [[REFL[k][i] for i in range(D)] for k in range(n)]

# simulate the checks
def run(o, w):
    for op in o: w = apply_op(op, w)
    return w
def applyInv(w, y):
    for j in w: y = gv[j][y]
    return y
Lg = list(range(RANK))
for lv in levels:
    assert list(lv['L']) == Lg
    assert all(k in Lg for k in lv['pl']) and lv['cw'][0] == () and lv['nc'] == len(lv['cw'])
    assert all(k in Lg for w in lv['cw'] for k in w)
    assert all(gv[k][lv['x0']] == lv['x0'] for k in lv['pl'])
    labels = [applyInv(w, lv['x0']) for w in lv['cw']]
    assert len(set(labels)) == len(labels)
    for c in range(lv['nc']):
        for j in Lg:
            k, c2 = lv['ctab'][(c, j)]
            assert c2 < lv['nc'] and (k == 0 or k - 1 in lv['pl'])
            assert run(lv['ccerts'][(c, j)], lv['cw'][c] + (j,)) == \
                ((k - 1,) if k else ()) + lv['cw'][c2]
    Lg = list(lv['pl'])
assert Lg == []
for k in range(n):
    if not xw[k]:
        assert rp[k] == gv[ik[k]]
    else:
        j, k2 = par[k]
        assert xw[k] == (j,) + xw[k2] and ik[k] == ik[k2]
        assert all(rp[k][y] == gv[j][rp[k2][gv[j][y]]] for y in range(D))
def sig(k): return sum(rp[k][b] * D ** i for i, b in enumerate(BASE))
assert len(set(sig(k) for k in range(n))) == n
for a in range(n):
    for b in range(n):
        assert sig(CJ[a][b]) == sum(rp[a][rp[b][rp[a][x]]] * D ** i for i, x in enumerate(BASE))

if __name__ == '__main__':
    out = []
    out.append(f"/-- The permutations of the roots given by the simple reflections: entry "
               f"`{D} * j + x`, with `7` bits per entry, is the image of the root `x` under the "
               "simple reflection `j`. -/\n"
               f"def gvTab : ℕ := {table([gv[j][x] for j in range(RANK) for x in range(D)], 7)}")
    for i, lv in enumerate(levels):
        nc = lv['nc']
        out.append(f"/-- Words of the minimal representatives of the {nc} cosets of the level "
                   f"`{i}`. -/\ndef cw{i} : List (List ℕ) := [\n  " +
                   ",\n  ".join(L(w) for w in lv['cw']) + "]")
        out.append(f"/-- The table of the cosets of the level `{i}`: entry `{RANK} * c + j`, with "
                   "`10` bits per entry, is `128 * k + c'`: `cw c * s j` is `cw c'` (if `k = 0`) "
                   "or `s (k - 1) * cw c'`. -/\n"
                   f"def ctabTab{i} : ℕ := " +
                   table([lv['ctab'][(c, j)][0] * 128 + lv['ctab'][(c, j)][1]
                          if (c, j) in lv['ctab'] else 0
                          for c in range(nc) for j in range(RANK)], 10))
        out.append(f"/-- Rewriting certificates of the level `{i}`: entry `j` of entry `c` turns "
                   f"`cw c ++ [j]` into the word given by `ctabTab{i}`. -/\n"
                   f"def ccerts{i} : List (List (List (ℕ × ℕ × ℕ))) := [\n  " +
                   ",\n  ".join("[" + ", ".join(ops(lv['ccerts'].get((c, j), []))
                                                for j in range(RANK)) + "]"
                                for c in range(nc)) + "]")
    out.append(f"/-- The permutations of the roots given by the reflections: entry `{D} * k + i`, "
               "with `7` bits per entry, is the image of the root `i` under the reflection "
               "`k`. -/\n"
               f"def rpTab : ℕ := {table([rp[k][i] for k in range(n) for i in range(D)], 7)}")
    out.append(f"/-- The conjugation of reflections: entry `{n} * a + b`, with `6` bits per "
               "entry, is the index of `t a * t b * t a`. -/\n"
               f"def cjTab : ℕ := {table([CJ[a][b] for a in range(n) for b in range(n)], 6)}")
    out.append("/-- The reflection `k` is `x * s i * x⁻¹` for the word `x = reflWords[k]` and "
               "`i = reflSimple[k]`. -/\ndef reflWords : List (List ℕ) := [\n  " +
               ",\n  ".join(L(xw[k]) for k in range(n)) + "]")
    out.append("/-- See `reflWords`. -/\ndef reflSimple : List ℕ := " + L(ik[k] for k in range(n)))
    out.append("/-- The reflection `k` is `s j * t k' * s j` for `reflWords[k] = j :: "
               "reflWords[k']` and `k' = reflParent[k]` (`0` for the simple reflections). -/\n"
               "def reflParent : List ℕ := " +
               L(0 if par[k] is None else par[k][1] for k in range(n)))
    out.append("/-- The indices of the simple reflections. -/\ndef simpleIdx : List ℕ := " +
               L(SIMPLE))
    header = open(os.path.join(HERE, 'header_model.txt')).read()
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    with open(OUT, 'w') as f:
        f.write(header + "\n\n".join(out) + "\n\nend CoxeterMatrix.E₇\n")
    print('written', OUT, 'levels', [lv['nc'] for lv in levels], 'x0',
          [lv['x0'] for lv in levels], 'base', BASE)
