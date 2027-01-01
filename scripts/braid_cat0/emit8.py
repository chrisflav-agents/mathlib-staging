"""Emit MathlibStaging/GroupTheory/Braid/Jeong8.lean: explicit chains of NCP_8 violating Jeong's criterion."""
import sys, witness8 as w
examples = [("one", "1234|5678", "the chain `{1234|5678}`, whose dual is `{48}`"),
            ("two", "12|34|56|78", "Jeong's own example `{12|34|56|78}`, whose dual is `{2468}`")]
def L(x): return "[" + ", ".join(L(y) if isinstance(y, list) else str(y) for y in x) + "]"
def gap_expr(F, i):
    # gaps F = (none :: F.map some).zip (F.map some ++ [none])
    lo = "none" if i == 0 else f"some {L(F[i-1])}"
    hi = "none" if i == len(F) else f"some {L(F[i])}"
    return f"({lo}, {hi})"
out = []
for name, s, desc in examples:
    F = w.parse(s); Fd = [w.nc.dualidx[k] for k in F]
    a, b = w.witness(F), w.witness(Fd)
    out.append((name, s, desc, a, b))
body = []
for name, s, desc, a, b in out:
    body.append(f"""/-! ### {desc[0].upper() + desc[1:]} -/

/-- The chain `{s}` (points `1, …, 8`). -/
def chain_{name} : List (List ℕ) := {L(a['F'])}

theorem chain_{name}_isChain : IsChain 8 chain_{name} := isChain_of_check (by decide +kernel)

theorem dualChain_{name} : dualChain 8 chain_{name} = {L(b['F'])} := by decide +kernel
""")
    for tag, wt, tgt in (("", a, f"chain_{name}"), ("_dual", b, L(b['F']))):
        cl = ",\n  ".join(L(x) for x in wt['C'])
        body.append(f"""/-- A maximal chain witnessing Condition IV. -/
def maxChain_{name}{tag} : List (List ℕ) := [
  {cl}]

theorem maximal_{name}{tag} : maximalCheck 8 maxChain_{name}{tag} = true := by
  decide +kernel

theorem conditions_{name}{tag} : Conditions 8 {tgt} :=
  conditions_of_witness (by decide +kernel) (by decide +kernel)
    (g := {gap_expr(wt['F'], wt['gap'])}) (by decide +kernel)
    (P := {L(wt['P'])}) (by decide +kernel)
    (Q := {L(wt['Q'])}) (by decide +kernel) (by decide +kernel)
    (C := maxChain_{name}{tag})
    (by decide +kernel) maximal_{name}{tag} (by decide +kernel)
""")
hdr = """/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.GroupTheory.Braid.JeongWitness

/-!
# Jeong's criterion fails for `n = 8`

Jeong's criterion (`Braid.Jeong.Criterion`) is a sufficient condition for the diagonal link of the
orthoscheme complex of `NCPₙ` to be CAT(1). For `n = 8` it fails: there are chains `F` of `𝒩𝒞𝒫₈`
such that `F` and `F*` both satisfy Conditions I–IV. A computer search (`scripts/braid_cat0/`)
finds 22268 of them, in 802 orbits under the dihedral group of order 16 and duality; here two are
checked in the kernel, with explicit witnesses for Conditions III and IV. The second one is the
example that Jeong gives in a commented-out paragraph of the LaTeX source of arXiv:2009.09350v1.

This does **not** show that `B₈` is not CAT(0): the criterion is only sufficient.

## Main results

* `Braid.Jeong.not_criterion_eight`: `¬ Braid.Jeong.Criterion 8`.
-/

-- The kernel checks below use a lot of memory; check them one at a time.
set_option Elab.async false

@[expose] public section

namespace Braid.Jeong.Eight

open Braid.NCP

"""
tail = """end Braid.Jeong.Eight

namespace Braid.Jeong

open Eight in
/-- **Jeong's criterion fails for `n = 8`**: the chain `{1234|5678}` of `𝒩𝒞𝒫₈` and its dual both
satisfy Conditions I–IV. -/
theorem not_criterion_eight : ¬ Criterion 8 := fun h =>
  h chain_one chain_one_isChain ⟨conditions_one, dualChain_one ▸ conditions_one_dual⟩

open Eight in
/-- Jeong's example `{12|34|56|78}` and its dual both satisfy Conditions I–IV. -/
theorem conditions_jeong_example :
    Conditions 8 chain_two ∧ Conditions 8 (dualChain 8 chain_two) :=
  ⟨conditions_two, dualChain_two ▸ conditions_two_dual⟩

end Braid.Jeong
"""
open(sys.argv[1], "w").write(hdr + "\n".join(body) + "\n" + tail)
