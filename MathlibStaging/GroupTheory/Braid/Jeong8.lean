/-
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

/-! ### The chain `{1234|5678}`, whose dual is `{48}` -/

/-- The chain `1234|5678` (points `1, …, 8`). -/
def chain_one : List (List ℕ) := [[0, 0, 0, 0, 4, 4, 4, 4]]

theorem chain_one_isChain : IsChain 8 chain_one := isChain_of_check (by decide +kernel)

theorem dualChain_one : dualChain 8 chain_one = [[0, 1, 2, 3, 4, 5, 6, 3]] := by decide +kernel

/-- A maximal chain witnessing Condition IV. -/
def maxChain_one : List (List ℕ) := [
  [0, 1, 2, 3, 3, 5, 6, 7],
  [0, 1, 2, 3, 3, 2, 6, 7],
  [0, 1, 2, 2, 2, 2, 6, 7],
  [0, 1, 2, 2, 2, 2, 1, 7],
  [0, 1, 1, 1, 1, 1, 1, 7],
  [0, 1, 1, 1, 1, 1, 1, 0]]

theorem maximal_one : maximalCheck 8 maxChain_one = true := by
  decide +kernel

theorem conditions_one : Conditions 8 chain_one :=
  conditions_of_witness (by decide +kernel) (by decide +kernel)
    (g := (none, some [0, 0, 0, 0, 4, 4, 4, 4])) (by decide +kernel)
    (P := [0, 0, 0, 0, 4, 5, 4, 7]) (by decide +kernel)
    (Q := [0, 0, 0, 0, 4, 5, 6, 5]) (by decide +kernel) (by decide +kernel)
    (C := maxChain_one)
    (by decide +kernel) maximal_one (by decide +kernel)

/-- A maximal chain witnessing Condition IV. -/
def maxChain_one_dual : List (List ℕ) := [
  [0, 1, 2, 3, 2, 5, 6, 7],
  [0, 1, 2, 2, 2, 5, 6, 7],
  [0, 1, 2, 2, 2, 1, 6, 7],
  [0, 1, 1, 1, 1, 1, 6, 7],
  [0, 1, 1, 1, 1, 1, 0, 7],
  [0, 0, 0, 0, 0, 0, 0, 7]]

theorem maximal_one_dual : maximalCheck 8 maxChain_one_dual = true := by
  decide +kernel

theorem conditions_one_dual : Conditions 8 [[0, 1, 2, 3, 4, 5, 6, 3]] :=
  conditions_of_witness (by decide +kernel) (by decide +kernel)
    (g := (some [0, 1, 2, 3, 4, 5, 6, 3], none)) (by decide +kernel)
    (P := [0, 0, 0, 0, 4, 0, 6, 0]) (by decide +kernel)
    (Q := [0, 0, 0, 0, 4, 5, 4, 0]) (by decide +kernel) (by decide +kernel)
    (C := maxChain_one_dual)
    (by decide +kernel) maximal_one_dual (by decide +kernel)

/-! ### Jeong's own example `{12|34|56|78}`, whose dual is `{2468}` -/

/-- The chain `12|34|56|78` (points `1, …, 8`). -/
def chain_two : List (List ℕ) := [[0, 0, 2, 2, 4, 4, 6, 6]]

theorem chain_two_isChain : IsChain 8 chain_two := isChain_of_check (by decide +kernel)

theorem dualChain_two : dualChain 8 chain_two = [[0, 1, 2, 1, 4, 1, 6, 1]] := by decide +kernel

/-- A maximal chain witnessing Condition IV. -/
def maxChain_two : List (List ℕ) := [
  [0, 1, 1, 3, 4, 5, 6, 7],
  [0, 1, 1, 0, 4, 5, 6, 7],
  [0, 0, 0, 0, 4, 5, 6, 7],
  [0, 0, 0, 0, 0, 5, 6, 7],
  [0, 0, 0, 0, 0, 5, 5, 7],
  [0, 0, 0, 0, 0, 5, 5, 0]]

theorem maximal_two : maximalCheck 8 maxChain_two = true := by
  decide +kernel

theorem conditions_two : Conditions 8 chain_two :=
  conditions_of_witness (by decide +kernel) (by decide +kernel)
    (g := (some [0, 0, 2, 2, 4, 4, 6, 6], none)) (by decide +kernel)
    (P := [0, 0, 2, 2, 0, 0, 6, 6]) (by decide +kernel)
    (Q := [0, 0, 2, 2, 4, 4, 2, 2]) (by decide +kernel) (by decide +kernel)
    (C := maxChain_two)
    (by decide +kernel) maximal_two (by decide +kernel)

/-- A maximal chain witnessing Condition IV. -/
def maxChain_two_dual : List (List ℕ) := [
  [0, 1, 0, 3, 4, 5, 6, 7],
  [0, 0, 0, 3, 4, 5, 6, 7],
  [0, 0, 0, 0, 4, 5, 6, 7],
  [0, 0, 0, 0, 4, 5, 4, 7],
  [0, 0, 0, 0, 0, 5, 0, 7],
  [0, 0, 0, 0, 0, 0, 0, 7]]

theorem maximal_two_dual : maximalCheck 8 maxChain_two_dual = true := by
  decide +kernel

theorem conditions_two_dual : Conditions 8 [[0, 1, 2, 1, 4, 1, 6, 1]] :=
  conditions_of_witness (by decide +kernel) (by decide +kernel)
    (g := (none, some [0, 1, 2, 1, 4, 1, 6, 1])) (by decide +kernel)
    (P := [0, 1, 2, 3, 4, 1, 6, 7]) (by decide +kernel)
    (Q := [0, 1, 2, 3, 4, 5, 6, 3]) (by decide +kernel) (by decide +kernel)
    (C := maxChain_two_dual)
    (by decide +kernel) maximal_two_dual (by decide +kernel)

end Braid.Jeong.Eight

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
