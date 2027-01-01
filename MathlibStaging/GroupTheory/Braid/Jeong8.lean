/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.GroupTheory.Braid.JeongWitness
public import MathlibStaging.GroupTheory.Braid.JeongCheck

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
def chainOne : List (List ℕ) := [[0, 0, 0, 0, 4, 4, 4, 4]]

theorem chainOne_isChain : IsChain 8 chainOne := isChain_of_check (by decide +kernel)

theorem dualChain_one : dualChain 8 chainOne = [[0, 1, 2, 3, 4, 5, 6, 3]] := by decide +kernel

/-- A maximal chain witnessing Condition IV. -/
def maxChainOne : List (List ℕ) := [
  [0, 1, 2, 3, 3, 5, 6, 7],
  [0, 1, 2, 3, 3, 2, 6, 7],
  [0, 1, 2, 2, 2, 2, 6, 7],
  [0, 1, 2, 2, 2, 2, 1, 7],
  [0, 1, 1, 1, 1, 1, 1, 7],
  [0, 1, 1, 1, 1, 1, 1, 0]]

theorem maximal_one_0 :
    (((seqs 4).drop 0).take (3 - 0)).all
      (maximalCheckFrom 8 maxChainOne) = true := by
  decide +kernel

theorem maximal_one_1 :
    (((seqs 4).drop 3).take (6 - 3)).all
      (maximalCheckFrom 8 maxChainOne) = true := by
  decide +kernel

theorem maximal_one_2 :
    (((seqs 4).drop 6).take (9 - 6)).all
      (maximalCheckFrom 8 maxChainOne) = true := by
  decide +kernel

theorem maximal_one_3 :
    (((seqs 4).drop 9).take (12 - 9)).all
      (maximalCheckFrom 8 maxChainOne) = true := by
  decide +kernel

theorem maximal_one_4 :
    (((seqs 4).drop 12).take (15 - 12)).all
      (maximalCheckFrom 8 maxChainOne) = true := by
  decide +kernel

theorem maximal_one_5 :
    (((seqs 4).drop 15).take (18 - 15)).all
      (maximalCheckFrom 8 maxChainOne) = true := by
  decide +kernel

theorem maximal_one_6 :
    (((seqs 4).drop 18).take (21 - 18)).all
      (maximalCheckFrom 8 maxChainOne) = true := by
  decide +kernel

theorem maximal_one_7 :
    ((seqs 4).drop 21).all (maximalCheckFrom 8 maxChainOne) = true := by
  decide +kernel

theorem maximal_one : maximalCheck 8 maxChainOne = true :=
  maximalCheck_of_from (m := 4) (by omega) fun pre hpre => by
    have h := Check.all_drop_of_sliceChecks (l := seqs 4)
      (p := maximalCheckFrom 8 maxChainOne) (a := 0) (bs := [3, 6, 9, 12, 15, 18, 21])
      ⟨maximal_one_0, maximal_one_1, maximal_one_2, maximal_one_3, maximal_one_4,
        maximal_one_5, maximal_one_6, maximal_one_7⟩
    simp only [List.drop_zero, List.all_eq_true] at h
    exact h pre hpre

theorem conditions_one : Conditions 8 chainOne :=
  conditions_of_witness (by decide +kernel) (by decide +kernel)
    (g := (none, some [0, 0, 0, 0, 4, 4, 4, 4])) (by decide +kernel)
    (P := [0, 0, 0, 0, 4, 5, 4, 7]) (by decide +kernel)
    (Q := [0, 0, 0, 0, 4, 5, 6, 5]) (by decide +kernel) (by decide +kernel)
    (C := maxChainOne)
    (by decide +kernel) maximal_one (by decide +kernel)

/-- A maximal chain witnessing Condition IV. -/
def maxChainOneDual : List (List ℕ) := [
  [0, 1, 2, 3, 2, 5, 6, 7],
  [0, 1, 2, 2, 2, 5, 6, 7],
  [0, 1, 2, 2, 2, 1, 6, 7],
  [0, 1, 1, 1, 1, 1, 6, 7],
  [0, 1, 1, 1, 1, 1, 0, 7],
  [0, 0, 0, 0, 0, 0, 0, 7]]

theorem maximal_one_dual_0 :
    (((seqs 4).drop 0).take (3 - 0)).all
      (maximalCheckFrom 8 maxChainOneDual) = true := by
  decide +kernel

theorem maximal_one_dual_1 :
    (((seqs 4).drop 3).take (6 - 3)).all
      (maximalCheckFrom 8 maxChainOneDual) = true := by
  decide +kernel

theorem maximal_one_dual_2 :
    (((seqs 4).drop 6).take (9 - 6)).all
      (maximalCheckFrom 8 maxChainOneDual) = true := by
  decide +kernel

theorem maximal_one_dual_3 :
    (((seqs 4).drop 9).take (12 - 9)).all
      (maximalCheckFrom 8 maxChainOneDual) = true := by
  decide +kernel

theorem maximal_one_dual_4 :
    (((seqs 4).drop 12).take (15 - 12)).all
      (maximalCheckFrom 8 maxChainOneDual) = true := by
  decide +kernel

theorem maximal_one_dual_5 :
    (((seqs 4).drop 15).take (18 - 15)).all
      (maximalCheckFrom 8 maxChainOneDual) = true := by
  decide +kernel

theorem maximal_one_dual_6 :
    (((seqs 4).drop 18).take (21 - 18)).all
      (maximalCheckFrom 8 maxChainOneDual) = true := by
  decide +kernel

theorem maximal_one_dual_7 :
    ((seqs 4).drop 21).all (maximalCheckFrom 8 maxChainOneDual) = true := by
  decide +kernel

theorem maximal_one_dual : maximalCheck 8 maxChainOneDual = true :=
  maximalCheck_of_from (m := 4) (by omega) fun pre hpre => by
    have h := Check.all_drop_of_sliceChecks (l := seqs 4)
      (p := maximalCheckFrom 8 maxChainOneDual) (a := 0) (bs := [3, 6, 9, 12, 15, 18, 21])
      ⟨maximal_one_dual_0, maximal_one_dual_1, maximal_one_dual_2, maximal_one_dual_3,
        maximal_one_dual_4, maximal_one_dual_5, maximal_one_dual_6, maximal_one_dual_7⟩
    simp only [List.drop_zero, List.all_eq_true] at h
    exact h pre hpre

theorem conditions_one_dual : Conditions 8 [[0, 1, 2, 3, 4, 5, 6, 3]] :=
  conditions_of_witness (by decide +kernel) (by decide +kernel)
    (g := (some [0, 1, 2, 3, 4, 5, 6, 3], none)) (by decide +kernel)
    (P := [0, 0, 0, 0, 4, 0, 6, 0]) (by decide +kernel)
    (Q := [0, 0, 0, 0, 4, 5, 4, 0]) (by decide +kernel) (by decide +kernel)
    (C := maxChainOneDual)
    (by decide +kernel) maximal_one_dual (by decide +kernel)

/-! ### Jeong's own example `{12|34|56|78}`, whose dual is `{2468}` -/

/-- The chain `12|34|56|78` (points `1, …, 8`). -/
def chainTwo : List (List ℕ) := [[0, 0, 2, 2, 4, 4, 6, 6]]

theorem chainTwo_isChain : IsChain 8 chainTwo := isChain_of_check (by decide +kernel)

theorem dualChain_two : dualChain 8 chainTwo = [[0, 1, 2, 1, 4, 1, 6, 1]] := by decide +kernel

/-- A maximal chain witnessing Condition IV. -/
def maxChainTwo : List (List ℕ) := [
  [0, 1, 1, 3, 4, 5, 6, 7],
  [0, 1, 1, 0, 4, 5, 6, 7],
  [0, 0, 0, 0, 4, 5, 6, 7],
  [0, 0, 0, 0, 0, 5, 6, 7],
  [0, 0, 0, 0, 0, 5, 5, 7],
  [0, 0, 0, 0, 0, 5, 5, 0]]

theorem maximal_two_0 :
    (((seqs 4).drop 0).take (3 - 0)).all
      (maximalCheckFrom 8 maxChainTwo) = true := by
  decide +kernel

theorem maximal_two_1 :
    (((seqs 4).drop 3).take (6 - 3)).all
      (maximalCheckFrom 8 maxChainTwo) = true := by
  decide +kernel

theorem maximal_two_2 :
    (((seqs 4).drop 6).take (9 - 6)).all
      (maximalCheckFrom 8 maxChainTwo) = true := by
  decide +kernel

theorem maximal_two_3 :
    (((seqs 4).drop 9).take (12 - 9)).all
      (maximalCheckFrom 8 maxChainTwo) = true := by
  decide +kernel

theorem maximal_two_4 :
    (((seqs 4).drop 12).take (15 - 12)).all
      (maximalCheckFrom 8 maxChainTwo) = true := by
  decide +kernel

theorem maximal_two_5 :
    (((seqs 4).drop 15).take (18 - 15)).all
      (maximalCheckFrom 8 maxChainTwo) = true := by
  decide +kernel

theorem maximal_two_6 :
    (((seqs 4).drop 18).take (21 - 18)).all
      (maximalCheckFrom 8 maxChainTwo) = true := by
  decide +kernel

theorem maximal_two_7 :
    ((seqs 4).drop 21).all (maximalCheckFrom 8 maxChainTwo) = true := by
  decide +kernel

theorem maximal_two : maximalCheck 8 maxChainTwo = true :=
  maximalCheck_of_from (m := 4) (by omega) fun pre hpre => by
    have h := Check.all_drop_of_sliceChecks (l := seqs 4)
      (p := maximalCheckFrom 8 maxChainTwo) (a := 0) (bs := [3, 6, 9, 12, 15, 18, 21])
      ⟨maximal_two_0, maximal_two_1, maximal_two_2, maximal_two_3, maximal_two_4,
        maximal_two_5, maximal_two_6, maximal_two_7⟩
    simp only [List.drop_zero, List.all_eq_true] at h
    exact h pre hpre

theorem conditions_two : Conditions 8 chainTwo :=
  conditions_of_witness (by decide +kernel) (by decide +kernel)
    (g := (some [0, 0, 2, 2, 4, 4, 6, 6], none)) (by decide +kernel)
    (P := [0, 0, 2, 2, 0, 0, 6, 6]) (by decide +kernel)
    (Q := [0, 0, 2, 2, 4, 4, 2, 2]) (by decide +kernel) (by decide +kernel)
    (C := maxChainTwo)
    (by decide +kernel) maximal_two (by decide +kernel)

/-- A maximal chain witnessing Condition IV. -/
def maxChainTwoDual : List (List ℕ) := [
  [0, 1, 0, 3, 4, 5, 6, 7],
  [0, 0, 0, 3, 4, 5, 6, 7],
  [0, 0, 0, 0, 4, 5, 6, 7],
  [0, 0, 0, 0, 4, 5, 4, 7],
  [0, 0, 0, 0, 0, 5, 0, 7],
  [0, 0, 0, 0, 0, 0, 0, 7]]

theorem maximal_two_dual_0 :
    (((seqs 4).drop 0).take (3 - 0)).all
      (maximalCheckFrom 8 maxChainTwoDual) = true := by
  decide +kernel

theorem maximal_two_dual_1 :
    (((seqs 4).drop 3).take (6 - 3)).all
      (maximalCheckFrom 8 maxChainTwoDual) = true := by
  decide +kernel

theorem maximal_two_dual_2 :
    (((seqs 4).drop 6).take (9 - 6)).all
      (maximalCheckFrom 8 maxChainTwoDual) = true := by
  decide +kernel

theorem maximal_two_dual_3 :
    (((seqs 4).drop 9).take (12 - 9)).all
      (maximalCheckFrom 8 maxChainTwoDual) = true := by
  decide +kernel

theorem maximal_two_dual_4 :
    (((seqs 4).drop 12).take (15 - 12)).all
      (maximalCheckFrom 8 maxChainTwoDual) = true := by
  decide +kernel

theorem maximal_two_dual_5 :
    (((seqs 4).drop 15).take (18 - 15)).all
      (maximalCheckFrom 8 maxChainTwoDual) = true := by
  decide +kernel

theorem maximal_two_dual_6 :
    (((seqs 4).drop 18).take (21 - 18)).all
      (maximalCheckFrom 8 maxChainTwoDual) = true := by
  decide +kernel

theorem maximal_two_dual_7 :
    ((seqs 4).drop 21).all (maximalCheckFrom 8 maxChainTwoDual) = true := by
  decide +kernel

theorem maximal_two_dual : maximalCheck 8 maxChainTwoDual = true :=
  maximalCheck_of_from (m := 4) (by omega) fun pre hpre => by
    have h := Check.all_drop_of_sliceChecks (l := seqs 4)
      (p := maximalCheckFrom 8 maxChainTwoDual) (a := 0) (bs := [3, 6, 9, 12, 15, 18, 21])
      ⟨maximal_two_dual_0, maximal_two_dual_1, maximal_two_dual_2, maximal_two_dual_3,
        maximal_two_dual_4, maximal_two_dual_5, maximal_two_dual_6, maximal_two_dual_7⟩
    simp only [List.drop_zero, List.all_eq_true] at h
    exact h pre hpre

theorem conditions_two_dual : Conditions 8 [[0, 1, 2, 1, 4, 1, 6, 1]] :=
  conditions_of_witness (by decide +kernel) (by decide +kernel)
    (g := (none, some [0, 1, 2, 1, 4, 1, 6, 1])) (by decide +kernel)
    (P := [0, 1, 2, 3, 4, 1, 6, 7]) (by decide +kernel)
    (Q := [0, 1, 2, 3, 4, 5, 6, 3]) (by decide +kernel) (by decide +kernel)
    (C := maxChainTwoDual)
    (by decide +kernel) maximal_two_dual (by decide +kernel)

end Braid.Jeong.Eight

namespace Braid.Jeong

open Eight in
/-- **Jeong's criterion fails for `n = 8`**: the chain `{1234|5678}` of `𝒩𝒞𝒫₈` and its dual both
satisfy Conditions I–IV. -/
theorem not_criterion_eight : ¬ Criterion 8 := fun h =>
  h chainOne chainOne_isChain ⟨conditions_one, dualChain_one ▸ conditions_one_dual⟩

open Eight in
/-- Jeong's example `{12|34|56|78}` and its dual both satisfy Conditions I–IV. -/
theorem conditions_jeong_example :
    Conditions 8 chainTwo ∧ Conditions 8 (dualChain 8 chainTwo) :=
  ⟨conditions_two, dualChain_two ▸ conditions_two_dual⟩

end Braid.Jeong
