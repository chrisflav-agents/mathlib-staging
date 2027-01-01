/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.GroupTheory.Coxeter.E6.Reps0
public import MathlibStaging.GroupTheory.Coxeter.E6.Reps1
public import MathlibStaging.GroupTheory.Coxeter.E6.Reps2
public import MathlibStaging.GroupTheory.Coxeter.E6.Reps3
public import MathlibStaging.GroupTheory.Coxeter.E6.Reps4
public import MathlibStaging.GroupTheory.Coxeter.E6.Reps5
public import MathlibStaging.GroupTheory.Coxeter.E6.Reps6
public import MathlibStaging.GroupTheory.Coxeter.E6.Reps7
public import MathlibStaging.GroupTheory.Coxeter.E6.Reps8
public import MathlibStaging.GroupTheory.Coxeter.E6.Reps9
public import MathlibStaging.GroupTheory.Coxeter.E6.Reps10
public import MathlibStaging.GroupTheory.Coxeter.E6.Reps11
public import MathlibStaging.GroupTheory.Coxeter.E6.Reps12
public import MathlibStaging.GroupTheory.Coxeter.E6.Reps13
public import MathlibStaging.GroupTheory.Coxeter.E6.Reps14
public import MathlibStaging.GroupTheory.Coxeter.E6.Reps15
public import MathlibStaging.GroupTheory.Coxeter.E6.Reps16
public import MathlibStaging.GroupTheory.Coxeter.E6.Reps17
public import MathlibStaging.GroupTheory.Coxeter.E6.Reps18
public import MathlibStaging.GroupTheory.Coxeter.E6.Reps19
public import MathlibStaging.GroupTheory.Coxeter.E6.Reps20
public import MathlibStaging.GroupTheory.Coxeter.E6.Reps21
public import MathlibStaging.GroupTheory.Coxeter.E6.Reps22
public import MathlibStaging.GroupTheory.Coxeter.E6.Reps23
public import MathlibStaging.GroupTheory.Coxeter.E6.Reps24
public import MathlibStaging.GroupTheory.Coxeter.E6.Reps25
public import MathlibStaging.GroupTheory.Coxeter.E6.Reps26
public import MathlibStaging.GroupTheory.Coxeter.E6.Reps27
public import MathlibStaging.GroupTheory.Coxeter.E6.Reps28
public import MathlibStaging.GroupTheory.Coxeter.E6.Reps29
public import MathlibStaging.GroupTheory.Coxeter.E6.Reps30
public import MathlibStaging.GroupTheory.Coxeter.E6.Reps31
public import MathlibStaging.GroupTheory.Coxeter.E6.Reps32
public import MathlibStaging.GroupTheory.Coxeter.E6.Reps33
public import MathlibStaging.GroupTheory.Coxeter.E6.Reps34
public import MathlibStaging.GroupTheory.Coxeter.E6.Reps35
public import MathlibStaging.GroupTheory.Coxeter.E6.Reps36
public import MathlibStaging.GroupTheory.Coxeter.E6.Rows0
public import MathlibStaging.GroupTheory.Coxeter.E6.Rows1
public import MathlibStaging.GroupTheory.Coxeter.E6.Rows2
public import MathlibStaging.GroupTheory.Coxeter.E6.Rows3
/-!
# Lewis's conjecture for the Coxeter group of type E₆

Lewis's conjecture (Douvropoulos–Lewis, arXiv 2209.00774, Conjecture 1; P. Wegener,
arXiv 2609.27060, Conjecture 1.1) says that in a finite Coxeter group `W` two reflection
factorizations of the same element are Hurwitz equivalent if and only if they generate the same
subgroup `H` of `W` and have the same multiset of `H`-conjugacy classes. Here we prove it for the
type E₆ (the Weyl group of E₆, of order 51840), for every Coxeter system of that
type, all reflection subgroups at once and factorizations of every length.

The proof checks the certificate `CoxeterMatrix.E₆.data` of
`MathlibStaging.GroupTheory.Coxeter.E6.Certificate` with the verified checker by orbit counting
`Hurwitz.OrbitCertificate.Data.lewisConjecture`, using the nested coset model of
`MathlibStaging.GroupTheory.Coxeter.E6.Model` and the reflections of
`MathlibStaging.GroupTheory.Coxeter.E6.Basic`. All computations are checked by the kernel.

## Main results

* `CoxeterMatrix.E₆.lewisConjecture`: Lewis's conjecture for every Coxeter system of type E₆.
* `CoxeterMatrix.E₆.hurwitzEquiv_iff`: the same statement, spelled out.
-/

@[expose] public section

namespace CoxeterMatrix.E₆

open Hurwitz Hurwitz.OrbitCertificate.Data

/-! ### The checks -/

theorem reps_length : data.reps.length = 197 := by decide +kernel

theorem checkReps_all : data.checkReps 0 data.reps.length = true := by
  rw [reps_length, show (197 : ℕ) = 13 + 6 + 9 + 2 + 4 + 5 + 2 + 5 + 2 + 6 + 8 + 2 + 2 + 3 + 5 +
    4 + 2 + 6 + 4 + 3 + 4 + 2 + 6 + 5 + 3 + 4 + 7 + 6 + 5 + 5 + 4 + 5 + 14 + 7 + 12 + 13 + 2
    from rfl]
  repeat rw [checkReps_add]
  simp only [Nat.reduceAdd, Bool.and_self,
    checkReps_part0, checkReps_part1, checkReps_part2, checkReps_part3, checkReps_part4,
    checkReps_part5, checkReps_part6, checkReps_part7, checkReps_part8, checkReps_part9,
    checkReps_part10, checkReps_part11, checkReps_part12, checkReps_part13, checkReps_part14,
    checkReps_part15, checkReps_part16, checkReps_part17, checkReps_part18, checkReps_part19,
    checkReps_part20, checkReps_part21, checkReps_part22, checkReps_part23, checkReps_part24,
    checkReps_part25, checkReps_part26, checkReps_part27, checkReps_part28, checkReps_part29,
    checkReps_part30, checkReps_part31, checkReps_part32, checkReps_part33, checkReps_part34,
    checkReps_part35, checkReps_part36]

theorem checkRows_all : data.checkRows 0 data.reps.length = true := by
  rw [reps_length, show (197 : ℕ) = 81 + 39 + 43 + 34 from rfl]
  repeat rw [checkRows_add]
  simp only [Nat.reduceAdd, Bool.and_self,
    checkRows_part0, checkRows_part1, checkRows_part2, checkRows_part3]

theorem checkCanon_eq : data.checkCanon = true := by decide +kernel

variable {W : Type*} [Group W] (cs : CoxeterSystem CoxeterMatrix.E₆ W)

/-! ### Lewis's conjecture -/

/-- **Lewis's conjecture for E₆.** In a Coxeter group of type E₆, two lists of reflections are
Hurwitz equivalent if and only if they have the same product, generate the same subgroup `H` and
have the same multiset of `H`-conjugacy classes. -/
theorem lewisConjecture : LewisConjecture {t | cs.IsReflection t} := by
  have : {t | cs.IsReflection t} = Set.range (refl cs) := Set.ext (isReflection_iff cs)
  rw [this]
  exact Hurwitz.OrbitCertificate.Data.lewisConjecture (isModel cs) checkSubs_eq checkReps_all
    checkRows_all checkCanon_eq

/-- **Lewis's conjecture for E₆**, spelled out: two reflection factorizations `l` and `l'` in a
Coxeter group of type E₆ are Hurwitz equivalent if and only if they are factorizations of the
same element, generate the same subgroup `H` and have the same multiset of `H`-conjugacy
classes. -/
theorem hurwitzEquiv_iff {l l' : List W} (hl : ∀ t ∈ l, cs.IsReflection t)
    (hl' : ∀ t ∈ l', cs.IsReflection t) :
    Hurwitz.HurwitzEquiv l l' ↔ l.prod = l'.prod ∧ Hurwitz.closure l = Hurwitz.closure l' ∧
      Hurwitz.classes (Hurwitz.closure l) l = Hurwitz.classes (Hurwitz.closure l) l' :=
  lewisConjecture cs l l' hl hl'

end CoxeterMatrix.E₆
