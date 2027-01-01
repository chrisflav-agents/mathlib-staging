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
  rw [reps_length, show (197 : ℕ) = 29 + 12 + 10 + 14 + 10 + 13 + 9 + 13 + 13 + 18 + 23 + 33
    from rfl,
    checkReps_add, checkReps_add, checkReps_add, checkReps_add, checkReps_add, checkReps_add,
    checkReps_add, checkReps_add, checkReps_add, checkReps_add, checkReps_add]
  simp only [Nat.reduceAdd, checkReps_part0, checkReps_part1, checkReps_part2, checkReps_part3,
    checkReps_part4, checkReps_part5, checkReps_part6, checkReps_part7, checkReps_part8,
    checkReps_part9, checkReps_part10, checkReps_part11,
    Bool.and_self]

theorem checkRows_all : data.checkRows 0 data.reps.length = true := by
  rw [reps_length, show (197 : ℕ) = 81 + 39 + 43 + 34 from rfl,
    checkRows_add, checkRows_add, checkRows_add]
  simp only [Nat.reduceAdd, checkRows_part0, checkRows_part1, checkRows_part2, checkRows_part3,
    Bool.and_self]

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
