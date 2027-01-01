/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.GroupTheory.Coxeter.H4.Reps0
public import MathlibStaging.GroupTheory.Coxeter.H4.Reps1
public import MathlibStaging.GroupTheory.Coxeter.H4.Reps2
public import MathlibStaging.GroupTheory.Coxeter.H4.Reps3
public import MathlibStaging.GroupTheory.Coxeter.H4.Rows0
public import MathlibStaging.GroupTheory.Coxeter.H4.Rows1
public import MathlibStaging.GroupTheory.Coxeter.H4.Rows2
public import MathlibStaging.GroupTheory.Coxeter.H4.Rows3

/-!
# Lewis's conjecture for the Coxeter group of type H₄

Lewis's conjecture (Douvropoulos–Lewis, arXiv 2209.00774, Conjecture 1; P. Wegener,
arXiv 2609.27060, Conjecture 1.1) says that in a finite Coxeter group `W` two reflection
factorizations of the same element are Hurwitz equivalent if and only if they generate the same
subgroup `H` of `W` and have the same multiset of `H`-conjugacy classes. Here we prove it for the
type H₄ (the symmetry group of the 600-cell, of order 14400), for every Coxeter system of that
type, all reflection subgroups at once and factorizations of every length.

The proof checks the certificate `CoxeterMatrix.H₄.data` of
`MathlibStaging.GroupTheory.Coxeter.H4.Certificate` with the verified checker by orbit counting
`Hurwitz.OrbitCertificate.Data.lewisConjecture`, using the coset model of
`MathlibStaging.GroupTheory.Coxeter.H4.Model` and the reflections of
`MathlibStaging.GroupTheory.Coxeter.H4.Basic`. All computations are checked by the kernel.

## Main results

* `CoxeterMatrix.H₄.lewisConjecture`: Lewis's conjecture for every Coxeter system of type H₄.
* `CoxeterMatrix.H₄.hurwitzEquiv_iff`: the same statement, spelled out.
-/

@[expose] public section

namespace CoxeterMatrix.H₄

open Hurwitz Hurwitz.OrbitCertificate.Data

/-! ### The checks -/

theorem reps_length : data.reps.length = 137 := by decide +kernel

theorem checkReps_all : data.checkReps 0 data.reps.length = true := by
  rw [reps_length, show (137 : ℕ) = 30 + 32 + 21 + 54 from rfl, checkReps_add, checkReps_add,
    checkReps_add]
  simp only [Nat.reduceAdd, checkReps_part0, checkReps_part1, checkReps_part2, checkReps_part3,
    Bool.and_self]

theorem checkRows_all : data.checkRows 0 data.reps.length = true := by
  rw [reps_length, show (137 : ℕ) = 67 + 33 + 22 + 15 from rfl, checkRows_add, checkRows_add,
    checkRows_add]
  simp only [Nat.reduceAdd, checkRows_part0, checkRows_part1, checkRows_part2, checkRows_part3,
    Bool.and_self]

theorem checkCanon_eq : data.checkCanon = true := by decide +kernel

variable {W : Type*} [Group W] (cs : CoxeterSystem CoxeterMatrix.H₄ W)

/-! ### Lewis's conjecture -/

/-- **Lewis's conjecture for H₄.** In a Coxeter group of type H₄, two lists of reflections are
Hurwitz equivalent if and only if they have the same product, generate the same subgroup `H` and
have the same multiset of `H`-conjugacy classes. -/
theorem lewisConjecture : LewisConjecture {t | cs.IsReflection t} := by
  have : {t | cs.IsReflection t} = Set.range (refl cs) := Set.ext (isReflection_iff cs)
  rw [this]
  exact Hurwitz.OrbitCertificate.Data.lewisConjecture (isModel cs) checkSubs_eq checkReps_all
    checkRows_all checkCanon_eq

/-- **Lewis's conjecture for H₄**, spelled out: two reflection factorizations `l` and `l'` in a
Coxeter group of type H₄ are Hurwitz equivalent if and only if they are factorizations of the
same element, generate the same subgroup `H` and have the same multiset of `H`-conjugacy
classes. -/
theorem hurwitzEquiv_iff {l l' : List W} (hl : ∀ t ∈ l, cs.IsReflection t)
    (hl' : ∀ t ∈ l', cs.IsReflection t) :
    Hurwitz.HurwitzEquiv l l' ↔ l.prod = l'.prod ∧ Hurwitz.closure l = Hurwitz.closure l' ∧
      Hurwitz.classes (Hurwitz.closure l) l = Hurwitz.classes (Hurwitz.closure l) l' :=
  lewisConjecture cs l l' hl hl'

end CoxeterMatrix.H₄
