/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.GroupTheory.Coxeter.F4.Reps
public import Mathlib.Tactic.IntervalCases

/-!
# Lewis's conjecture for the Coxeter group of type F₄

Lewis's conjecture (Douvropoulos–Lewis, arXiv 2209.00774, Conjecture 1; P. Wegener,
arXiv 2609.27060, Conjecture 1.1) says that in a finite Coxeter group `W` two reflection
factorizations of the same element are Hurwitz equivalent if and only if they generate the same
subgroup `H` of `W` and have the same multiset of `H`-conjugacy classes. Here we prove it for the
type F₄, for every Coxeter system of that type, all reflection subgroups at once and
factorizations of every length.

The proof checks the certificate of `MathlibStaging.GroupTheory.Coxeter.F4.HurwitzData` with the
verified checker up to conjugation `Hurwitz.ConjCertificate.Data.lewisConjecture`, using the
description of the group and its reflections from `MathlibStaging.GroupTheory.Coxeter.F4.Basic`
and the certificate `CoxeterMatrix.F₄.data` of `MathlibStaging.GroupTheory.Coxeter.F4.Certificate`.
All computations are checked by the kernel.

## Main results

* `CoxeterMatrix.F₄.lewisConjecture`: Lewis's conjecture for every Coxeter system of type F₄.
* `CoxeterMatrix.F₄.hurwitzEquiv_iff`: the same statement, spelled out.
-/

@[expose] public section

-- The kernel checks below use several GB of memory each; check them one at a time.
set_option Elab.async false

namespace CoxeterMatrix.F₄

open Hurwitz

/-! ### The checks -/

theorem checkBasic : data.checkBasic = true := by decide +kernel

theorem checkSubs : data.checkSubs = true := by decide +kernel

theorem checkJoins : data.checkJoins = true := by decide +kernel

theorem checkRows_0 : data.checkRows 0 25 = true := by decide +kernel

theorem checkRows_1 : data.checkRows 25 25 = true := by decide +kernel

theorem checkRows_2 : data.checkRows 50 25 = true := by decide +kernel

theorem checkRows_3 : data.checkRows 75 25 = true := by decide +kernel

theorem checkRows_4 : data.checkRows 100 25 = true := by decide +kernel

theorem checkRows_5 : data.checkRows 125 25 = true := by decide +kernel

theorem checkRows_6 : data.checkRows 150 25 = true := by decide +kernel

theorem checkRows_7 : data.checkRows 175 25 = true := by decide +kernel

theorem checkRows_8 : data.checkRows 200 25 = true := by decide +kernel

theorem checkRows_9 : data.checkRows 225 25 = true := by decide +kernel

theorem checkRows_10 : data.checkRows 250 25 = true := by decide +kernel

theorem checkRows_11 : data.checkRows 275 25 = true := by decide +kernel

theorem checkRows_12 : data.checkRows 300 25 = true := by decide +kernel

theorem checkRows_all : data.checkRows 0 data.reps.length = true := by
  rw [reps_length, show 25 * 13 = 13 * 25 from rfl]
  refine Hurwitz.ConjCertificate.Data.checkRows_mul _ _ _ fun c hc => ?_
  interval_cases c
  · exact checkRows_0
  · exact checkRows_1
  · exact checkRows_2
  · exact checkRows_3
  · exact checkRows_4
  · exact checkRows_5
  · exact checkRows_6
  · exact checkRows_7
  · exact checkRows_8
  · exact checkRows_9
  · exact checkRows_10
  · exact checkRows_11
  · exact checkRows_12

variable {W : Type*} [Group W] (cs : CoxeterSystem CoxeterMatrix.F₄ W)

/-! ### Lewis's conjecture -/

/-- **Lewis's conjecture for F₄.** In a Coxeter group of type F₄, two lists of reflections are
Hurwitz equivalent if and only if they have the same product, generate the same subgroup `H` and
have the same multiset of `H`-conjugacy classes. -/
theorem lewisConjecture : LewisConjecture {t | cs.IsReflection t} := by
  have : {t | cs.IsReflection t} = Set.range (refl cs) := Set.ext (isReflection_iff cs)
  rw [this]
  exact Hurwitz.ConjCertificate.Data.lewisConjecture (isModel cs) checkBasic checkSubs
    checkReps_all checkRows_all checkJoins

/-- **Lewis's conjecture for F₄**, spelled out: two reflection factorizations `l` and `l'` in a
Coxeter group of type F₄ are Hurwitz equivalent if and only if they are factorizations of the
same element, generate the same subgroup `H` and have the same multiset of `H`-conjugacy
classes. -/
theorem hurwitzEquiv_iff {l l' : List W} (hl : ∀ t ∈ l, cs.IsReflection t)
    (hl' : ∀ t ∈ l', cs.IsReflection t) :
    Hurwitz.HurwitzEquiv l l' ↔ l.prod = l'.prod ∧ Hurwitz.closure l = Hurwitz.closure l' ∧
      Hurwitz.classes (Hurwitz.closure l) l = Hurwitz.classes (Hurwitz.closure l) l' :=
  lewisConjecture cs l l' hl hl'

end CoxeterMatrix.F₄
