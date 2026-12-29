/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.FieldTheory.SeparablyGenerated
public import MathlibStaging.RingTheory.Nilpotent.GeometricallyReduced

/-!
-/

@[expose] public section

variable (k K : Type*) [Field k] [Field K] [Algebra k K]

/-- **MacLane's criterion**, one direction: a finitely generated field extension `K / k` with `K`
geometrically reduced over `k` is separably generated, i.e. it has a finite transcendence basis
`s` such that `K` is separable over `k(s)`. -/
@[stacks 030W "(3) ⇒ (1) finitely generated case"]
lemma exists_isTranscendenceBasis_and_isSeparable_of_isGeometricallyReduced
    [Algebra.IsGeometricallyReduced k K] [Algebra.EssFiniteType k K] :
    ∃ s : Finset K, IsTranscendenceBasis k ((↑) : s → K) ∧
      Algebra.IsSeparable (IntermediateField.adjoin k (s : Set K)) K := by
  obtain _ | ⟨p, hp, hpk⟩ := CharP.exists' k
  · exact exists_isTranscendenceBasis_and_isSeparable_of_perfectField k K
  exact exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow_of_essFiniteType p hp.out
    fun s hs ↦ Algebra.IsGeometricallyReduced.linearIndependent_pow p hs
