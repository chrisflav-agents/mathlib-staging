/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.FieldTheory.Perfect

import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Algebra.CharP.Algebra

/-!
-/

@[expose] public section

open TensorProduct

namespace Algebra

universe u v w

variable {k : Type u} {A : Type v} [Field k] [CommRing A] [Algebra k A]

/-- A localization of a geometrically reduced algebra over a field is geometrically reduced. -/
lemma IsGeometricallyReduced.of_isLocalization [IsGeometricallyReduced k A] (M : Submonoid A)
    (B : Type v) [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [IsLocalization M B] : IsGeometricallyReduced k B := by
  rw [isGeometricallyReduced_field_iff]
  let : Algebra (AlgebraicClosure k ⊗[k] A) (AlgebraicClosure k ⊗[k] B) :=
    (Algebra.TensorProduct.map (AlgHom.id k _) (IsScalarTower.toAlgHom k A B)).toAlgebra
  have : IsScalarTower (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] A)
      (AlgebraicClosure k ⊗[k] B) :=
    .of_algebraMap_eq fun _ ↦ by simp [RingHom.algebraMap_toAlgebra]
  have := IsLocalization.tensorProduct_tensorProduct_right k (AlgebraicClosure k) M B
    (by ext; simp [RingHom.algebraMap_toAlgebra])
  exact isReduced_localizationPreserves (R := AlgebraicClosure k ⊗[k] A)
    (M.map (Algebra.TensorProduct.includeRight (R := k) (A := AlgebraicClosure k)))
    (AlgebraicClosure k ⊗[k] B) inferInstance

/-- Let `A` be a geometrically reduced algebra over a field `k` of exponential characteristic `p`.
Then the `p`-th powers of a `k`-linearly independent family in `A` are `k`-linearly independent.

This is the input to MacLane's criterion
(`exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow_of_essFiniteType`): the proof
takes `p`-th roots of the coefficients in an algebraic closure `k̄` of `k` and uses that
`k̄ ⊗[k] A` is reduced. -/
lemma IsGeometricallyReduced.linearIndependent_pow [IsGeometricallyReduced k A] (p : ℕ)
    [ExpChar k p] {ι : Type w} {v : ι → A} (hv : LinearIndependent k v) :
    LinearIndependent k (v · ^ p) := by
  cases subsingleton_or_nontrivial A
  · have : IsEmpty ι := ⟨(hv.ne_zero · (Subsingleton.elim _ _))⟩
    exact linearIndependent_empty_type
  let Ω := AlgebraicClosure k
  have : ExpChar A p := expChar_of_injective_algebraMap (algebraMap k A).injective p
  have : ExpChar (Ω ⊗[k] A) p :=
    expChar_of_injective_ringHom (Algebra.TensorProduct.includeRight_injective (A := Ω)
      (algebraMap k Ω).injective) p
  have : ExpChar Ω p := expChar_of_injective_algebraMap (algebraMap k Ω).injective p
  rw [linearIndependent_iff'] at hv ⊢
  intro s g hg i hi
  let d (j : ι) : Ω := (frobeniusEquiv Ω p).symm (algebraMap k Ω (g j))
  have hd : ∑ j ∈ s, d j • ((1 : Ω) ⊗ₜ[k] v j) = 0 := by
    refine IsReduced.eq_zero _ ⟨p, ?_⟩
    simp only [sum_pow_char, smul_pow, Algebra.TensorProduct.tmul_pow, one_pow, d,
      frobeniusEquiv_symm_pow_p, algebraMap_smul, ← TensorProduct.tmul_smul, ← TensorProduct.tmul_sum, hg,
      TensorProduct.tmul_zero]
  have := linearIndependent_iff'.mp (Module.Flat.linearIndependent_one_tmul (S := Ω)
    (linearIndependent_iff'.mpr hv)) s d hd i hi
  simpa [d] using this

end Algebra
