/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.Dimension
public import MathlibStaging.AlgebraicGeometry.FunctionField
public import MathlibStaging.AlgebraicGeometry.Group.BaseChange
public import MathlibStaging.AlgebraicGeometry.Group.InvariantDifferentialPullback
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# Base change of chart data
-/

@[expose] public section

open CategoryTheory Limits TensorProduct

/-- Algebraic independence is preserved by flat base change. -/
lemma AlgebraicIndependent.one_tmul {k L R σ : Type*} [CommRing k] [CommRing L] [Algebra k L]
    [Module.Flat k L] [CommRing R] [Algebra k R] {x : σ → R} (hx : AlgebraicIndependent k x) :
    AlgebraicIndependent L fun i ↦ (1 : L) ⊗ₜ[k] x i := by
  have : (MvPolynomial.aeval fun i ↦ (1 : L) ⊗ₜ[k] x i) =
      (Algebra.TensorProduct.map (AlgHom.id L L) (MvPolynomial.aeval x)).comp
        (MvPolynomial.algebraTensorAlgEquiv k L).symm.toAlgHom := by
    ext i
    simp
  rw [AlgebraicIndependent, this]
  exact (Module.Flat.lTensor_preserves_injective_linearMap (M := L)
    (MvPolynomial.aeval x).toLinearMap hx).comp (AlgEquiv.injective _)

namespace AlgebraicGeometry

universe u

variable {k L : Type u} [Field k] [Field L]

/-- For a field extension `φ : k → L` and an affine open `U` of a scheme `X` over `k`, the
sections of the base change over the preimage of `U` are `L ⊗[k] Γ(X, U)`. -/
lemma isPushout_appLE_pullback_fst (φ : CommRingCat.of k ⟶ .of L) {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) {U : X.Opens} (hU : IsAffineOpen U) :
    letI := p.sectionsAlgebra U
    letI := (pullback.snd p (Spec.map φ)).sectionsAlgebra (pullback.fst p (Spec.map φ) ⁻¹ᵁ U)
    IsPushout φ (CommRingCat.ofHom (algebraMap k Γ(X, U)))
      (CommRingCat.ofHom (algebraMap L Γ(pullback p (Spec.map φ),
        pullback.fst p (Spec.map φ) ⁻¹ᵁ U)))
      ((pullback.fst p (Spec.map φ)).appLE U _ le_rfl) := by
  let := p.sectionsAlgebra U
  let := (pullback.snd p (Spec.map φ)).sectionsAlgebra (pullback.fst p (Spec.map φ) ⁻¹ᵁ U)
  have H := IsPullback.of_hasPullback p (Spec.map φ)
  have hUY : pullback.fst p (Spec.map φ) ⁻¹ᵁ U =
      pullback.fst p (Spec.map φ) ⁻¹ᵁ U ⊓ pullback.snd p (Spec.map φ) ⁻¹ᵁ ⊤ := by simp
  have := isIso_pushoutSection_of_isAffineOpen H (US := ⊤) (UT := ⊤) (by simp) (by simp) hUY
    (isAffineOpen_top _) (isAffineOpen_top _) hU
  refine ((isIso_pushoutSection_iff ..).mp this).flip.of_iso (Scheme.ΓSpecIso _)
    (Scheme.ΓSpecIso _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Scheme.Hom.appLE]
    exact Scheme.ΓSpecIso_naturality φ
  · ext x
    simp [Scheme.Hom.appLE, RingHom.algebraMap_toAlgebra]
    rfl
  · ext x
    simp [Scheme.Hom.appLE, RingHom.algebraMap_toAlgebra]
    rfl
  · simp

end AlgebraicGeometry
