/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.FieldTheory.Galois.Descent
public import MathlibStaging.AlgebraicGeometry.EffectiveDescent.Affine

/-!
# Examples of Galois descent

Usage examples (tests) for `MathlibStaging.FieldTheory.Galois.Descent`.
-/

noncomputable section

universe u

open TensorProduct CategoryTheory

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- For a finite Galois extension, `L ⊗[K] L` splits as a product of copies of `L` indexed by
the Galois group. -/
example : L ⊗[K] L ≃ₐ[L] (Gal(L/K) → L) :=
  IsGaloisGroup.tensorProductEquivPi _ K L

example (x y : L) (σ : Gal(L/K)) : IsGaloisGroup.tensorProductEquivPi _ K L (x ⊗ₜ y) σ = x * σ y :=
  by simp

/-- Speiser's lemma for the Galois group acting on `L` itself: `L ⊗[K] L^G ≃ L`. -/
example : L ⊗[K] FixedPoints.submodule K L Gal(L/K) ≃ₗ[L] L :=
  IsGaloisGroup.fixedPointsEquiv _

/-- Speiser's lemma for an arbitrary (possibly infinite-dimensional) `L`-vector space with a
semilinear action of the Galois group. -/
example {V : Type*} [AddCommGroup V] [Module K V] [Module L V] [IsScalarTower K L V]
    [DistribMulAction Gal(L/K) V] [SMulDistribClass Gal(L/K) L V] [SMulCommClass Gal(L/K) K V] :
    IsBaseChange L (FixedPoints.submodule K V Gal(L/K)).subtype :=
  IsGaloisGroup.isBaseChange_fixedPoints _

/-- Galois descent in the other direction: a `K`-vector space `N` is the space of invariants of
`L ⊗[K] N`. -/
example (N : Type*) [AddCommGroup N] [Module K N] :
    N ≃ₗ[K] FixedPoints.submodule K (L ⊗[K] N) Gal(L/K) :=
  IsGaloisGroup.fixedPointsBaseChangeEquiv _ K L N

/-- Equivariant maps descend, `K`-linearly. -/
example {V V' : Type*} [AddCommGroup V] [Module K V] [Module L V] [IsScalarTower K L V]
    [DistribMulAction Gal(L/K) V] [SMulDistribClass Gal(L/K) L V] [SMulCommClass Gal(L/K) K V]
    [AddCommGroup V'] [Module K V'] [Module L V'] [IsScalarTower K L V']
    [DistribMulAction Gal(L/K) V'] [SMulDistribClass Gal(L/K) L V']
    [SMulCommClass Gal(L/K) K V'] :
    LinearMap.equivariantSubmodule Gal(L/K) K L V V' ≃ₗ[K]
      (FixedPoints.submodule K V Gal(L/K) →ₗ[K] FixedPoints.submodule K V' Gal(L/K)) :=
  IsGaloisGroup.equivariantEquiv _

/-- The coaction of the descent datum attached to a semilinear action: applying `σ ⊗ id` and
multiplying out gives `σ • v`, and this characterises it. -/
example {V : Type*} [AddCommGroup V] [Module K V] [Module L V] [IsScalarTower K L V]
    [DistribMulAction Gal(L/K) V] [SMulDistribClass Gal(L/K) L V] [SMulCommClass Gal(L/K) K V]
    (σ : Gal(L/K)) (v : V) :
    Module.DescentDatum.smulMap K L V ((MulSemiringAction.toAlgHom K L σ).toLinearMap.rTensor V
      ((IsGaloisGroup.descentDatum Gal(L/K) (K := K) (L := L) (V := V)).coaction v)) = σ • v :=
  IsGaloisGroup.smulMap_rTensor_descentDatum_coaction _ σ v

/-- Equivariant algebra maps descend. -/
example {A A' : Type*} [Ring A] [Algebra L A] [Algebra K A] [IsScalarTower K L A]
    [MulSemiringAction Gal(L/K) A] [SMulDistribClass Gal(L/K) L A] [SMulCommClass Gal(L/K) K A]
    [Ring A'] [Algebra L A'] [Algebra K A'] [IsScalarTower K L A']
    [MulSemiringAction Gal(L/K) A'] [SMulDistribClass Gal(L/K) L A']
    [SMulCommClass Gal(L/K) K A'] :
    {f : A →ₐ[L] A' // ∀ (σ : Gal(L/K)) a, f (σ • a) = σ • f a} ≃
      (FixedPoints.subalgebra K A Gal(L/K) →ₐ[K] FixedPoints.subalgebra K A' Gal(L/K)) :=
  IsGaloisGroup.equivariantAlgEquiv _

/-- A finite group acting faithfully on a field, with its fixed field. -/
example (G F : Type*) [Group G] [Finite G] [Field F] [MulSemiringAction G F] [FaithfulSMul G F] :
    F ⊗[FixedPoints.subfield G F] F ≃ₐ[F] (G → F) :=
  IsGaloisGroup.tensorProductEquivPi G _ F

/-- Galois descent of commutative algebras, and the resulting pullback square of affine schemes:
`Spec A` is the base change of `Spec A^G` along `Spec L ⟶ Spec K`. -/
example {A : Type*} [CommRing A] [Algebra L A] [Algebra K A] [IsScalarTower K L A]
    [MulSemiringAction Gal(L/K) A] [SMulDistribClass Gal(L/K) L A]
    [SMulCommClass Gal(L/K) K A] :
    Algebra.IsPushout K L (FixedPoints.subalgebra K A Gal(L/K)) A :=
  IsGaloisGroup.isPushout_fixedPoints _ A

example {A : Type u} [CommRing A] [Algebra L A] [Algebra K A] [IsScalarTower K L A]
    [MulSemiringAction Gal(L/K) A] [SMulDistribClass Gal(L/K) L A]
    [SMulCommClass Gal(L/K) K A] :
    IsPullback (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap L A)))
      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap
        (IsGaloisGroup.algebraDescentDatum Gal(L/K) (K := K) (L := L) (A := A)).descent A)))
      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap K L)))
      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap K
        (IsGaloisGroup.algebraDescentDatum Gal(L/K) (K := K) (L := L) (A := A)).descent))) :=
  AlgebraicGeometry.isPullback_spec_descent _

end
