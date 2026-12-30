/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.Normalization
public import MathlibStaging.AlgebraicGeometry.Geometrically.Integral
public import MathlibStaging.AlgebraicGeometry.ProjectiveSpectrum.RegularForms

/-!
# Normalization of projective varieties

TODO
-/

@[expose] public section

open CategoryTheory Limits TensorProduct

/-- If `K` is the fraction field of a domain `A` over a field `k` and `A ⊗[k] L` is a domain,
then so is `K ⊗[k] L`: every element of `K ⊗[k] L` is `(a ⊗ 1)⁻¹ t` for some `t ∈ A ⊗[k] L`. -/
theorem isDomain_tensorProduct_of_isFractionRing {k A K L : Type*} [Field k] [CommRing A]
    [IsDomain A] [Field K] [Field L] [Algebra k A] [Algebra k K] [Algebra k L] [Algebra A K]
    [IsScalarTower k A K] [IsFractionRing A K] [IsDomain (A ⊗[k] L)] : IsDomain (K ⊗[k] L) := by
  let ι : A ⊗[k] L →ₐ[k] K ⊗[k] L :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A K) (AlgHom.id k L)
  have hι : Function.Injective ι :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := L)
      (IsScalarTower.toAlgHom k A K).toLinearMap (IsFractionRing.injective A K)
  have hunit (a : A) (ha : a ≠ 0) : IsUnit (algebraMap A K a ⊗ₜ[k] (1 : L)) :=
    (IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr ha)).map
      (Algebra.TensorProduct.includeLeft (R := k) (S := k) (B := L))
  have hden (z : K ⊗[k] L) : ∃ a : A, a ≠ 0 ∧ ∃ t, ι t = (algebraMap A K a ⊗ₜ[k] 1) * z := by
    induction z using TensorProduct.inductionOn with
    | tmul c l =>
      obtain ⟨⟨x, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors A) c
      refine ⟨s, nonZeroDivisors.ne_zero s.2, x ⊗ₜ l, ?_⟩
      simp only [ι, Algebra.TensorProduct.map_tmul, IsScalarTower.coe_toAlgHom', AlgHom.coe_id,
        id_eq, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [mul_comm, hs]
    | add z w hz hw =>
      obtain ⟨a, ha, t, ht⟩ := hz
      obtain ⟨b, hb, t', ht'⟩ := hw
      refine ⟨a * b, mul_ne_zero ha hb, (b ⊗ₜ 1) * t + (a ⊗ₜ 1) * t', ?_⟩
      simp only [map_add, map_mul, ht, ht', ι, Algebra.TensorProduct.map_tmul,
        IsScalarTower.coe_toAlgHom', AlgHom.coe_id, id_eq, map_mul]
      rw [show (algebraMap A K a * algebraMap A K b) ⊗ₜ[k] (1 : L) =
          (algebraMap A K a ⊗ₜ[k] 1) * (algebraMap A K b ⊗ₜ[k] 1) by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]]
      ring
  have : Nontrivial (K ⊗[k] L) := by
    refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
    exact zero_ne_one (hι (by rw [map_zero, map_one, h]))
  have : NoZeroDivisors (K ⊗[k] L) := by
    refine ⟨fun {z w} hzw ↦ ?_⟩
    obtain ⟨a, ha, t, ht⟩ := hden z
    obtain ⟨b, hb, t', ht'⟩ := hden w
    have : ι (t * t') = 0 := by
      rw [map_mul, ht, ht', mul_mul_mul_comm, hzw, mul_zero]
    rcases mul_eq_zero.mp (hι (this.trans (map_zero ι).symm)) with h | h
    · left
      rw [h, map_zero, eq_comm, (hunit a ha).mul_right_eq_zero] at ht
      exact ht
    · right
      rw [h, map_zero, eq_comm, (hunit b hb).mul_right_eq_zero] at ht'
      exact ht'
  exact NoZeroDivisors.to_isDomain _

namespace AlgebraicGeometry

universe u

variable {k : Type u} [Field k]

/-- If `Spec A` is geometrically integral over a field `k`, then `A ⊗[k] L` is a domain for every
field extension `L` of `k`. -/
lemma GeometricallyIntegral.isDomain_tensorProduct {A : Type u} [CommRing A] [Algebra k A]
    [GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap k A)))]
    (L : Type u) [Field L] [Algebra k L] : IsDomain (A ⊗[k] L) := by
  have : IsIntegral (pullback (Spec.map (CommRingCat.ofHom (algebraMap k A)))
      (Spec.map (CommRingCat.ofHom (algebraMap k L)))) :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)
  have : Nonempty (Spec (.of (A ⊗[k] L))) :=
    ⟨(pullbackSpecIso k A L).hom (Classical.arbitrary _)⟩
  have : IsIntegral (Spec (.of (A ⊗[k] L))) :=
    isIntegral_of_isOpenImmersion (pullbackSpecIso k A L).inv
  exact (affine_isIntegral_iff _).mp this

/-- If `A ⊗[k] L` is a domain for every field extension `L` of a field `k`, then `Spec A` is
geometrically integral over `k`. -/
lemma geometricallyIntegral_SpecMap_of_isDomain {A : Type u} [CommRing A] [Algebra k A]
    (h : ∀ (L : Type u) [Field L] [Algebra k L], IsDomain (A ⊗[k] L)) :
    GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap k A))) := by
  refine ⟨fun L _ y Z fst snd hZ ↦ ?_⟩
  obtain ⟨φ, rfl⟩ : ∃ φ, Spec.map φ = y := ⟨_, Spec.map_preimage y⟩
  let := φ.hom.toAlgebra
  have := h L
  have hZ' : IsPullback fst snd (Spec.map (CommRingCat.ofHom (algebraMap k A)))
      (Spec.map (CommRingCat.ofHom (algebraMap k L))) := hZ
  let e : Z ≅ Spec (.of (A ⊗[k] L)) := hZ'.isoPullback ≪≫ pullbackSpecIso k A L
  have : Nonempty Z := ⟨e.inv (Classical.arbitrary _)⟩
  exact isIntegral_of_isOpenImmersion e.hom

variable {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k))

/-- The structure morphism of the spectrum of the function field of `X` over `Spec k`. -/
lemma fromSpecStalk_genericPoint_comp :
    letI := p.functionFieldAlgebra
    X.fromSpecStalk (genericPoint X) ≫ p =
      Spec.map (CommRingCat.ofHom (algebraMap k X.functionField)) := by
  let := p.functionFieldAlgebra
  rw [← cancel_mono (Spec (.of k)).toSpecΓ, Category.assoc, Scheme.toSpecΓ_naturality,
    ← Category.assoc, Scheme.fromSpecStalk_toSpecΓ, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp,
    ← Spec.map_comp]
  congr 1
  ext x
  simp [RingHom.algebraMap_toAlgebra, Scheme.germToFunctionField]

/-- **The function field of a geometrically integral scheme is geometrically integral.** If `X`
is geometrically integral over `k`, then so is the spectrum of its function field: for every field
extension `L` of `k`, `k(X) ⊗[k] L` is a localization of the domain `Γ(X, V) ⊗[k] L`, for a
nonempty affine open `V`. -/
lemma GeometricallyIntegral.fromSpecStalk_genericPoint [GeometricallyIntegral p] :
    GeometricallyIntegral (X.fromSpecStalk (genericPoint X) ≫ p) := by
  let := p.functionFieldAlgebra
  rw [fromSpecStalk_genericPoint_comp]
  obtain ⟨-, ⟨V, hV, rfl⟩, hξV, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (genericPoint X)) isOpen_univ
  replace hV : IsAffineOpen V := hV
  have : Nonempty V := ⟨⟨_, hξV⟩⟩
  let := p.sectionsAlgebra V
  have := p.isScalarTower_sectionsAlgebra V
  have hV' : hV.fromSpec ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, V))) := by
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec p (isAffineOpen_top _) hV le_top,
      IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
    rfl
  have : Surjective (hV.fromSpec ≫ p) :=
    ⟨fun y ↦ ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  have : GeometricallyIntegral (hV.fromSpec ≫ p) :=
    GeometricallyIntegral.comp_of_isOpenImmersion p hV.fromSpec
  have : GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, V)))) :=
    hV' ▸ this
  have := functionField_isFractionRing_of_isAffineOpen X V hV
  refine geometricallyIntegral_SpecMap_of_isDomain fun L _ _ ↦ ?_
  have := GeometricallyIntegral.isDomain_tensorProduct (k := k) (A := Γ(X, V)) L
  exact isDomain_tensorProduct_of_isFractionRing (A := Γ(X, V))

end AlgebraicGeometry
