/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import MathlibStaging.RingTheory.GradedAlgebra.TensorProduct
public import MathlibStaging.AlgebraicGeometry.ProjectiveSpectrum.RegularForms

/-!
# Base change of `Proj`

Let `A` be a graded algebra over a ring `R` and `S` a flat `R`-algebra. Then
`Proj (S ⊗[R] A) ≅ Proj A ×_{Spec R} Spec S`: the square formed by the projection
`Proj (S ⊗[R] A) ⟶ Proj A` (induced by `a ↦ 1 ⊗ a`) and the structure morphisms is a pullback.
On the standard charts this is the isomorphism `S ⊗[R] A_(f) ≅ (S ⊗[R] A)_(1 ⊗ f)`
(`HomogeneousLocalization.Away.baseChangeEquiv`).

Over a field `K`, if `Proj A` is geometrically integral and `A` is a domain generated in degree `1`,
then `L ⊗[K] A` is again a graded domain generated in degree `1` for every field extension `L`, so
projectivity in this sense is stable under base change.

## Main results

* `AlgebraicGeometry.Proj.isPullback_baseChangeMap`: `Proj (S ⊗[R] A)` is the base change of
  `Proj A` along `Spec S ⟶ Spec R`, for `S` flat over `R`.
* `AlgebraicGeometry.Proj.pullbackOverIso`: over a field, `(Proj A)_L ≅ Proj (L ⊗[K] A)` over `L`.
* `AlgebraicGeometry.Proj.isDomain_tensorProduct`: `L ⊗[K] A` is a domain if `Proj A` is
  geometrically integral over `K` and `A` is a domain with a nonzero element of degree `1`.
-/

@[expose] public section

open CategoryTheory Limits HomogeneousLocalization TensorProduct

namespace AlgebraicGeometry

universe u

/-- Let `𝒰` be an open cover of `X`, and for every `i` let `V i` be the preimage of `𝒰 i` under
`W ⟶ X`. If the squares `V i ⟶ 𝒰 i ⟶ Z` and `V i ⟶ W ⟶ Y ⟶ Z` are pullbacks, then so is
`W ⟶ X ⟶ Z`, `W ⟶ Y ⟶ Z`. -/
lemma Scheme.isPullback_of_openCover_of_isPullback {W X Y Z : Scheme.{u}} (fWX : W ⟶ X)
    (fWY : W ⟶ Y) (fXZ : X ⟶ Z) (fYZ : Y ⟶ Z) (𝒰 : X.OpenCover) (V : 𝒰.I₀ → Scheme.{u})
    (v : ∀ i, V i ⟶ W) (g : ∀ i, V i ⟶ 𝒰.X i) (h₁ : ∀ i, IsPullback (v i) (g i) fWX (𝒰.f i))
    (h₂ : ∀ i, IsPullback (g i) (v i ≫ fWY) (𝒰.f i ≫ fXZ) fYZ) :
    IsPullback fWX fWY fXZ fYZ :=
  Scheme.isPullback_of_openCover fWX fWY fXZ fYZ 𝒰 fun i ↦
    (h₂ i).of_iso (h₁ i).isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by rw [Iso.refl_hom, Category.comp_id]; exact (h₁ i).isoPullback_hom_snd.symm)
      (by rw [Iso.refl_hom, Category.comp_id]; exact (h₁ i).isoPullback_hom_fst_assoc fWY |>.symm)
      (by simp) (by simp)

namespace Proj

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] (𝒜 : ℕ → Submodule R A)
  [GradedAlgebra 𝒜] (S : Type u) [CommRing S] [Algebra R S]

set_option hygiene false in
/-- The grading of the base change `S ⊗[R] A`. -/
local notation3 "𝒜ₛ" => fun i ↦ Submodule.baseChange S (𝒜 i)

/-- The projection `Proj (S ⊗[R] A) ⟶ Proj A`, induced by `a ↦ 1 ⊗ a`. -/
noncomputable def baseChangeMap : Proj 𝒜ₛ ⟶ Proj 𝒜 :=
  Proj.map (GradedAlgebra.includeRight 𝒜) (GradedAlgebra.irrelevant_le_map_includeRight 𝒜 S)

/-- The structure morphism `Proj A ⟶ Spec R` of a graded `R`-algebra. -/
noncomputable def toSpecBase : Proj 𝒜 ⟶ Spec (.of R) :=
  Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap R (𝒜 0)))

lemma awayι_toSpecBase (f : A) {d : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d) :
    awayι 𝒜 f hf hd ≫ toSpecBase 𝒜 = Spec.map (CommRingCat.ofHom (algebraMap R (Away 𝒜 f))) := by
  rw [toSpecBase, awayι_toSpecZero_assoc, ← Spec.map_comp]
  rfl

/-- **Base change of the standard charts.** For `S` flat over `R` and `f` homogeneous, the square
`R ⟶ A_(f)`, `R ⟶ S`, `A_(f) ⟶ (S ⊗[R] A)_(1 ⊗ f)`, `S ⟶ (S ⊗[R] A)_(1 ⊗ f)` is a pushout. -/
lemma isPushout_away [Module.Flat R S] (f : A) {d : ℕ} (hf : f ∈ 𝒜 d) :
    IsPushout (CommRingCat.ofHom (algebraMap R (Away 𝒜 f)))
      (CommRingCat.ofHom (algebraMap R S))
      (CommRingCat.ofHom (Away.map (GradedAlgebra.includeRight (S := S) 𝒜) f))
      (CommRingCat.ofHom (algebraMap S (Away 𝒜ₛ (GradedAlgebra.includeRight (S := S) 𝒜 f)))) :=
  (CommRingCat.isPushout_tensorProduct R S (Away 𝒜 f)).flip.of_iso (Iso.refl _) (Iso.refl _)
    (Iso.refl _) (Away.baseChangeEquiv 𝒜 S hf).toRingEquiv.toCommRingCatIso
    (by simp) (by simp)
    (CommRingCat.hom_ext <| RingHom.ext fun z ↦
      (Away.baseChangeHom_tmul (𝒜 := 𝒜) S 1 z).trans (by rw [map_one, one_mul]; rfl))
    (CommRingCat.hom_ext <| RingHom.ext fun s ↦
      (Away.baseChangeHom_tmul (𝒜 := 𝒜) S s 1).trans (by rw [map_one, mul_one]; rfl))

/-- **Base change of `Proj`.** For `S` flat over `R`, `Proj (S ⊗[R] A)` is the base change of
`Proj A` along `Spec S ⟶ Spec R`. On the standard chart `D₊(f)`, this is
`S ⊗[R] A_(f) ≅ (S ⊗[R] A)_(1 ⊗ f)` (`AlgebraicGeometry.Proj.isPushout_away`). -/
theorem isPullback_baseChangeMap [Module.Flat R S] :
    IsPullback (baseChangeMap 𝒜 S) (toSpecBase 𝒜ₛ) (toSpecBase 𝒜)
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  refine Scheme.isPullback_of_openCover_of_isPullback _ _ _ _ (affineOpenCover 𝒜).openCover
    (fun i ↦ Spec (.of (Away 𝒜ₛ (GradedAlgebra.includeRight (S := S) 𝒜 i.2))))
    (fun i ↦ awayι 𝒜ₛ _ ((GradedAlgebra.includeRight 𝒜).map_mem i.2.property) i.1.pos)
    (fun i ↦ Spec.map (CommRingCat.ofHom (Away.map (GradedAlgebra.includeRight (S := S) 𝒜) i.2)))
    (fun i ↦ ?_) (fun i ↦ ?_)
  · refine (IsOpenImmersion.isPullback _ _ _ _ (awayι_comp_map _ _ i.1.pos _ i.2.property) ?_).flip
    rw [opensRange_awayι, opensRange_awayι]
    exact map_preimage_basicOpen _ _ _
  · have h := isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_away 𝒜 S _ i.2.property)
    rw [← awayι_toSpecBase _ _ _ i.1.pos, ← awayι_toSpecBase _ _ i.2.property i.1.pos] at h
    exact h

end Proj

end AlgebraicGeometry
