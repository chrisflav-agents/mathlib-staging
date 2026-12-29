/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.AlgClosed.AlbaneseGalois
public import MathlibStaging.AlgebraicGeometry.Group.FiniteGaloisLimit

/-!
# Base change of the Albanese variety along Galois extensions

Let `Ω/K` be a Galois extension, for example `k̄/k` for a perfect field `k`. If `X_L` has an
Albanese cocycle for every finite Galois subextension `L`, then the base change to `Ω` of an
Albanese cocycle of `X` is an Albanese cocycle of `X_Ω`
(`AlgebraicGeometry.IsAlbaneseCocycle.pullback_of_isGalois_of_forall`).

A cocycle `ε : X_Ω ⊗ X_Ω ⟶ B` into an abelian variety comes from a cocycle `ε_L` over a finite
Galois subextension `L` (`AlgebraicGeometry.Over.exists_isCocycle_of_isGalois`), which factors
through the Albanese cocycle of `X_L`, the base change of the one of `X`
(`AlgebraicGeometry.IsAlbaneseCocycle.pullback_of_isGalois`). Uniqueness holds since the base
change of an Albanese cocycle is generating.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
  Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry

open FiniteGaloisIntermediateField

variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω] {X : Over (Spec (.of K))}

/-- **Base change of the Albanese variety along Galois extensions.** Let `Ω/K` be a Galois
extension such that `X_L` has an Albanese cocycle for every finite Galois subextension `L`. Then
the base change `δ_Ω` of an Albanese cocycle `δ : X ⊗ X ⟶ A` of `X` is an Albanese cocycle of
`X_Ω`. -/
theorem IsAlbaneseCocycle.pullback_of_isGalois_of_forall [Nonempty X.left]
    [GeometricallyIntegral X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [QuasiSeparated X.hom] {A : Over (Spec (.of K))} [GrpObj A] {δ : X ⊗ X ⟶ A}
    (hδ : IsAlbaneseCocycle δ)
    (hL : ∀ L : FiniteGaloisIntermediateField K Ω, ∃ (A' : Over (Spec (.of L))) (_ : GrpObj A')
      (δ' : (Over.pullback (specToBase L)).obj X ⊗ (Over.pullback (specToBase L)).obj X ⟶ A'),
        IsAlbaneseCocycle δ') :
    IsAlbaneseCocycle
      (Functor.LaxMonoidal.μ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))) X X ≫
        (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).map δ) := by
  have := hδ.isAbelianVariety
  refine ⟨inferInstance, hδ.isCocycle.pullback _, fun B _ _ ε hε ↦ ?_⟩
  obtain ⟨L, B', _, e, ε', hAV, he, hε', hc⟩ := Over.exists_isCocycle_of_isGalois X B ε hε
  have := hAV
  obtain ⟨A', _, δ', hδ'⟩ := hL L.unop
  obtain ⟨φL, ⟨hφL, hφLε⟩, -⟩ := (hδ.pullback_of_isGalois hδ').existsUnique B' ε' hε'
  let 𝔅L := Over.pullback (specToBase L.unop)
  let 𝔅Ω := Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))
  let Pₗ := Over.pullback (X := Spec (.of Ω)) ((specCone K Ω).π.app L)
  let ξ := specPullbackIso L
  have : IsMonHom (show 𝔅Ω.obj A ⟶ Pₗ.obj (𝔅L.obj A) from ξ.inv.app A) :=
    Functor.IsGrpObjInduced.isMonHom_app ξ.inv (Functor.isGrpObjInduced_grpObjObj 𝔅Ω A)
      ((Functor.isGrpObjInduced_grpObjObj 𝔅L A).comp Pₗ)
  let φ : 𝔅Ω.obj A ⟶ B := ξ.inv.app A ≫ Pₗ.map φL ≫ e.hom
  have hφ : IsMonHom φ := inferInstanceAs (IsMonHom
    ((show 𝔅Ω.obj A ⟶ Pₗ.obj (𝔅L.obj A) from ξ.inv.app A) ≫ Pₗ.map φL ≫ e.hom))
  -- The base change of `δ` is the base change of `δ_L`.
  have key : Functor.LaxMonoidal.μ 𝔅Ω X X ≫ 𝔅Ω.map δ ≫ ξ.inv.app A =
      (ξ.inv.app X ⊗ₘ ξ.inv.app X) ≫ Functor.LaxMonoidal.μ Pₗ _ _ ≫
        Pₗ.map (Functor.LaxMonoidal.μ 𝔅L X X ≫ 𝔅L.map δ) := by
    rw [← cancel_epi (ξ.hom.app X ⊗ₘ ξ.hom.app X), tensorHom_comp_tensorHom_assoc]
    simp only [Iso.hom_inv_id_app, id_tensorHom_id, Category.id_comp]
    rw [← NatTrans.IsMonoidal.tensor_assoc (τ := ξ.hom)]
    simp only [𝔅Ω, 𝔅L, Pₗ]
    rw [← NatTrans.naturality_assoc, Iso.hom_inv_id_app, Category.comp_id,
      Functor.LaxMonoidal.comp_μ]
    simp
  have hφLε' : (Functor.LaxMonoidal.μ 𝔅L X X ≫ 𝔅L.map δ) ≫ φL = ε' := hφLε
  have hφε : (Functor.LaxMonoidal.μ 𝔅Ω X X ≫ 𝔅Ω.map δ) ≫ φ = ε := by
    simp only [φ, Category.assoc]
    rw [reassoc_of% key, ← Functor.map_comp_assoc, hφLε', hc, tensorHom_comp_tensorHom_assoc]
    simp only [ξ, Iso.inv_hom_id_app, id_tensorHom_id, Category.id_comp]
  refine ⟨φ, ⟨hφ, hφε⟩, fun φ' ⟨_, hφ'⟩ ↦ ?_⟩
  -- Uniqueness: the base change of an Albanese cocycle is generating.
  exact (Over.isGenerating_μ_pullback_map _ hδ.isGenerating).hom_ext
    (IsTranslatedHom.of_isMonHom φ') (IsTranslatedHom.of_isMonHom φ) (hφ'.trans hφε.symm)

end AlgebraicGeometry
