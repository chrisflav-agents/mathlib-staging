/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.FiniteGaloisLimit
public import MathlibStaging.AlgebraicGeometry.Group.Cocycle
public import MathlibStaging.AlgebraicGeometry.Group.LimitDescent
public import MathlibStaging.AlgebraicGeometry.Geometrically.Integral
public import MathlibStaging.AlgebraicGeometry.Morphisms.FlatDescent

/-!
# Abelian varieties with a cocycle over a Galois extension come from a finite stage

Let `Ω/K` be a Galois extension (for example `k̄/k` for a perfect field `k`), `X` a qcqs scheme
over `K`, and `ε : X_Ω ⊗ X_Ω ⟶ B` a cocycle with values in an abelian variety `B` over `Ω`. Then
there is a finite Galois subextension `L` with an abelian variety `B_L` over `L`, a group
isomorphism `(B_L)_Ω ≅ B` and a cocycle `ε_L : X_L ⊗ X_L ⟶ B_L` whose base change is `ε`
(`AlgebraicGeometry.Over.exists_isCocycle_of_isGalois`).

The group scheme `B_L` comes from `AlgebraicGeometry.Over.exists_grpObj_of_isLimit` applied to
`Spec Ω = lim Spec L` (`FiniteGaloisIntermediateField.isLimitSpecCone`), `ε_L` from the descent of
morphisms. The cocycle identity, properness and geometric integrality descend along the faithfully
flat `Spec Ω ⟶ Spec L`.

## Main definitions

* `FiniteGaloisIntermediateField.specPullbackIso`: the base change of `X_L` to `Ω` is `X_Ω`.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
  Functor.LaxMonoidal Functor.OplaxMonoidal AlgebraicGeometry
open scoped CategoryTheory.Obj

namespace FiniteGaloisIntermediateField

variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]

/-- The structure morphism `Spec L ⟶ Spec K` of a finite Galois subextension. -/
noncomputable abbrev specToBase (L : FiniteGaloisIntermediateField K Ω) :
    Spec (.of L) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K L))

lemma specCone_π_app_specToBase (L : (FiniteGaloisIntermediateField K Ω)ᵒᵖ) :
    (specCone K Ω).π.app L ≫ specToBase L.unop =
      Spec.map (CommRingCat.ofHom (algebraMap K Ω)) := by
  rw [← Spec.map_comp]
  rfl

lemma specDiagram_map_specToBase {L L' : (FiniteGaloisIntermediateField K Ω)ᵒᵖ} (g : L' ⟶ L) :
    (specDiagram K Ω).map g ≫ specToBase L.unop = specToBase L'.unop := by
  rw [← Spec.map_comp]
  rfl

/-- The base change of `X_L` to `Ω` is `X_Ω`. -/
noncomputable abbrev specPullbackIso (L : (FiniteGaloisIntermediateField K Ω)ᵒᵖ) :
    Over.pullback (specToBase L.unop) ⋙ Over.pullback (X := Spec (.of Ω)) ((specCone K Ω).π.app L) ≅
      Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) :=
  Over.pullbackCompIso _ _ _ (specCone_π_app_specToBase L)

end FiniteGaloisIntermediateField

namespace AlgebraicGeometry

open FiniteGaloisIntermediateField

variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]

set_option backward.isDefEq.respectTransparency false in
/-- **Abelian varieties with a cocycle spread out to a finite Galois stage.** Let `Ω/K` be a
Galois extension, `X` a qcqs scheme over `K` and `ε : X_Ω ⊗ X_Ω ⟶ B` a cocycle with values in an
abelian variety `B` over `Ω`. Then there are a finite Galois subextension `L`, an abelian variety
`B_L` over `L`, a group isomorphism `e : (B_L)_Ω ≅ B` and a cocycle `ε_L : X_L ⊗ X_L ⟶ B_L` whose
base change is `ε` (up to `e` and `(X_L)_Ω ≅ X_Ω`). -/
theorem Over.exists_isCocycle_of_isGalois (X : Over (Spec (.of K))) [QuasiCompact X.hom]
    [QuasiSeparated X.hom] (B : Over (Spec (.of Ω))) [GrpObj B] [IsAbelianVariety B]
    (ε : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).obj X ⊗
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).obj X ⟶ B)
    (hε : IsCocycle ε) :
    ∃ (L : (FiniteGaloisIntermediateField K Ω)ᵒᵖ) (B' : Over (Spec (.of L.unop))) (_ : GrpObj B')
      (e : (Over.pullback (X := Spec (.of Ω)) ((specCone K Ω).π.app L)).obj B' ≅ B)
      (ε' : (Over.pullback (specToBase L.unop)).obj X ⊗ (Over.pullback (specToBase L.unop)).obj X ⟶
        B'),
      IsAbelianVariety B' ∧ IsMonHom e.hom ∧ IsCocycle ε' ∧
        Functor.LaxMonoidal.μ (Over.pullback (X := Spec (.of Ω)) ((specCone K Ω).π.app L)) _ _ ≫
          (Over.pullback (X := Spec (.of Ω)) ((specCone K Ω).π.app L)).map ε' ≫ e.hom =
          ((specPullbackIso L).hom.app X ⊗ₘ (specPullbackIso L).hom.app X) ≫ ε := by
  have hc := isLimitSpecCone K Ω
  have : CompactSpace B.left := QuasiCompact.compactSpace_of_compactSpace B.hom
  have : QuasiSeparatedSpace B.left := quasiSeparatedSpace_of_quasiSeparated B.hom
  obtain ⟨L₁, B₁, _, e₁, he₁, -, -, hB₁⟩ := Over.exists_grpObj_of_isLimit hc B
  -- Descend `ε` to a stage `L`.
  let P₁ := Over.pullback (X := (specCone K Ω).pt) ((specCone K Ω).π.app L₁)
  let Z := (Over.pullback (specToBase L₁.unop)).obj X
  have : QuasiCompact Z.hom := by dsimp [Z]; infer_instance
  have : QuasiSeparated Z.hom := by dsimp [Z]; infer_instance
  let γ₁ := (specPullbackIso L₁).app X
  obtain ⟨L, g, ψ, hψ⟩ := (Over.exists_pullback_map_comp_eq_of_isLimit (specCone K Ω) hc
    (X := Z ⊗ Z) (Y := B₁) (δ P₁ Z Z ≫ (γ₁.hom ⊗ₘ γ₁.hom) ≫ ε ≫ e₁.inv)).exists_of
  let Qg := Over.pullback ((specDiagram K Ω).map g)
  let Pₗ := Over.pullback (X := (specCone K Ω).pt) ((specCone K Ω).π.app L)
  let α := Over.pullbackπIso (specCone K Ω) g
  let θ : Qg.obj Z ≅ (Over.pullback (specToBase L.unop)).obj X :=
    (Over.pullbackCompIso _ _ _ (specDiagram_map_specToBase g)).app X
  let ε' := (θ.inv ⊗ₘ θ.inv) ≫ Functor.LaxMonoidal.μ Qg Z Z ≫ ψ
  -- The base change of `ε'` is `ε`.
  have KI : Pₗ.map θ.inv ≫ α.hom.app Z ≫ γ₁.hom = (specPullbackIso L).hom.app X :=
    Over.pullback_map_pullbackCompIso_inv_app_comp _ _ _ ((specCone K Ω).w g)
      (specDiagram_map_specToBase g) (specCone_π_app_specToBase L) (specCone_π_app_specToBase L₁) X
  have T : Functor.LaxMonoidal.μ Pₗ _ _ ≫ Pₗ.map (θ.inv ⊗ₘ θ.inv) ≫
      Pₗ.map (Functor.LaxMonoidal.μ Qg Z Z) ≫ α.hom.app (Z ⊗ Z) ≫ δ P₁ Z Z ≫
        (γ₁.hom ⊗ₘ γ₁.hom) =
      ((specPullbackIso L).hom.app X ⊗ₘ (specPullbackIso L).hom.app X) := by
    rw [← KI]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, tensorHom_fst, Functor.OplaxMonoidal.δ_fst_assoc, P₁, α, Pₗ, Qg]
      rw [← NatTrans.naturality_assoc, Functor.comp_map, ← Functor.map_comp_assoc,
        ← Functor.map_comp_assoc]
      simp only [Category.assoc, Functor.Monoidal.μ_fst]
      rw [tensorHom_fst, Functor.map_comp, Category.assoc, Functor.Monoidal.μ_fst_assoc]
      rfl
    · simp only [Category.assoc, tensorHom_snd, Functor.OplaxMonoidal.δ_snd_assoc, P₁, α, Pₗ, Qg]
      rw [← NatTrans.naturality_assoc, Functor.comp_map, ← Functor.map_comp_assoc,
        ← Functor.map_comp_assoc]
      simp only [Category.assoc, Functor.Monoidal.μ_snd]
      rw [tensorHom_snd, Functor.map_comp, Category.assoc, Functor.Monoidal.μ_snd_assoc]
      rfl
  let e : Pₗ.obj (Qg.obj B₁) ≅ B := α.app B₁ ≪≫ e₁
  have hcompat : Functor.LaxMonoidal.μ Pₗ _ _ ≫ Pₗ.map ε' ≫ e.hom =
      ((specPullbackIso L).hom.app X ⊗ₘ (specPullbackIso L).hom.app X) ≫ ε := by
    simp only [e, ε', Iso.trans_hom, Iso.app_hom, Functor.map_comp, Category.assoc]
    simp only [Pₗ, α] at T ⊢
    rw [reassoc_of% hψ, Iso.inv_hom_id, Category.comp_id, ← T]
    simp only [Category.assoc]
  -- The group isomorphism.
  have : IsMonHom (show Pₗ.obj (Qg.obj B₁) ⟶ P₁.obj B₁ from α.hom.app B₁) :=
    Functor.IsGrpObjInduced.isMonHom_app α.hom
    ((Functor.isGrpObjInduced_grpObjObj Qg B₁).comp Pₗ) (Functor.isGrpObjInduced_grpObjObj _ B₁)
  have he : IsMonHom e.hom :=
    inferInstanceAs (IsMonHom ((show Pₗ.obj (Qg.obj B₁) ⟶ P₁.obj B₁ from α.hom.app B₁) ≫ e₁.hom))
  have : IsMonHom e.inv := inferInstance
  -- The cocycle identity descends.
  have hε' : IsCocycle ε' := by
    refine IsCocycle.of_pullback ((specCone K Ω).π.app L) ?_
    have : Functor.LaxMonoidal.μ Pₗ _ _ ≫ Pₗ.map ε' =
        (((specPullbackIso L).hom.app X ⊗ₘ (specPullbackIso L).hom.app X) ≫ ε) ≫ e.inv := by
      rw [← hcompat, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hγ : IsCocycle (((specPullbackIso L).hom.app X ⊗ₘ (specPullbackIso L).hom.app X) ≫ ε) :=
      fun _ x y z ↦ by
        simpa only [Category.assoc, CartesianMonoidalCategory.lift_map_assoc] using
          hε (x ≫ _) (y ≫ _) (z ≫ _)
    exact this ▸ hγ.comp e.inv
  -- Properness and geometric integrality descend along `Spec Ω ⟶ Spec L`.
  have sq : IsPullback B.hom (e.inv.left ≫ pullback.fst (Qg.obj B₁).hom ((specCone K Ω).π.app L))
      ((specCone K Ω).π.app L) (Qg.obj B₁).hom :=
    (IsPullback.of_hasPullback (Qg.obj B₁).hom ((specCone K Ω).π.app L)).flip.of_iso
      ((Over.forget _).mapIso e) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp; rfl) (by simp [← Over.comp_left_assoc]) (by simp)
      (by simp)
  have h₁ : Surjective ((specCone K Ω).π.app L) :=
    inferInstanceAs (Surjective (Spec.map (CommRingCat.ofHom (algebraMap L.unop Ω))))
  have h₂ : QuasiCompact ((specCone K Ω).π.app L) :=
    inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap L.unop Ω))))
  have hι : (surjective ⊓ flat ⊓ @QuasiCompact) ((specCone K Ω).π.app L) :=
    ⟨⟨h₁, inferInstance⟩, h₂⟩
  have hAV : IsAbelianVariety (Qg.obj B₁) := by
    have : IsSeparated (Qg.obj B₁).hom :=
      MorphismProperty.of_isPullback_of_descendsAlong (P := @IsSeparated) sq hι inferInstance
    have : UniversallyClosed (Qg.obj B₁).hom :=
      MorphismProperty.of_isPullback_of_descendsAlong (P := @UniversallyClosed) sq hι inferInstance
    have : LocallyOfFiniteType (Qg.obj B₁).hom :=
      MorphismProperty.of_isPullback_of_descendsAlong (P := @LocallyOfFiniteType) sq hι
        inferInstance
    exact ⟨(⟨⟩ : IsProper _), GeometricallyIntegral.of_isPullback_spec sq.flip⟩
  exact ⟨L, Qg.obj B₁, inferInstance, e, ε', hAV, he, hε', hcompat⟩

end AlgebraicGeometry
