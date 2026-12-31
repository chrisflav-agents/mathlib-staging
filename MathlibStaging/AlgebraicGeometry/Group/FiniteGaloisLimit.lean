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
# Abelian varieties with a cocycle over an algebraic extension come from a finite stage

Let `Ω/K` be a field extension, `X` a qcqs scheme over `K`, and `ε : X_Ω ⊗ X_Ω ⟶ B` a cocycle with
values in an abelian variety `B` over `Ω`. If `Ω` is the union of a directed family of
intermediate fields `E i`, then there is an index `i` with an abelian variety `B_i` over `E i`, a
group isomorphism `(B_i)_Ω ≅ B` and a cocycle `ε_i : X_{E i} ⊗ X_{E i} ⟶ B_i` whose base change is
`ε` (`AlgebraicGeometry.Over.exists_isCocycle_of_directed`). In particular, this holds for a finite
Galois subextension if `Ω/K` is Galois (`AlgebraicGeometry.Over.exists_isCocycle_of_isGalois`), and
for a finite subextension if `Ω/K` is algebraic
(`AlgebraicGeometry.Over.exists_isCocycle_of_isAlgebraic`).

The group scheme `B_i` comes from `AlgebraicGeometry.Over.exists_grpObj_of_isLimit` applied to
`Spec Ω = lim Spec (E i)` (`IntermediateField.isLimitSpecCone`), `ε_i` from the descent of
morphisms. The cocycle identity, properness and geometric integrality descend along the faithfully
flat `Spec Ω ⟶ Spec (E i)`.

## Main definitions

* `IntermediateField.specPullbackIso`: the base change of `X_{E i}` to `Ω` is `X_Ω`.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
  Functor.LaxMonoidal Functor.OplaxMonoidal AlgebraicGeometry
open scoped CategoryTheory.Obj

namespace IntermediateField

variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]

/-- The structure morphism `Spec E ⟶ Spec K` of an intermediate field. -/
noncomputable abbrev specToBase (E : IntermediateField K Ω) : Spec (.of E) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K E))

variable {I : Type u} [Preorder I] (L : I →o IntermediateField K Ω)

lemma specCone_π_app_specToBase (i : Iᵒᵖ) :
    (specCone L).π.app i ≫ specToBase (L i.unop) =
      Spec.map (CommRingCat.ofHom (algebraMap K Ω)) := by
  rw [← Spec.map_comp]
  rfl

lemma specDiagram_map_specToBase {i j : Iᵒᵖ} (g : j ⟶ i) :
    (specDiagram L).map g ≫ specToBase (L i.unop) = specToBase (L j.unop) := by
  rw [← Spec.map_comp]
  rfl

/-- The base change of `X_{L i}` to `Ω` is `X_Ω`. -/
noncomputable abbrev specPullbackIso (i : Iᵒᵖ) :
    Over.pullback (specToBase (L i.unop)) ⋙
        Over.pullback (X := Spec (.of Ω)) ((specCone L).π.app i) ≅
      Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) :=
  Over.pullbackCompIso _ _ _ (specCone_π_app_specToBase L i)

end IntermediateField

namespace FiniteGaloisIntermediateField

variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]

/-- The structure morphism `Spec L ⟶ Spec K` of a finite Galois subextension. -/
noncomputable abbrev specToBase (L : FiniteGaloisIntermediateField K Ω) :
    Spec (.of L) ⟶ Spec (.of K) :=
  IntermediateField.specToBase (L : IntermediateField K Ω)

/-- The base change of `X_L` to `Ω` is `X_Ω`. -/
noncomputable abbrev specPullbackIso (L : (FiniteGaloisIntermediateField K Ω)ᵒᵖ) :
    Over.pullback (specToBase L.unop) ⋙ Over.pullback (X := Spec (.of Ω)) ((specCone K Ω).π.app L) ≅
      Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) :=
  IntermediateField.specPullbackIso (toIntermediateFieldHom K Ω) L

end FiniteGaloisIntermediateField

namespace AlgebraicGeometry

open IntermediateField

variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]

/-- **Abelian varieties with a cocycle spread out to a stage of a directed system of subfields.**
Let `Ω/K` be a field extension, `E i` a directed family of intermediate fields whose union is `Ω`,
`X` a qcqs scheme over `K` and `ε : X_Ω ⊗ X_Ω ⟶ B` a cocycle with values in an abelian variety `B`
over `Ω`. Then there are an index `i`, an abelian variety `B_i` over `E i`, a group isomorphism
`e : (B_i)_Ω ≅ B` and a cocycle `ε_i : X_{E i} ⊗ X_{E i} ⟶ B_i` whose base change is `ε` (up to `e`
and `(X_{E i})_Ω ≅ X_Ω`). -/
theorem Over.exists_isCocycle_of_directed {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
    [Nonempty I] (E : I →o IntermediateField K Ω) (hE : ∀ x : Ω, ∃ i, x ∈ E i)
    (X : Over (Spec (.of K))) [QuasiCompact X.hom]
    [QuasiSeparated X.hom] (B : Over (Spec (.of Ω))) [GrpObj B] [IsAbelianVariety B]
    (ε : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).obj X ⊗
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).obj X ⟶ B)
    (hε : IsCocycle ε) :
    ∃ (i : Iᵒᵖ) (B' : Over (Spec (.of (E i.unop)))) (_ : GrpObj B')
      (e : (Over.pullback (X := Spec (.of Ω)) ((specCone E).π.app i)).obj B' ≅ B)
      (ε' : (Over.pullback (specToBase (E i.unop))).obj X ⊗
        (Over.pullback (specToBase (E i.unop))).obj X ⟶ B'),
      IsAbelianVariety B' ∧ IsMonHom e.hom ∧ IsCocycle ε' ∧
        Functor.LaxMonoidal.μ (Over.pullback (X := Spec (.of Ω)) ((specCone E).π.app i)) _ _ ≫
          (Over.pullback (X := Spec (.of Ω)) ((specCone E).π.app i)).map ε' ≫ e.hom =
          ((specPullbackIso E i).hom.app X ⊗ₘ (specPullbackIso E i).hom.app X) ≫ ε := by
  have hc := isLimitSpecCone E hE
  obtain ⟨L₁, B₁, _, e₁, he₁, -, -, hB₁⟩ := Over.exists_grpObj_of_isLimit hc B
  -- Descend `ε` to a stage `L`.
  let P₁ := Over.pullback (X := (specCone E).pt) ((specCone E).π.app L₁)
  let Z := (Over.pullback (specToBase (E L₁.unop))).obj X
  have : QuasiCompact Z.hom := by dsimp [Z]; infer_instance
  have : QuasiSeparated Z.hom := by dsimp [Z]; infer_instance
  let γ₁ := (specPullbackIso E L₁).app X
  obtain ⟨L, g, ψ, hψ⟩ := (Over.exists_pullback_map_comp_eq_of_isLimit (specCone E) hc
    (X := Z ⊗ Z) (Y := B₁) (δ P₁ Z Z ≫ (γ₁.hom ⊗ₘ γ₁.hom) ≫ ε ≫ e₁.inv)).exists_of
  let Qg := Over.pullback ((specDiagram E).map g)
  let Pₗ := Over.pullback (X := (specCone E).pt) ((specCone E).π.app L)
  let α := Over.pullbackπIso (specCone E) g
  let θ : Qg.obj Z ≅ (Over.pullback (specToBase (E L.unop))).obj X :=
    (Over.pullbackCompIso _ _ _ (specDiagram_map_specToBase E g)).app X
  let ε' := (θ.inv ⊗ₘ θ.inv) ≫ Functor.LaxMonoidal.μ Qg Z Z ≫ ψ
  -- The base change of `ε'` is `ε`.
  have KI : Pₗ.map θ.inv ≫ α.hom.app Z ≫ γ₁.hom = (specPullbackIso E L).hom.app X :=
    Over.pullback_map_pullbackCompIso_inv_app_comp _ _ _ ((specCone E).w g)
      (specDiagram_map_specToBase E g) (specCone_π_app_specToBase E L)
      (specCone_π_app_specToBase E L₁) X
  have T : Functor.LaxMonoidal.μ Pₗ _ _ ≫ Pₗ.map (θ.inv ⊗ₘ θ.inv) ≫
      Pₗ.map (Functor.LaxMonoidal.μ Qg Z Z) ≫ α.hom.app (Z ⊗ Z) ≫ δ P₁ Z Z ≫
        (γ₁.hom ⊗ₘ γ₁.hom) =
      ((specPullbackIso E L).hom.app X ⊗ₘ (specPullbackIso E L).hom.app X) := by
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
      ((specPullbackIso E L).hom.app X ⊗ₘ (specPullbackIso E L).hom.app X) ≫ ε := by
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
    refine IsCocycle.of_pullback ((specCone E).π.app L) ?_
    have : Functor.LaxMonoidal.μ Pₗ _ _ ≫ Pₗ.map ε' =
        (((specPullbackIso E L).hom.app X ⊗ₘ (specPullbackIso E L).hom.app X) ≫ ε) ≫ e.inv := by
      rw [← hcompat, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hγ :
        IsCocycle (((specPullbackIso E L).hom.app X ⊗ₘ (specPullbackIso E L).hom.app X) ≫ ε) :=
      fun _ x y z ↦ by
        simpa only [Category.assoc, CartesianMonoidalCategory.lift_map_assoc] using
          hε (x ≫ _) (y ≫ _) (z ≫ _)
    exact this ▸ hγ.comp e.inv
  -- Properness and geometric integrality descend along `Spec Ω ⟶ Spec L`.
  have sq : IsPullback B.hom (e.inv.left ≫ pullback.fst (Qg.obj B₁).hom ((specCone E).π.app L))
      ((specCone E).π.app L) (Qg.obj B₁).hom :=
    (IsPullback.of_hasPullback (Qg.obj B₁).hom ((specCone E).π.app L)).flip.of_iso
      ((Over.forget _).mapIso e) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp; rfl) (by simp [← Over.comp_left_assoc]) (by simp)
      (by simp)
  have h₁ : Surjective ((specCone E).π.app L) :=
    inferInstanceAs (Surjective (Spec.map (CommRingCat.ofHom (algebraMap (E L.unop) Ω))))
  have h₂ : QuasiCompact ((specCone E).π.app L) :=
    inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap (E L.unop) Ω))))
  have hI : (surjective ⊓ flat ⊓ @QuasiCompact) ((specCone E).π.app L) :=
    ⟨⟨h₁, inferInstance⟩, h₂⟩
  have hAV : IsAbelianVariety (Qg.obj B₁) := by
    have : IsSeparated (Qg.obj B₁).hom :=
      MorphismProperty.of_isPullback_of_descendsAlong (P := @IsSeparated) sq hI inferInstance
    have : UniversallyClosed (Qg.obj B₁).hom :=
      MorphismProperty.of_isPullback_of_descendsAlong (P := @UniversallyClosed) sq hI inferInstance
    have : LocallyOfFiniteType (Qg.obj B₁).hom :=
      MorphismProperty.of_isPullback_of_descendsAlong (P := @LocallyOfFiniteType) sq hI
        inferInstance
    exact ⟨(⟨⟩ : IsProper _), GeometricallyIntegral.of_isPullback_spec sq.flip⟩
  exact ⟨L, Qg.obj B₁, inferInstance, e, ε', hAV, he, hε', hcompat⟩


/-- **Abelian varieties with a cocycle spread out to a finite Galois stage.** Let `Ω/K` be a
Galois extension, `X` a qcqs scheme over `K` and `ε : X_Ω ⊗ X_Ω ⟶ B` a cocycle with values in an
abelian variety `B` over `Ω`. Then there are a finite Galois subextension `L`, an abelian variety
`B_L` over `L`, a group isomorphism `e : (B_L)_Ω ≅ B` and a cocycle `ε_L : X_L ⊗ X_L ⟶ B_L` whose
base change is `ε` (up to `e` and `(X_L)_Ω ≅ X_Ω`). -/
theorem Over.exists_isCocycle_of_isGalois [IsGalois K Ω] (X : Over (Spec (.of K)))
    [QuasiCompact X.hom] [QuasiSeparated X.hom] (B : Over (Spec (.of Ω))) [GrpObj B]
    [IsAbelianVariety B]
    (ε : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).obj X ⊗
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).obj X ⟶ B)
    (hε : IsCocycle ε) :
    ∃ (L : (FiniteGaloisIntermediateField K Ω)ᵒᵖ) (B' : Over (Spec (.of L.unop))) (_ : GrpObj B')
      (e : (Over.pullback (X := Spec (.of Ω))
        ((FiniteGaloisIntermediateField.specCone K Ω).π.app L)).obj B' ≅ B)
      (ε' : (Over.pullback (FiniteGaloisIntermediateField.specToBase L.unop)).obj X ⊗
        (Over.pullback (FiniteGaloisIntermediateField.specToBase L.unop)).obj X ⟶ B'),
      IsAbelianVariety B' ∧ IsMonHom e.hom ∧ IsCocycle ε' ∧
        Functor.LaxMonoidal.μ (Over.pullback (X := Spec (.of Ω))
          ((FiniteGaloisIntermediateField.specCone K Ω).π.app L)) _ _ ≫
          (Over.pullback (X := Spec (.of Ω))
            ((FiniteGaloisIntermediateField.specCone K Ω).π.app L)).map ε' ≫ e.hom =
          ((FiniteGaloisIntermediateField.specPullbackIso L).hom.app X ⊗ₘ
            (FiniteGaloisIntermediateField.specPullbackIso L).hom.app X) ≫ ε :=
  Over.exists_isCocycle_of_directed (FiniteGaloisIntermediateField.toIntermediateFieldHom K Ω)
    (fun x ↦ ⟨FiniteGaloisIntermediateField.adjoin K {x},
    FiniteGaloisIntermediateField.subset_adjoin K {x} rfl⟩) X B ε hε

/-- **Abelian varieties with a cocycle spread out to a finite subextension.** Let `Ω/K` be an
algebraic extension (for example an algebraic closure), `X` a qcqs scheme over `K` and
`ε : X_Ω ⊗ X_Ω ⟶ B` a cocycle with values in an abelian variety `B` over `Ω`. Then there are a
finite subextension `L`, an abelian variety `B_L` over `L`, a group isomorphism `e : (B_L)_Ω ≅ B`
and a cocycle `ε_L : X_L ⊗ X_L ⟶ B_L` whose base change is `ε` (up to `e` and `(X_L)_Ω ≅ X_Ω`). -/
theorem Over.exists_isCocycle_of_isAlgebraic [Algebra.IsAlgebraic K Ω] (X : Over (Spec (.of K)))
    [QuasiCompact X.hom] [QuasiSeparated X.hom] (B : Over (Spec (.of Ω))) [GrpObj B]
    [IsAbelianVariety B]
    (ε : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).obj X ⊗
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).obj X ⟶ B)
    (hε : IsCocycle ε) :
    ∃ (L : (FiniteIntermediateField K Ω)ᵒᵖ) (B' : Over (Spec (.of L.unop.val))) (_ : GrpObj B')
      (e : (Over.pullback (X := Spec (.of Ω))
        ((FiniteIntermediateField.specCone K Ω).π.app L)).obj B' ≅ B)
      (ε' : (Over.pullback (specToBase L.unop.val)).obj X ⊗
        (Over.pullback (specToBase L.unop.val)).obj X ⟶ B'),
      IsAbelianVariety B' ∧ IsMonHom e.hom ∧ IsCocycle ε' ∧
        Functor.LaxMonoidal.μ (Over.pullback (X := Spec (.of Ω))
          ((FiniteIntermediateField.specCone K Ω).π.app L)) _ _ ≫
          (Over.pullback (X := Spec (.of Ω))
            ((FiniteIntermediateField.specCone K Ω).π.app L)).map ε' ≫ e.hom =
          ((specPullbackIso (FiniteIntermediateField.toIntermediateFieldHom K Ω) L).hom.app X ⊗ₘ
            (specPullbackIso (FiniteIntermediateField.toIntermediateFieldHom K Ω) L).hom.app X) ≫
            ε :=
  Over.exists_isCocycle_of_directed (FiniteIntermediateField.toIntermediateFieldHom K Ω) (fun x ↦
    ⟨⟨IntermediateField.adjoin K {x},
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)⟩,
      IntermediateField.mem_adjoin_simple_self K x⟩) X B ε hε

end AlgebraicGeometry
