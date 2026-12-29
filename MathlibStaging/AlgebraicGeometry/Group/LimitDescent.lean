/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.AffineTransitionLimit
public import MathlibStaging.AlgebraicGeometry.Morphisms.QuasiCompact
public import MathlibStaging.CategoryTheory.Monoidal.Grp

/-!
# Group schemes over a cofiltered limit descend to a finite stage

Let `{ Dᵢ }` be a cofiltered diagram of qcqs schemes with affine transition maps. A qcqs group
scheme `B` of finite presentation over `lim Dᵢ` is the base change of a group scheme of finite
presentation over some `Dᵢ`, by a group isomorphism
(`AlgebraicGeometry.Over.exists_grpObj_of_isLimit`).

The model of `B` as a scheme exists by `AlgebraicGeometry.Scheme.exists_isPullback_of_isLimit`.
Its unit, multiplication and inverse descend to some stage as morphisms
(`AlgebraicGeometry.Over.exists_pullback_map_comp_eq_of_isLimit`); the group axioms hold for them
after base change to `lim Dᵢ` (`CategoryTheory.Functor.IsGrpObjInduced`), hence at a later stage
(`AlgebraicGeometry.Over.exists_pullback_map_eq_of_isLimit`), where they define a group structure
(`CategoryTheory.Functor.grpObjOfMap`).

## Main results

* `AlgebraicGeometry.Over.exists_grpObj_of_isLimit`: group schemes descend to a finite stage.
-/

@[expose] public section

open scoped CategoryTheory.Obj

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
  Functor.LaxMonoidal Functor.OplaxMonoidal

namespace AlgebraicGeometry

variable {I : Type u} [Category.{u} I]


variable {D : I ⥤ Scheme.{u}} {c : Cone D} (hc : IsLimit c)
  [IsCofiltered I] [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] [∀ i, CompactSpace (D.obj i)]
  [∀ i, QuasiSeparatedSpace (D.obj i)]

instance {S : Scheme.{u}} : QuasiCompact (𝟙_ (Over S)).hom := by dsimp; infer_instance

instance {S : Scheme.{u}} : QuasiSeparated (𝟙_ (Over S)).hom := by dsimp; infer_instance

instance {S : Scheme.{u}} (T U : Over S) [QuasiSeparated T.hom] [QuasiSeparated U.hom] :
    QuasiSeparated (T ⊗ U).hom := by
  dsimp; infer_instance

instance {S : Scheme.{u}} (T U : Over S) [LocallyOfFiniteType T.hom]
    [LocallyOfFiniteType U.hom] : LocallyOfFiniteType (T ⊗ U).hom := by
  dsimp; infer_instance

set_option backward.isDefEq.respectTransparency false in
include hc in
/-- **Group schemes descend to a finite stage.** Let `{ Dᵢ }` be a cofiltered diagram of qcqs
schemes with affine transition maps. Then every qcqs group scheme `B` of finite presentation over
`lim Dᵢ` is, as a group scheme, the base change of a qcqs group scheme of finite presentation over
some `Dᵢ`. -/
theorem Over.exists_grpObj_of_isLimit (B : Over c.pt) [GrpObj B] [CompactSpace B.left]
    [QuasiSeparatedSpace B.left] [LocallyOfFinitePresentation B.hom] :
    ∃ (i : I) (B₀ : Over (D.obj i)) (_ : GrpObj B₀)
      (e : (Over.pullback (X := c.pt) (c.π.app i)).obj B₀ ≅ B), IsMonHom e.hom ∧
      QuasiCompact B₀.hom ∧ QuasiSeparated B₀.hom ∧ LocallyOfFinitePresentation B₀.hom := by
  obtain ⟨i, ⟨M⟩⟩ := Scheme.LimitModel.exists_nonempty hc B.hom
  let X : Over (D.obj i) := Over.mk M.f
  have : QuasiCompact X.hom := M.quasiCompact
  have : QuasiSeparated X.hom := M.quasiSeparated
  have : LocallyOfFinitePresentation X.hom := M.locallyOfFinitePresentation
  let Pᵢ := Over.pullback (X := c.pt) (c.π.app i)
  let e₀ : Pᵢ.obj X ≅ B := Over.isoMk M.isPullback.isoPullback.symm (by simp [Pᵢ, X])
  let _ : GrpObj (Pᵢ.obj X) := .ofIso e₀.symm
  -- Descend the unit, multiplication and inverse.
  obtain ⟨j, g, ⟨⟨ψη, hη⟩, ⟨ψμ, hμ⟩⟩, ⟨ψι, hι⟩⟩ :=
    (((Over.exists_pullback_map_comp_eq_of_isLimit c hc (X := 𝟙_ _) (Y := X)
      (Functor.OplaxMonoidal.η Pᵢ ≫ η[Pᵢ.obj X])).and
      (Over.exists_pullback_map_comp_eq_of_isLimit c hc (X := X ⊗ X) (Y := X)
        (δ Pᵢ X X ≫ μ[Pᵢ.obj X]))).and
      (Over.exists_pullback_map_comp_eq_of_isLimit c hc (X := X) (Y := X) ι[Pᵢ.obj X])).exists_of
  let Qg := Over.pullback (D.map g)
  let Pⱼ := Over.pullback (X := c.pt) (c.π.app j)
  let α := Over.pullbackπIso c g
  let Y := Qg.obj X
  let η₀ : 𝟙_ _ ⟶ Y := ε Qg ≫ ψη
  let μ₀ : Y ⊗ Y ⟶ Y := Functor.LaxMonoidal.μ Qg X X ≫ ψμ
  let ι₀ : Y ⟶ Y := ψι
  let _ : GrpObj (Pⱼ.obj Y) := .ofIso (α.app X).symm
  have e₁ : η[Pⱼ.obj Y] = η[Pᵢ.obj X] ≫ α.inv.app X := rfl
  have e₂ : μ[Pⱼ.obj Y] = (α.hom.app X ⊗ₘ α.hom.app X) ≫ μ[Pᵢ.obj X] ≫ α.inv.app X := rfl
  have e₃ : ι[Pⱼ.obj Y] = α.hom.app X ≫ ι[Pᵢ.obj X] ≫ α.inv.app X := rfl
  -- The group structure on the base change of `Y` is induced by `η₀`, `μ₀` and `ι₀`.
  have hY : Pⱼ.IsGrpObjInduced η₀ μ₀ ι₀ := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← cancel_mono (α.hom.app X), e₁, Functor.map_comp, Category.assoc]
      simp only [Pⱼ, Qg, α]
      rw [hη, Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id,
        ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ _) (toUnit_unique _ _)
    · rw [← cancel_mono (α.hom.app X), e₂, Functor.map_comp, Category.assoc]
      simp only [Pⱼ, Qg, α]
      rw [hμ, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_app,
        Category.comp_id, ← Category.assoc, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · simp only [Pᵢ, Category.assoc, Functor.OplaxMonoidal.δ_fst, tensorHom_fst]
        rw [← NatTrans.naturality, ← Category.assoc, Functor.comp_map, ← Functor.map_comp,
          Functor.Monoidal.μ_fst, ← Category.assoc]
        exact congrArg (· ≫ _) (Functor.OplaxMonoidal.δ_fst _ _ _).symm
      · simp only [Pᵢ, Category.assoc, Functor.OplaxMonoidal.δ_snd, tensorHom_snd]
        rw [← NatTrans.naturality, ← Category.assoc, Functor.comp_map, ← Functor.map_comp,
          Functor.Monoidal.μ_snd, ← Category.assoc]
        exact congrArg (· ≫ _) (Functor.OplaxMonoidal.δ_snd _ _ _).symm
    · rw [← cancel_mono (α.hom.app X), e₃]
      simp only [Pⱼ, Qg, α, ι₀]
      rw [hι, Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  sorry

end AlgebraicGeometry
