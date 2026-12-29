/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.CategoryTheory.Monoidal.Grp

/-!
-/

@[expose] public section

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Functor.LaxMonoidal
  Functor.OplaxMonoidal

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [CartesianMonoidalCategory D]
  {E : Type u₃} [Category.{v₃} E] [CartesianMonoidalCategory E]

namespace Functor

/-- A group structure on `F.obj X` is *induced* by a unit `η₀`, a multiplication `μ₀` and an
inverse `ι₀` on `X` (which need not satisfy the group axioms) if `F` maps them to the unit,
multiplication and inverse of `F.obj X`. -/
structure IsGrpObjInduced (F : C ⥤ D) [F.OplaxMonoidal] {X : C} (η₀ : 𝟙_ C ⟶ X)
    (μ₀ : X ⊗ X ⟶ X) (ι₀ : X ⟶ X) [GrpObj (F.obj X)] : Prop where
  one : F.map η₀ = OplaxMonoidal.η F ≫ η[F.obj X]
  mul : F.map μ₀ = δ F X X ≫ μ[F.obj X]
  inv : F.map ι₀ = ι[F.obj X]

namespace IsGrpObjInduced

section

variable {F : C ⥤ D} [F.Monoidal] {X : C} {η₀ : 𝟙_ C ⟶ X} {μ₀ : X ⊗ X ⟶ X} {ι₀ : X ⟶ X}
  [GrpObj (F.obj X)] (h : F.IsGrpObjInduced η₀ μ₀ ι₀)
include h

/-- The group axioms for the inducing morphisms hold after applying `F`. -/
lemma map_one_mul : F.map (η₀ ▷ X ≫ μ₀) = F.map (λ_ X).hom := by
  simp [h.one, h.mul, ← δ_natural_left_assoc]

lemma map_mul_one : F.map (X ◁ η₀ ≫ μ₀) = F.map (ρ_ X).hom := by
  simp [h.one, h.mul, ← δ_natural_right_assoc]

lemma map_mul_assoc :
    F.map (μ₀ ▷ X ≫ μ₀) = F.map ((α_ X X X).hom ≫ X ◁ μ₀ ≫ μ₀) := by
  simp [h.mul, ← δ_natural_left_assoc, ← δ_natural_right_assoc]

lemma map_left_inv : F.map (lift ι₀ (𝟙 X) ≫ μ₀) = F.map (toUnit X ≫ η₀) := by
  simp [h.one, h.mul, h.inv, η_of_cartesianMonoidalCategory]

lemma map_right_inv : F.map (lift (𝟙 X) ι₀ ≫ μ₀) = F.map (toUnit X ≫ η₀) := by
  simp [h.one, h.mul, h.inv, η_of_cartesianMonoidalCategory]

/-- The image of an induced group structure under a monoidal functor is induced. -/
lemma comp (G : D ⥤ E) [G.Monoidal] :
    letI : GrpObj ((F ⋙ G).obj X) := G.grpObjObj (G := F.obj X)
    (F ⋙ G).IsGrpObjInduced η₀ μ₀ ι₀ := by
  let : GrpObj ((F ⋙ G).obj X) := G.grpObjObj (G := F.obj X)
  refine ⟨?_, ?_, ?_⟩
  · simp [h.one]
  · simp [h.mul]
  · simp [h.inv]

end

/-- A natural transformation between monoidal functors is a homomorphism between induced group
structures. -/
lemma isMonHom_app {F F' : C ⥤ D} [F.Monoidal] [F'.Monoidal] (τ : F ⟶ F') {X : C}
    {η₀ : 𝟙_ C ⟶ X} {μ₀ : X ⊗ X ⟶ X} {ι₀ : X ⟶ X} {_ : GrpObj (F.obj X)} {_ : GrpObj (F'.obj X)}
    (h : F.IsGrpObjInduced η₀ μ₀ ι₀) (h' : F'.IsGrpObjInduced η₀ μ₀ ι₀) :
    IsMonHom (τ.app X) where
  one_hom := by
    have h₁ : η[F.obj X] = ε F ≫ F.map η₀ := by simp [h.one]
    have h₂ : η[F'.obj X] = ε F' ≫ F'.map η₀ := by simp [h'.one]
    rw [h₁, h₂, Category.assoc, τ.naturality, ← Category.assoc,
      NatTrans.IsMonoidal.unit (τ := τ)]
  mul_hom := by
    have h₁ : μ[F.obj X] = LaxMonoidal.μ F X X ≫ F.map μ₀ := by simp [h.mul]
    have h₂ : μ[F'.obj X] = LaxMonoidal.μ F' X X ≫ F'.map μ₀ := by simp [h'.mul]
    rw [h₁, h₂, Category.assoc, τ.naturality, ← Category.assoc,
      NatTrans.IsMonoidal.tensor (τ := τ), Category.assoc]

end IsGrpObjInduced

/-- The image of a group object under a monoidal functor has the induced group structure. -/
lemma isGrpObjInduced_grpObjObj (F : C ⥤ D) [F.Monoidal] (X : C) [GrpObj X] :
    letI := F.grpObjObj (G := X)
    F.IsGrpObjInduced η[X] μ[X] ι[X] := by
  let := F.grpObjObj (G := X)
  refine ⟨?_, ?_, rfl⟩
  · have e : η[F.obj X] = ε F ≫ F.map η[X] := rfl
    rw [e, ← Category.assoc, Monoidal.η_ε, Category.id_comp]
  · have e : μ[F.obj X] = LaxMonoidal.μ F X X ≫ F.map μ[X] := rfl
    rw [e, ← Category.assoc, Monoidal.δ_μ, Category.id_comp]

variable (G : C ⥤ D) [G.Monoidal] {X : C} (η₀ : 𝟙_ C ⟶ X) (μ₀ : X ⊗ X ⟶ X) (ι₀ : X ⟶ X)

/-- The group structure on `G.obj X` induced by morphisms satisfying the group axioms after
applying `G`. -/
abbrev grpObjOfMap (one_mul : G.map (η₀ ▷ X ≫ μ₀) = G.map (λ_ X).hom)
    (mul_one : G.map (X ◁ η₀ ≫ μ₀) = G.map (ρ_ X).hom)
    (mul_assoc : G.map (μ₀ ▷ X ≫ μ₀) = G.map ((α_ X X X).hom ≫ X ◁ μ₀ ≫ μ₀))
    (left_inv : G.map (lift ι₀ (𝟙 X) ≫ μ₀) = G.map (toUnit X ≫ η₀))
    (right_inv : G.map (lift (𝟙 X) ι₀ ≫ μ₀) = G.map (toUnit X ≫ η₀)) :
    GrpObj (G.obj X) where
  one := ε G ≫ G.map η₀
  mul := LaxMonoidal.μ G X X ≫ G.map μ₀
  inv := G.map ι₀
  one_mul := by
    rw [comp_whiskerRight, Category.assoc, μ_natural_left_assoc, ← G.map_comp, one_mul]
    simp
  mul_one := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, μ_natural_right_assoc,
      ← G.map_comp, mul_one]
    simp
  mul_assoc := by
    simp_rw [comp_whiskerRight, Category.assoc, μ_natural_left_assoc,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, μ_natural_right_assoc]
    slice_lhs 3 4 => rw [← G.map_comp, mul_assoc]
    simp
  left_inv := by
    rw [← Category.assoc, ← G.map_id, Monoidal.lift_μ, ← G.map_comp, left_inv, G.map_comp,
      ← Monoidal.toUnit_ε_assoc]
  right_inv := by
    rw [← Category.assoc, ← G.map_id, Monoidal.lift_μ, ← G.map_comp, right_inv, G.map_comp,
      ← Monoidal.toUnit_ε_assoc]

lemma isGrpObjInduced_grpObjOfMap (one_mul mul_one mul_assoc left_inv right_inv) :
    letI := G.grpObjOfMap η₀ μ₀ ι₀ one_mul mul_one mul_assoc left_inv right_inv
    G.IsGrpObjInduced η₀ μ₀ ι₀ := by
  let inst := G.grpObjOfMap η₀ μ₀ ι₀ one_mul mul_one mul_assoc left_inv right_inv
  refine ⟨?_, ?_, rfl⟩
  · have e : η[G.obj X] = ε G ≫ G.map η₀ := rfl
    rw [e, ← Category.assoc, Monoidal.η_ε, Category.id_comp]
  · have e : μ[G.obj X] = LaxMonoidal.μ G X X ≫ G.map μ₀ := rfl
    rw [e, ← Category.assoc, Monoidal.δ_μ, Category.id_comp]

end Functor

end CategoryTheory
