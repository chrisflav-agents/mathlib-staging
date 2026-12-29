/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.CategoryTheory.Monoidal.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

/-!
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Functor.LaxMonoidal

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [CartesianMonoidalCategory D]

namespace Functor

variable (F : C ⥤ D) [F.Monoidal] {M X : C} [MonObj M] [ModObj M X]

open scoped Obj

/-- A monoidal functor preserves the action on points. -/
protected lemma map_smul' {Z : C} (m : Z ⟶ M) (x : Z ⟶ X) : F.map (m • x) = F.map m • F.map x := by
  rw [Hom.smul_def, Hom.smul_def, obj.γ_def, Monoidal.lift_μ_assoc, ← F.map_comp]

@[reassoc]
lemma leftSMul_obj_μ :
    ModObj.leftSMul (F.obj M) (F.obj X) ≫ LaxMonoidal.μ F X X =
      LaxMonoidal.μ F M X ≫ F.map (ModObj.leftSMul M X) := by
  refine (cancel_mono (OplaxMonoidal.δ F X X)).mp (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp [ModObj.leftSMul, obj.γ_def]
  · simp [ModObj.leftSMul]

/-- A monoidal functor between cartesian monoidal categories preserves the property that
`(m, x) ↦ (m • x, x)` is an isomorphism. -/
instance isIso_leftSMul_obj [IsIso (ModObj.leftSMul M X)] :
    IsIso (ModObj.leftSMul (F.obj M) (F.obj X)) := by
  have : ModObj.leftSMul (F.obj M) (F.obj X) =
      LaxMonoidal.μ F M X ≫ F.map (ModObj.leftSMul M X) ≫ OplaxMonoidal.δ F X X := by
    rw [← leftSMul_obj_μ_assoc, Monoidal.μ_δ, Category.comp_id]
  rw [this]
  infer_instance

end Functor

end CategoryTheory
