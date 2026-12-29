/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.CategoryTheory.Monoidal.Mod

/-!
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory MonObj Functor.LaxMonoidal

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

namespace Functor

variable (F : C ⥤ D) [F.LaxMonoidal] {M X : C} [MonObj M] [ModObj M X]

open scoped Obj

/-- A lax monoidal functor takes module objects to module objects. -/
abbrev modObjObj : ModObj (F.obj M) (F.obj X) where
  smul := LaxMonoidal.μ F M X ≫ F.map γ[M, X]
  one_smul := by
    simp only [selfLeftAction_actionHomLeft,
      selfLeftAction_actionUnitIso, obj.η_def, comp_whiskerRight,
      Category.assoc, μ_natural_left_assoc]
    rw [← F.map_comp, ModObj.one_smul_self, left_unitality]
  mul_smul := by
    simp only [selfLeftAction_actionHomLeft,
      selfLeftAction_actionHomRight,
      selfLeftAction_actionAssocIso, obj.μ_def, comp_whiskerRight,
      Category.assoc, μ_natural_left_assoc, MonoidalCategory.whiskerLeft_comp,
      μ_natural_right_assoc]
    slice_lhs 3 4 => rw [← F.map_comp, ModObj.mul_smul_self]
    simp

scoped[CategoryTheory.Obj] attribute [instance] CategoryTheory.Functor.modObjObj

@[reassoc]
lemma obj.γ_def : γ[F.obj M, F.obj X] = LaxMonoidal.μ F M X ≫ F.map γ[M, X] := rfl

end Functor

end CategoryTheory
