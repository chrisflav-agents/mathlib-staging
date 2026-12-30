/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

/-!
-/

@[expose] public section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

universe u

variable {X Y Z : Scheme.{u}}

/-- A dominant morphism of irreducible schemes maps the generic point to the generic point. -/
theorem Scheme.Hom.genericPoint_eq_of_isDominant [IrreducibleSpace X] [IrreducibleSpace Y]
    (f : X ⟶ Y) [IsDominant f] : f (genericPoint X) = genericPoint Y := by
  apply ((genericPoint_spec Y).eq _).symm
  convert (genericPoint_spec X).image f.continuous
  rw [Set.image_univ, f.denseRange.closure_range]

/-- The map on function fields induced by a dominant morphism of irreducible schemes. -/
noncomputable def Scheme.Hom.functionFieldMap [IrreducibleSpace X] [IrreducibleSpace Y]
    (f : X ⟶ Y) [IsDominant f] : Y.functionField ⟶ X.functionField :=
  Y.presheaf.stalkSpecializes (Inseparable.of_eq f.genericPoint_eq_of_isDominant).specializes ≫
    f.stalkMap (genericPoint X)

@[reassoc]
lemma Scheme.Hom.germToFunctionField_functionFieldMap [IrreducibleSpace X] [IrreducibleSpace Y]
    (f : X ⟶ Y) [IsDominant f] {U : X.Opens} {V : Y.Opens} (e : U ≤ f ⁻¹ᵁ V) [Nonempty U]
    [Nonempty V] :
    Y.germToFunctionField V ≫ f.functionFieldMap = f.appLE V U e ≫ X.germToFunctionField U := by
  simp only [Scheme.germToFunctionField, Scheme.Hom.functionFieldMap,
    TopCat.Presheaf.germ_stalkSpecializes_assoc, Scheme.Hom.germ_stalkMap]
  simp [Scheme.Hom.appLE]

lemma Scheme.Hom.functionFieldMap_id [IrreducibleSpace X] :
    (𝟙 X : X ⟶ X).functionFieldMap = 𝟙 _ := by
  simp [Scheme.Hom.functionFieldMap]

lemma Scheme.Hom.functionFieldMap_comp [IrreducibleSpace X] [IrreducibleSpace Y]
    [IrreducibleSpace Z] (f : X ⟶ Y) (g : Y ⟶ Z) [IsDominant f] [IsDominant g] :
    (f ≫ g).functionFieldMap = g.functionFieldMap ≫ f.functionFieldMap := by
  simp only [Scheme.Hom.functionFieldMap, Scheme.Hom.stalkMap_comp, Category.assoc]
  rw [← Scheme.Hom.stalkSpecializes_stalkMap_assoc, TopCat.Presheaf.stalkSpecializes_comp_assoc]
  rfl

/-- Isomorphisms induce isomorphisms of function fields. -/
instance [IrreducibleSpace X] [IrreducibleSpace Y] (f : X ⟶ Y) [IsIso f] :
    IsIso f.functionFieldMap := by
  have : IsIso (Y.presheaf.stalkSpecializes
      (Inseparable.of_eq f.genericPoint_eq_of_isDominant).specializes) :=
    (Y.presheaf.stalkCongr (Inseparable.of_eq f.genericPoint_eq_of_isDominant).symm).isIso_hom
  rw [Scheme.Hom.functionFieldMap]
  infer_instance

end AlgebraicGeometry
