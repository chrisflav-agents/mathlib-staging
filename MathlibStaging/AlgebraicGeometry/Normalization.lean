/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
-/

@[expose] public section

open CategoryTheory TopologicalSpace IsLocalRing

namespace AlgebraicGeometry

universe u

variable (X : Scheme.{u}) [IsIntegral X]

instance : IsDominant (X.fromSpecStalk (genericPoint X)) := by
  refine ⟨Dense.mono (Set.singleton_subset_iff.mpr ⟨_, Scheme.fromSpecStalk_closedPoint⟩) ?_⟩
  exact dense_iff_closure_eq.mpr (genericPoint_closure X)

/-- The morphism from the spectrum of the function field is birational: it induces an isomorphism
of function fields. -/
instance : IsIso (X.fromSpecStalk (genericPoint X)).functionFieldMap := by
  set f := X.fromSpecStalk (genericPoint X)
  have h₁ : IsIso (f.stalkMap (closedPoint (X.presheaf.stalk (genericPoint X)))) := by
    have h := Scheme.stalkClosedPointTo_fromSpecStalk (genericPoint X)
    rw [Scheme.stalkClosedPointTo] at h
    have : IsIso (f.stalkMap (closedPoint _) ≫ (stalkClosedPointIso _).hom) := h ▸ inferInstance
    exact IsIso.of_isIso_comp_right _ (stalkClosedPointIso _).hom
  have : Subsingleton (Spec (X.presheaf.stalk (genericPoint X))) := by
    let := (isField_stalk_of_closure_mem_irreducibleComponents X (genericPoint X)
      (by simp [irreducibleComponents_eq_singleton])).toField
    exact inferInstanceAs (Subsingleton (PrimeSpectrum _))
  have h₂ : genericPoint (Spec (X.presheaf.stalk (genericPoint X))) =
      closedPoint (X.presheaf.stalk (genericPoint X)) := Subsingleton.elim _ _
  have : IsIso (f.stalkMap (genericPoint (Spec (X.presheaf.stalk (genericPoint X))))) := h₂ ▸ h₁
  have : IsIso (X.presheaf.stalkSpecializes
      (Inseparable.of_eq f.genericPoint_eq_of_isDominant).specializes) :=
    (X.presheaf.stalkCongr (Inseparable.of_eq f.genericPoint_eq_of_isDominant).symm).isIso_hom
  rw [Scheme.Hom.functionFieldMap]
  infer_instance

/-- The normalization of an integral scheme `X`: the normalization of `X` in its function field
`Spec k(X) ⟶ X`. -/
noncomputable abbrev Scheme.normalization : Scheme.{u} :=
  (X.fromSpecStalk (genericPoint X)).normalization

/-- The normalization morphism `X^ν ⟶ X` of an integral scheme. -/
noncomputable abbrev Scheme.fromNormalization : X.normalization ⟶ X :=
  (X.fromSpecStalk (genericPoint X)).fromNormalization

instance : IsIntegral X.normalization := by
  dsimp [Scheme.normalization]
  infer_instance

instance : IsIntegralHom X.fromNormalization :=
  inferInstanceAs (IsIntegralHom (X.fromSpecStalk (genericPoint X)).fromNormalization)

lemma Scheme.toNormalization_fromNormalization :
    (X.fromSpecStalk (genericPoint X)).toNormalization ≫ X.fromNormalization =
      X.fromSpecStalk (genericPoint X) :=
  Scheme.Hom.toNormalization_fromNormalization _

instance : IsDominant X.fromNormalization := by
  have : IsDominant ((X.fromSpecStalk (genericPoint X)).toNormalization ≫ X.fromNormalization) := by
    rw [Scheme.toNormalization_fromNormalization]
    infer_instance
  exact IsDominant.of_comp (X.fromSpecStalk (genericPoint X)).toNormalization _

/-- **The normalization is birational.** The normalization `X^ν ⟶ X` of an integral scheme
induces an isomorphism of function fields. -/
instance : IsIso X.fromNormalization.functionFieldMap := by
  set τ := (X.fromSpecStalk (genericPoint X)).toNormalization
  have : IsDominant (τ ≫ X.fromNormalization) := by
    rw [Scheme.toNormalization_fromNormalization]
    infer_instance
  have : IsIso (τ ≫ X.fromNormalization).functionFieldMap := by
    convert (inferInstance : IsIso (X.fromSpecStalk (genericPoint X)).functionFieldMap) using 2
    exact Scheme.toNormalization_fromNormalization X
  rw [Scheme.Hom.functionFieldMap_comp] at this
  have : Mono τ.functionFieldMap :=
    ConcreteCategory.mono_of_injective _ τ.functionFieldMap.hom.injective
  have : IsSplitEpi τ.functionFieldMap :=
    ⟨⟨inv (X.fromNormalization.functionFieldMap ≫ τ.functionFieldMap) ≫
      X.fromNormalization.functionFieldMap, by simp⟩⟩
  have : IsIso τ.functionFieldMap := isIso_of_mono_of_isSplitEpi _
  exact IsIso.of_isIso_comp_right _ τ.functionFieldMap

end AlgebraicGeometry
