/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
public import MathlibStaging.RingTheory.IntegralClosure.IntegrallyClosed

/-!
-/

@[expose] public section

open CategoryTheory TopologicalSpace IsLocalRing

namespace AlgebraicGeometry

universe u

/-- If the sections of `Z` over the preimage of an affine open `V` form an integrally closed
domain, then so do the sections of the relative normalization over the preimage of `V`. -/
lemma Scheme.Hom.isIntegrallyClosed_normalization_preimage {Z Y : Scheme.{u}} (f : Z ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] {V : Y.Opens} (hV : IsAffineOpen V)
    [IsDomain Γ(Z, f ⁻¹ᵁ V)] [IsIntegrallyClosed Γ(Z, f ⁻¹ᵁ V)] :
    IsIntegrallyClosed Γ(f.normalization, f.fromNormalization ⁻¹ᵁ V) := by
  let := (f.app V).hom.toAlgebra
  have : IsIntegrallyClosed (integralClosure Γ(Y, V) Γ(Z, f ⁻¹ᵁ V)) :=
    .of_isIntegrallyClosed_of_isIntegrallyClosedIn (R := integralClosure Γ(Y, V) Γ(Z, f ⁻¹ᵁ V))
      (S := Γ(Z, f ⁻¹ᵁ V))
  exact .of_equiv (f.normalizationObjIso hV).commRingCatIsoToRingEquiv.symm

section IsIntegral

variable {X : Scheme.{u}} [IsIntegral X]

/-- The stalks of an integral scheme at the points of an affine open with integrally closed
sections are integrally closed. -/
lemma IsAffineOpen.isIntegrallyClosed_stalk {U : X.Opens} (hU : IsAffineOpen U)
    [IsIntegrallyClosed Γ(X, U)] (x : U) :
    IsIntegrallyClosed (X.presheaf.stalk x) := by
  have : Nonempty U := ⟨x⟩
  have := hU.isLocalization_stalk x
  exact isIntegrallyClosed_of_isLocalization _ _
    (hU.primeIdealOf x).asIdeal.primeCompl_le_nonZeroDivisors

/-- The sections of an integral scheme over a nonempty affine open are integrally closed if its
stalks at the points of the open are. -/
lemma IsAffineOpen.isIntegrallyClosed_of_isIntegrallyClosed_stalk {U : X.Opens}
    (hU : IsAffineOpen U) [Nonempty U]
    (h : ∀ x ∈ U, IsIntegrallyClosed (X.presheaf.stalk x)) :
    IsIntegrallyClosed Γ(X, U) := by
  refine .of_localization_maximal fun P _ _ ↦ ?_
  have hP : hU.fromSpec ⟨P, inferInstance⟩ ∈ U := by
    rw [← SetLike.mem_coe, ← hU.range_fromSpec]; exact ⟨_, rfl⟩
  let x : U := ⟨_, hP⟩
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf x
  have : IsLocalization.AtPrime (X.presheaf.stalk x) P :=
    hU.isLocalization_stalk' ⟨P, inferInstance⟩ hP
  have := h _ hP
  exact .of_equiv (IsLocalization.algEquiv P.primeCompl (X.presheaf.stalk x)
    (Localization.AtPrime P)).toRingEquiv

/-- On a nonempty affine open of an integral scheme with integrally closed sections, a rational
function with a nonzero power that is a section is itself a section. -/
lemma IsAffineOpen.exists_germToFunctionField_eq_of_pow {U : X.Opens} (hU : IsAffineOpen U)
    [Nonempty U] [IsIntegrallyClosed Γ(X, U)] {n : ℕ} (hn : n ≠ 0) {t : X.functionField}
    {s : Γ(X, U)} (hs : X.germToFunctionField U s = t ^ n) :
    ∃ s' : Γ(X, U), X.germToFunctionField U s' = t := by
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  refine IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (Nat.pos_of_ne_zero hn) ?_
  rw [← hs]
  exact isIntegral_algebraMap

variable (X) in
/-- The spectrum of the function field of an integral scheme has a single point. -/
lemma subsingleton_spec_stalk_genericPoint :
    Subsingleton (Spec (X.presheaf.stalk (genericPoint X))) := by
  let := (isField_stalk_of_closure_mem_irreducibleComponents X (genericPoint X)
    (by simp [irreducibleComponents_eq_singleton])).toField
  exact inferInstanceAs (Subsingleton (PrimeSpectrum _))

end IsIntegral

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
  have := subsingleton_spec_stalk_genericPoint X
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

/-- **The normalization is normal**: the stalks of the normalization of an integral scheme are
integrally closed. -/
lemma Scheme.isIntegrallyClosed_stalk_normalization (x : X.normalization) :
    IsIntegrallyClosed (X.normalization.presheaf.stalk x) := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (X.fromNormalization x)) isOpen_univ
  set f := X.fromSpecStalk (genericPoint X)
  have : Nonempty V := ⟨⟨_, hxV⟩⟩
  have hfV : f ⁻¹ᵁ V = ⊤ := by
    have := subsingleton_spec_stalk_genericPoint X
    refine eq_top_iff.mpr fun y _ ↦ ?_
    have : f (closedPoint _) ∈ V := by
      rw [Scheme.fromSpecStalk_closedPoint]
      exact ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr (by simpa using ‹Nonempty V›)
    exact Subsingleton.elim (closedPoint _) y ▸ this
  have hfield : IsField Γ(Spec (X.presheaf.stalk (genericPoint X)), f ⁻¹ᵁ V) := by
    rw [hfV]
    exact (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.toMulEquiv.isField
      (isField_stalk_of_closure_mem_irreducibleComponents X (genericPoint X)
        (by simp [irreducibleComponents_eq_singleton]))
  have := hfield.isDomain
  have := hfield.isIntegrallyClosed
  have := f.isIntegrallyClosed_normalization_preimage hV
  exact (hV.preimage X.fromNormalization).isIntegrallyClosed_stalk ⟨x, hxV⟩

/-- The sections of the normalization of an integral scheme over a nonempty affine open are
integrally closed. -/
lemma Scheme.isIntegrallyClosed_normalization_of_isAffineOpen {U : X.normalization.Opens}
    (hU : IsAffineOpen U) [Nonempty U] : IsIntegrallyClosed Γ(X.normalization, U) :=
  hU.isIntegrallyClosed_of_isIntegrallyClosed_stalk fun x _ ↦
    X.isIntegrallyClosed_stalk_normalization x

/-- **Serre's condition `R(V)^p ∩ 𝒪_P = 𝒪_P^p` for the normalization.** On a nonempty affine open
of the normalization of an integral scheme, a rational function with a nonzero power that is a
section is itself a section. -/
lemma Scheme.exists_germToFunctionField_normalization_eq_of_pow {U : X.normalization.Opens}
    (hU : IsAffineOpen U) [Nonempty U] {n : ℕ} (hn : n ≠ 0)
    {t : X.normalization.functionField} {s : Γ(X.normalization, U)}
    (hs : X.normalization.germToFunctionField U s = t ^ n) :
    ∃ s' : Γ(X.normalization, U), X.normalization.germToFunctionField U s' = t :=
  have := X.isIntegrallyClosed_normalization_of_isAffineOpen hU
  hU.exists_germToFunctionField_eq_of_pow hn hs

end AlgebraicGeometry
