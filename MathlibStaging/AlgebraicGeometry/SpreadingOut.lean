/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.AlgebraicGeometry.SpreadingOut
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import MathlibStaging.AlgebraicGeometry.FunctionField

/-!
-/

@[expose] public section

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

variable {X Y S : Scheme.{u}}

/-- A morphism to an irreducible scheme whose range contains the generic point is dominant. -/
lemma Scheme.Hom.isDominant_of_genericPoint_mem_range [IrreducibleSpace Y] (f : X ⟶ Y)
    (h : genericPoint Y ∈ Set.range f) : IsDominant f := by
  refine ⟨dense_iff_closure_eq.mpr (Set.eq_univ_of_univ_subset ?_)⟩
  rw [← (genericPoint_spec Y).def]
  exact closure_mono (Set.singleton_subset_iff.mpr h)

/-- For an open `U` containing the generic point `ξ` of an irreducible scheme, the canonical
morphism `Spec 𝒪_{X, ξ} ⟶ U` is dominant. -/
lemma Scheme.Opens.isDominant_fromSpecStalkOfMem [IsIntegral X] (U : X.Opens)
    (h : genericPoint X ∈ U) : IsDominant (U.fromSpecStalkOfMem _ h) := by
  have : Nonempty U := ⟨⟨_, h⟩⟩
  refine Scheme.Hom.isDominant_of_genericPoint_mem_range _ ⟨IsLocalRing.closedPoint _, ?_⟩
  apply U.ι.isOpenEmbedding.injective
  rw [genericPoint_eq_of_isOpenImmersion U.ι]
  have := Scheme.fromSpecStalk_closedPoint (X := X) (x := genericPoint X)
  rw [← Scheme.Opens.fromSpecStalkOfMem_ι U _ h] at this
  exact this

/-- The generic point of `X` composed with a dominant morphism `f : X ⟶ Y` of irreducible schemes
is the generic point of `Y` composed with the map on function fields. -/
lemma Scheme.Hom.fromSpecStalk_genericPoint_comp [IrreducibleSpace X] [IrreducibleSpace Y]
    (f : X ⟶ Y) [IsDominant f] :
    X.fromSpecStalk (genericPoint X) ≫ f =
      Spec.map f.functionFieldMap ≫ Y.fromSpecStalk (genericPoint Y) := by
  rw [← Scheme.SpecMap_stalkMap_fromSpecStalk, Scheme.Hom.functionFieldMap, Spec.map_comp,
    Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]

/-- **Birational morphisms.** Let `f : X ⟶ Y` be a dominant morphism of integral separated
`S`-schemes, with `X` locally of finite type over `S`, inducing an isomorphism of function
fields. Then `f` is an isomorphism over an open neighbourhood of the generic point of `Y`. -/
theorem Scheme.Hom.exists_isIso_morphismRestrict_of_bijective [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] (sX : X ⟶ S) (sY : Y ⟶ S) (hf : f ≫ sY = sX)
    [LocallyOfFiniteType sX] [IsSeparated sX] [IsSeparated sY]
    (h : Function.Bijective f.functionFieldMap) :
    ∃ U : Y.Opens, genericPoint Y ∈ U ∧ IsIso (f ∣_ U) := by
  have : IsIso f.functionFieldMap := (ConcreteCategory.isIso_iff_bijective _).mpr h
  have hkey : Spec.map (inv f.functionFieldMap) ≫ X.fromSpecStalk (genericPoint X) ≫ f =
      Y.fromSpecStalk (genericPoint Y) := by
    rw [f.fromSpecStalk_genericPoint_comp, ← Category.assoc, ← Spec.map_comp, IsIso.hom_inv_id,
      Spec.map_id, Category.id_comp]
  obtain ⟨U, hU, r, hψ, hr⟩ := spread_out_of_isGermInjective' sY sX
    (Spec.map (inv f.functionFieldMap) ≫ X.fromSpecStalk (genericPoint X))
    (by rw [← hf, Category.assoc, reassoc_of% hkey])
  have := U.isDominant_fromSpecStalkOfMem hU
  have hrf : r ≫ f = U.ι := ext_of_isDominant_of_isSeparated sY (by rw [Category.assoc, hf, hr])
    (U.fromSpecStalkOfMem _ hU) (by rw [← reassoc_of% hψ, hkey,
      Scheme.Opens.fromSpecStalkOfMem_ι])
  have hV : genericPoint X ∈ f ⁻¹ᵁ U := by
    rwa [Scheme.Hom.mem_preimage, f.genericPoint_eq_of_isDominant]
  have := (f ⁻¹ᵁ U).isDominant_fromSpecStalkOfMem hV
  have hrange : Set.range r ⊆ Set.range (f ⁻¹ᵁ U).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨u, rfl⟩
    rw [SetLike.mem_coe, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, hrf]
    exact u.property
  let r' : U.toScheme ⟶ f ⁻¹ᵁ U := IsOpenImmersion.lift _ r hrange
  have hr' : r' ≫ (f ⁻¹ᵁ U).ι = r := IsOpenImmersion.lift_fac _ _ _
  have hgen : (f ⁻¹ᵁ U).fromSpecStalkOfMem _ hV ≫ f ∣_ U =
      Spec.map f.functionFieldMap ≫ U.fromSpecStalkOfMem _ hU := by
    rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι,
      Scheme.Opens.fromSpecStalkOfMem_ι_assoc, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
      f.fromSpecStalk_genericPoint_comp]
  refine ⟨U, hU, ⟨r', ?_, ?_⟩⟩
  · rw [← cancel_mono (f ⁻¹ᵁ U).ι, Category.assoc, hr', Category.id_comp]
    refine ext_of_isDominant_of_isSeparated sX ?_ ((f ⁻¹ᵁ U).fromSpecStalkOfMem _ hV) ?_
    · rw [Category.assoc, hr, morphismRestrict_ι_assoc, hf]
    · rw [reassoc_of% hgen, ← hψ, ← Category.assoc, ← Spec.map_comp,
        IsIso.inv_hom_id, Spec.map_id, Category.id_comp, Scheme.Opens.fromSpecStalkOfMem_ι]
  · rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, reassoc_of% hr', hrf,
      Category.id_comp]

end AlgebraicGeometry
