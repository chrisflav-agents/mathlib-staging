/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import MathlibStaging.AlgebraicGeometry.Geometrically.Reduced
public import MathlibStaging.RingTheory.Smooth.Field

import Mathlib.AlgebraicGeometry.FunctionField

/-!
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-- The generic point of an integral scheme that is geometrically reduced and locally of finite
presentation over a field `K` lies in the smooth locus: the function field is a finitely generated,
geometrically reduced, hence separably generated, extension of `K`. -/
lemma Scheme.Hom.genericPoint_mem_smoothLocus_of_geometricallyReduced
    {K : Type u} [Field K] [IsIntegral X] (f : X ⟶ Spec (.of K)) [GeometricallyReduced f]
    [LocallyOfFinitePresentation f] : genericPoint X ∈ f.smoothLocus := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hηV, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (genericPoint X)) isOpen_univ
  have : Nonempty V := ⟨⟨_, hηV⟩⟩
  let := ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appLE ⊤ V le_top).hom.toAlgebra
  have := hV.isGeometricallyReduced f
  have : Algebra.FiniteType K Γ(X, V) := RingHom.FiniteType.comp
    (HasRingHomProperty.appLE (P := @LocallyOfFiniteType) f inferInstance
      ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ _)
    (RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (.of K)).inv).2)
  let := (f.appLE ⊤ V le_top).hom.toAlgebra
  let := (Scheme.ΓSpecIso (.of K)).inv.hom.toAlgebra
  have : IsScalarTower K Γ(Spec (.of K), ⊤) Γ(X, V) := .of_algebraMap_eq' rfl
  rw [mem_smoothLocus, formallySmooth_stalkMap_iff ⊤ (isAffineOpen_top _) V hV le_top hηV]
  set q := hV.primeIdealOf ⟨genericPoint X, hηV⟩
  have hq : q.asIdeal.primeCompl = nonZeroDivisors Γ(X, V) := by
    have : q = ⊥ := by
      simp only [q, hV.primeIdealOf_genericPoint, genericPoint_eq_bot_of_affine]
    ext
    simp [this, Ideal.primeCompl, mem_nonZeroDivisors_iff_ne_zero]
  have : IsFractionRing Γ(X, V) (Localization.AtPrime q.asIdeal) := by
    rw [IsFractionRing, ← hq]
    infer_instance
  let := IsFractionRing.toField Γ(X, V) (K := Localization.AtPrime q.asIdeal)
  have := Algebra.IsGeometricallyReduced.of_isLocalization (k := K) q.asIdeal.primeCompl
    (Localization.AtPrime q.asIdeal)
  have : Algebra.FormallySmooth K (Localization.AtPrime q.asIdeal) :=
    .of_isGeometricallyReduced
  have : Algebra.FormallyUnramified K Γ(Spec (.of K), ⊤) :=
    .of_surjective (Algebra.ofId _ _)
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv).2
  exact Algebra.FormallySmooth.of_restrictScalars K _ _

set_option backward.isDefEq.respectTransparency.types false in
/-- The smooth locus of a scheme that is geometrically reduced and locally of finite presentation
over a field is dense. -/
lemma Scheme.Hom.dense_smoothLocus_of_geometricallyReduced
    {K : Type u} [Field K] (f : X ⟶ Spec (.of K)) [GeometricallyReduced f]
    [LocallyOfFinitePresentation f] : Dense (f.smoothLocus : Set X) := by
  wlog H : CompactSpace X generalizing X
  · rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro x
    obtain ⟨-, ⟨U : X.Opens, hU, rfl⟩, hxU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    have := this (U.ι ≫ f) (isCompact_iff_compactSpace.mp hU.isCompact) ⟨x, hxU⟩
    rwa [← preimage_smoothLocus_eq, Scheme.Hom.coe_preimage,
      ← U.ι.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage U.ι.continuous,
      Set.mem_preimage, U.ι_apply] at this
  have : IsNoetherian X := { __ := LocallyOfFiniteType.isLocallyNoetherian f }
  have : IsReduced X :=
    self_of_isIntegral_of_geometrically (GeometricallyReduced.geometrically_isReduced (f := f))
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro x
  let U : X.Opens :=
    ⟨(⋃₀ (irreducibleComponents X \ {irreducibleComponent x}))ᶜ, by
      rw [Set.sUnion_eq_biUnion, isOpen_compl_iff]
      exact TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.sdiff.isClosed_biUnion
        fun W hW ↦ isClosed_of_mem_irreducibleComponents W hW.1⟩
  have hU : closure U = irreducibleComponent x :=
    closure_sUnion_irreducibleComponents_sdiff_singleton
      TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
      _ (irreducibleComponent_mem_irreducibleComponents x)
  have : AlgebraicGeometry.IsIntegral U :=
    have : IrreducibleSpace U := isIrreducible_iff_irreducibleSpace.mp
      (isIrreducible_iff_closure.mp (hU ▸ isIrreducible_irreducibleComponent))
    isIntegral_of_irreducibleSpace_of_isReduced _
  have : U.ι (genericPoint U) ∈ f.smoothLocus := by
    have := (U.ι ≫ f).genericPoint_mem_smoothLocus_of_geometricallyReduced
    rwa [← preimage_smoothLocus_eq, Scheme.Hom.mem_preimage] at this
  exact (((genericPoint_spec U).image U.ι.continuous).specializes (y := x)
    (by rw [Set.image_univ, U.range_ι, hU]; exact mem_irreducibleComponent)).mem_closed
    isClosed_closure (subset_closure this)

end AlgebraicGeometry
