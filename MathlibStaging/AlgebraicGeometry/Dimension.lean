/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import MathlibStaging.RingTheory.KrullDimension.FiniteType
public import MathlibStaging.Topology.KrullDimension
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# Dimension of schemes of finite type over a field

Let `X` be an integral scheme locally of finite type over a field `k`, with structure morphism
`p : X ⟶ Spec k`.

## Main results

* `AlgebraicGeometry.IsAffineOpen.topologicalKrullDim_eq`: an affine open `U` has the Krull
  dimension of `Γ(X, U)`.
* `AlgebraicGeometry.topologicalKrullDim_eq_trdeg`: the Krull dimension of `X` is the
  transcendence degree of the function field of `X` over `k`.
* `AlgebraicGeometry.IsAffineOpen.ringKrullDim_eq_trdeg`,
  `AlgebraicGeometry.IsAffineOpen.topologicalKrullDim_eq_trdeg`: the same for nonempty affine
  opens.
* `AlgebraicGeometry.topologicalKrullDim_eq_of_isAffineOpen`: every nonempty affine open of `X`
  has the dimension of `X`.
* `AlgebraicGeometry.topologicalKrullDim_ne_top`: `X` has finite dimension.
* `AlgebraicGeometry.eq_univ_of_topologicalKrullDim_le`: an irreducible closed subset of `X` of
  the same dimension as `X` is everything.
* `AlgebraicGeometry.wellFoundedGT_irreducibleCloseds`: ascending chains of irreducible closed
  subsets of `X` stabilise.
* `AlgebraicGeometry.topologicalKrullDim_le_of_isDominant`: a dominant morphism
  `X ⟶ Y` of such schemes satisfies `dim Y ≤ dim X`.

The `k`-algebra structures on sections and on the function field are given by
`Scheme.Hom.sectionsAlgebra` and `Scheme.Hom.functionFieldAlgebra`. They are not instances, since
they depend on the structure morphism `p`.
-/

@[expose] public section

namespace AlgebraicGeometry

universe u

open CategoryTheory TopologicalSpace

/-- An affine open has the Krull dimension of its ring of sections. -/
lemma IsAffineOpen.topologicalKrullDim_eq {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) :
    topologicalKrullDim U = ringKrullDim Γ(X, U) := by
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact (Scheme.homeoOfIso hU.isoSpec).isHomeomorph.topologicalKrullDim_eq

section Field

variable {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))

/-- The `k`-algebra structure on the sections of a scheme `X` over `Spec k`, given by the
structure morphism `p : X ⟶ Spec k`. -/
noncomputable abbrev Scheme.Hom.sectionsAlgebra (U : X.Opens) : Algebra k Γ(X, U) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ X.presheaf.map (homOfLE le_top).op).hom.toAlgebra

/-- If `X` is locally of finite type over `Spec k`, then the sections over an affine open form a
finitely generated `k`-algebra. -/
lemma Scheme.Hom.finiteType_sectionsAlgebra [LocallyOfFiniteType p] {U : X.Opens}
    (hU : IsAffineOpen U) :
    letI := p.sectionsAlgebra U; Algebra.FiniteType k Γ(X, U) := by
  have h := HasRingHomProperty.appLE (P := @LocallyOfFiniteType) p ‹_›
    ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ le_top
  have h' : RingHom.FiniteType (Scheme.ΓSpecIso (.of k)).inv.hom :=
    .of_surjective _ (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.symm.surjective
  exact (CommRingCat.hom_comp _ _ ▸ h.comp h' :)

variable [IsIntegral X]

/-- The `k`-algebra structure on the function field of an integral scheme `X` over `Spec k`. -/
noncomputable abbrev Scheme.Hom.functionFieldAlgebra : Algebra k X.functionField :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ X.germToFunctionField ⊤).hom.toAlgebra

/-- The `k`-algebra structures on `Γ(X, U)` and the function field of `X` form a scalar tower. -/
lemma Scheme.Hom.isScalarTower_sectionsAlgebra (U : X.Opens) [Nonempty U] :
    letI := p.functionFieldAlgebra; letI := p.sectionsAlgebra U
    IsScalarTower k Γ(X, U) X.functionField := by
  let := p.functionFieldAlgebra; let := p.sectionsAlgebra U
  have : X.presheaf.map (homOfLE le_top).op ≫ X.germToFunctionField U =
      X.germToFunctionField ⊤ :=
    TopCat.Presheaf.germ_res _ _ _ _
  refine .of_algebraMap_eq fun x ↦ ?_
  simp only [RingHom.algebraMap_toAlgebra]
  rw [← CommRingCat.comp_apply, Category.assoc, Category.assoc, this]

/-- The ring of sections of a nonempty affine open of an integral scheme locally of finite type
over a field `k` has Krull dimension the transcendence degree of the function field over `k`. -/
lemma IsAffineOpen.ringKrullDim_eq_trdeg [LocallyOfFiniteType p] {U : X.Opens} (hU : IsAffineOpen U)
    [Nonempty U] :
    letI := p.functionFieldAlgebra
    ringKrullDim Γ(X, U) = (Algebra.trdeg k X.functionField).toENat := by
  let := p.functionFieldAlgebra
  let := p.sectionsAlgebra U
  have := p.finiteType_sectionsAlgebra hU
  have := p.isScalarTower_sectionsAlgebra U
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  have : FaithfulSMul k Γ(X, U) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap k _).injective
  rw [Algebra.FiniteType.ringKrullDim_eq_trdeg k, ← trdeg_add_eq k Γ(X, U) (A := X.functionField),
    trdeg_eq_zero (R := Γ(X, U)), add_zero]

/-- A nonempty affine open of an integral scheme locally of finite type over a field `k` has Krull
dimension the transcendence degree of the function field over `k`. -/
lemma IsAffineOpen.topologicalKrullDim_eq_trdeg [LocallyOfFiniteType p] {U : X.Opens}
    (hU : IsAffineOpen U) [Nonempty U] :
    letI := p.functionFieldAlgebra
    topologicalKrullDim U = (Algebra.trdeg k X.functionField).toENat := by
  rw [hU.topologicalKrullDim_eq, hU.ringKrullDim_eq_trdeg p]

/-- **Dimension of varieties.** The Krull dimension of an integral scheme locally of finite type
over a field `k` is the transcendence degree of its function field over `k`. -/
theorem topologicalKrullDim_eq_trdeg [LocallyOfFiniteType p] :
    letI := p.functionFieldAlgebra
    topologicalKrullDim X = (Algebra.trdeg k X.functionField).toENat := by
  let := p.functionFieldAlgebra
  rw [topologicalKrullDim_eq_iSup_of_iSup_eq_top _ (iSup_affineOpens_eq_top X)]
  refine le_antisymm (iSup_le fun U ↦ ?_) ?_
  · cases isEmpty_or_nonempty U
    · have : IsEmpty (IrreducibleCloseds U) :=
        ⟨fun Z ↦ isEmptyElim Z.isIrreducible.nonempty.some⟩
      exact (Order.krullDim_eq_bot (α := IrreducibleCloseds U)).trans_le bot_le
    · exact (U.property.topologicalKrullDim_eq_trdeg p).le
  · obtain ⟨x⟩ := (inferInstance : Nonempty X)
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    have : Nonempty V := ⟨⟨x, hxV⟩⟩
    exact (hV.topologicalKrullDim_eq_trdeg p).ge.trans
      (le_iSup (fun U : X.affineOpens ↦ topologicalKrullDim U) ⟨V, hV⟩)

/-- Every nonempty affine open of an integral scheme locally of finite type over a field has the
dimension of the whole scheme. -/
lemma topologicalKrullDim_eq_of_isAffineOpen [LocallyOfFiniteType p] {U : X.Opens}
    (hU : IsAffineOpen U) [Nonempty U] : topologicalKrullDim X = topologicalKrullDim U := by
  rw [topologicalKrullDim_eq_trdeg p, hU.topologicalKrullDim_eq_trdeg p]

/-- An integral scheme locally of finite type over a field has finite Krull dimension. -/
lemma topologicalKrullDim_ne_top [LocallyOfFiniteType p] : topologicalKrullDim X ≠ ⊤ := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  let := p.sectionsAlgebra V
  have := p.finiteType_sectionsAlgebra hV
  have := Algebra.FiniteType.finiteRingKrullDim k Γ(X, V)
  rw [topologicalKrullDim_eq_of_isAffineOpen p hV, hV.topologicalKrullDim_eq]
  exact ringKrullDim_ne_top

/-- An irreducible closed subset of an integral scheme locally of finite type over a field that has
the dimension of the scheme is everything. -/
lemma eq_univ_of_topologicalKrullDim_le [LocallyOfFiniteType p] {Z : Set X} (hZ : IsIrreducible Z)
    (hZ' : IsClosed Z) (h : topologicalKrullDim X ≤ topologicalKrullDim Z) : Z = Set.univ :=
  hZ.eq_univ_of_topologicalKrullDim_le hZ' h <|
    ne_top_of_le_ne_top (topologicalKrullDim_ne_top p) (topologicalKrullDim_subspace_le X Z)

/-- In an integral scheme locally of finite type over a field, every ascending chain of irreducible
closed subsets stabilises. -/
lemma wellFoundedGT_irreducibleCloseds [LocallyOfFiniteType p] :
    WellFoundedGT (IrreducibleCloseds X) :=
  IrreducibleCloseds.wellFoundedGT_of_topologicalKrullDim_ne_top (topologicalKrullDim_ne_top p)

omit [IsIntegral X] in
/-- The structure morphisms `X ⟶ Spec k` and `Y ⟶ Spec k` are compatible with `f.appLE` on the
induced `k`-algebra structures on sections. -/
lemma Scheme.Hom.sectionsAlgebra_comp_algebraMap {Y : Scheme.{u}} (f : X ⟶ Y)
    (q : Y ⟶ Spec (.of k)) {U : X.Opens} {V : Y.Opens} (e : U ≤ f ⁻¹ᵁ V) :
    letI := q.sectionsAlgebra V; letI := (f ≫ q).sectionsAlgebra U
    (f.appLE V U e).hom.comp (algebraMap k Γ(Y, V)) = algebraMap k Γ(X, U) := by
  let := q.sectionsAlgebra V; let := (f ≫ q).sectionsAlgebra U
  simp only [RingHom.algebraMap_toAlgebra]
  rw [← CommRingCat.hom_comp]
  congr 1
  simp only [Scheme.Hom.appLE, Scheme.Hom.comp_app, Category.assoc]
  rw [Scheme.Hom.naturality_assoc, ← Functor.map_comp]
  rfl

omit [IsIntegral X] in
/-- If `f : X ⟶ Y` is dominant, `X` is irreducible and `Y` is reduced, then `f.appLE V U e` is
injective for every nonempty `U`. -/
lemma Scheme.Hom.appLE_injective_of_isDominant {Y : Scheme.{u}} [IrreducibleSpace X]
    [IsReduced Y] (f : X ⟶ Y) [IsDominant f] {U : X.Opens} {V : Y.Opens} (e : U ≤ f ⁻¹ᵁ V)
    [Nonempty U] : Function.Injective (f.appLE V U e) := by
  refine (injective_iff_map_eq_zero (f.appLE V U e).hom).mpr fun s hs ↦ ?_
  by_contra h
  rw [← basicOpen_eq_bot_iff, ← ne_eq, ← SetLike.coe_ne_coe, Opens.coe_bot,
    Set.ne_empty_iff_nonempty] at h
  obtain ⟨x, hx⟩ := f.denseRange.exists_mem_open (Y.basicOpen s).isOpen h
  obtain ⟨y, hyU, hy⟩ := nonempty_preirreducible_inter U.isOpen (f ⁻¹ᵁ Y.basicOpen s).isOpen
    ⟨_, (Classical.arbitrary U).property⟩ ⟨x, hx⟩
  have := X.basicOpen_appLE f U V e s
  rw [hs, Scheme.basicOpen_zero] at this
  exact (congrArg (y ∈ ·) this).mpr ⟨hyU, hy⟩

/-- If `f : X ⟶ Y` is a dominant morphism of integral schemes locally of finite type over a field,
then `dim Y ≤ dim X`. -/
theorem topologicalKrullDim_le_of_isDominant {Y : Scheme.{u}} [IsIntegral Y] (f : X ⟶ Y)
    (q : Y ⟶ Spec (.of k)) [IsDominant f] [LocallyOfFiniteType q]
    [LocallyOfFiniteType (f ≫ q)] : topologicalKrullDim Y ≤ topologicalKrullDim X := by
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  obtain ⟨x, hxV⟩ := f.denseRange.exists_mem_open V.isOpen ⟨y, hyV⟩
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxV (f ⁻¹ᵁ V).isOpen
  have : Nonempty V := ⟨⟨y, hyV⟩⟩
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  have : Nonempty (f ⁻¹ᵁ V) := ⟨⟨x, hxV⟩⟩
  let := q.sectionsAlgebra V
  let := (f ≫ q).sectionsAlgebra U
  let g : Γ(Y, V) →ₐ[k] Γ(X, U) :=
    { (f.appLE V U hUV).hom with
      commutes' r := congr($(f.sectionsAlgebra_comp_algebraMap q hUV) r) }
  have hg : Function.Injective g := f.appLE_injective_of_isDominant hUV
  have := q.finiteType_sectionsAlgebra hV
  have := (f ≫ q).finiteType_sectionsAlgebra hU
  rw [topologicalKrullDim_eq_of_isAffineOpen q hV,
    topologicalKrullDim_eq_of_isAffineOpen (f ≫ q) hU,
    hV.topologicalKrullDim_eq, hU.topologicalKrullDim_eq,
    Algebra.FiniteType.ringKrullDim_eq_trdeg k, Algebra.FiniteType.ringKrullDim_eq_trdeg k]
  exact WithBot.coe_le_coe.mpr (Cardinal.toENat.monotone' (trdeg_le_of_injective g hg))

end Field

end AlgebraicGeometry
