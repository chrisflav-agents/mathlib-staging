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
public import MathlibStaging.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Dimension of schemes of finite type over a field

Let `X` be an integral scheme locally of finite type over a field `k`, with structure morphism
`p : X ⟶ Spec k`.

## Main results

* `AlgebraicGeometry.IsAffineOpen.topologicalKrullDim_eq`: an affine open `U` has the Krull
  dimension of `Γ(X, U)`.
* `AlgebraicGeometry.Scheme.OpenCover.topologicalKrullDim_eq_iSup`: the dimension of a scheme is
  the supremum of the dimensions of the members of an open cover.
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
* `AlgebraicGeometry.topologicalKrullDim_pullback_field`: the dimension of `X` is invariant under
  base change to a field extension of `k`.
* `AlgebraicGeometry.topologicalKrullDim_pullback`: for `X` and `Y` integral and locally of
  finite type over `k`, `dim (X ×ₖ Y) = dim X + dim Y`. The fibre product need not be integral.

The `k`-algebra structures on sections and on the function field are given by
`Scheme.Hom.sectionsAlgebra` and `Scheme.Hom.functionFieldAlgebra`. They are not instances, since
they depend on the structure morphism `p`.
-/

@[expose] public section

namespace AlgebraicGeometry

universe u

open CategoryTheory TopologicalSpace Limits

/-- An affine open has the Krull dimension of its ring of sections. -/
lemma IsAffineOpen.topologicalKrullDim_eq {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) :
    topologicalKrullDim U = ringKrullDim Γ(X, U) := by
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact (Scheme.homeoOfIso hU.isoSpec).isHomeomorph.topologicalKrullDim_eq

/-- The Krull dimension of a scheme is the supremum of the Krull dimensions of the members of an
open cover. -/
lemma Scheme.OpenCover.topologicalKrullDim_eq_iSup {X : Scheme.{u}} (𝒰 : X.OpenCover) :
    topologicalKrullDim X = ⨆ i, topologicalKrullDim (𝒰.X i) := by
  rw [topologicalKrullDim_eq_iSup_of_iSup_eq_top _ 𝒰.iSup_opensRange]
  refine iSup_congr fun i ↦ ?_
  exact (𝒰.f i).isOpenEmbedding.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq.symm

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

/-- The fibre product of `Spec A` and `Spec B` over `Spec k`, for finitely generated `k`-algebras
`A` and `B`, has dimension `dim A + dim B`. -/
lemma topologicalKrullDim_pullback_Spec {A B : CommRingCat.{u}} (f : Spec A ⟶ Spec (.of k))
    (g : Spec B ⟶ Spec (.of k)) [LocallyOfFiniteType f] [LocallyOfFiniteType g]
    [Nonempty (Spec A)] [Nonempty (Spec B)] :
    topologicalKrullDim (pullback f g : Scheme.{u}) =
      topologicalKrullDim (Spec A) + topologicalKrullDim (Spec B) := by
  obtain ⟨φ, rfl⟩ : ∃ φ, Spec.map φ = f := ⟨_, Spec.map_preimage f⟩
  obtain ⟨ψ, rfl⟩ : ∃ ψ, Spec.map ψ = g := ⟨_, Spec.map_preimage g⟩
  have hφ : φ.hom.FiniteType :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp (inferInstanceAs
      (LocallyOfFiniteType (Spec.map φ)))
  have hψ : ψ.hom.FiniteType :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp (inferInstanceAs
      (LocallyOfFiniteType (Spec.map ψ)))
  algebraize [φ.hom, ψ.hom]
  have : Nontrivial A := PrimeSpectrum.nonempty_iff_nontrivial.mp ‹_›
  have : Nontrivial B := PrimeSpectrum.nonempty_iff_nontrivial.mp ‹_›
  refine (Scheme.homeoOfIso (pullbackSpecIso k A B)).isHomeomorph.topologicalKrullDim_eq.trans ?_
  have (R : CommRingCat.{u}) : topologicalKrullDim (Spec R) = ringKrullDim R :=
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R
  rw [this, this, this]
  exact Algebra.FiniteType.ringKrullDim_tensorProduct k A

/-- The fibre product of two nonempty affine schemes locally of finite type over a field `k` has
the sum of their dimensions as dimension. -/
lemma topologicalKrullDim_pullback_of_isAffine {W V : Scheme.{u}} [IsAffine W] [IsAffine V]
    (f : W ⟶ Spec (.of k)) (g : V ⟶ Spec (.of k)) [LocallyOfFiniteType f] [LocallyOfFiniteType g]
    [Nonempty W] [Nonempty V] :
    topologicalKrullDim (pullback f g : Scheme.{u}) =
      topologicalKrullDim W + topologicalKrullDim V := by
  have : Nonempty (Spec Γ(W, ⊤)) := ⟨W.isoSpec.hom.base (Classical.arbitrary W)⟩
  have : Nonempty (Spec Γ(V, ⊤)) := ⟨V.isoSpec.hom.base (Classical.arbitrary V)⟩
  let e : pullback f g ≅ pullback (W.isoSpec.inv ≫ f) (V.isoSpec.inv ≫ g) :=
    pullback.mapIso W.isoSpec V.isoSpec (Iso.refl _) (by simp) (by simp)
  rw [(Scheme.homeoOfIso e).isHomeomorph.topologicalKrullDim_eq, topologicalKrullDim_pullback_Spec,
    (Scheme.homeoOfIso W.isoSpec).isHomeomorph.topologicalKrullDim_eq,
    (Scheme.homeoOfIso V.isoSpec).isHomeomorph.topologicalKrullDim_eq]

/-- The base change of the spectrum of a finitely generated `k`-algebra `A` to a field extension
`K` of `k` has the dimension of `Spec A`. -/
lemma topologicalKrullDim_pullback_Spec_field {A : CommRingCat.{u}} {K : Type u} [Field K]
    (f : Spec A ⟶ Spec (.of k)) (q : Spec (.of K) ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    topologicalKrullDim (pullback f q : Scheme.{u}) = topologicalKrullDim (Spec A) := by
  obtain ⟨φ, rfl⟩ : ∃ φ, Spec.map φ = f := ⟨_, Spec.map_preimage f⟩
  obtain ⟨ψ, rfl⟩ : ∃ ψ, Spec.map ψ = q := ⟨_, Spec.map_preimage q⟩
  have hφ : φ.hom.FiniteType :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp (inferInstanceAs
      (LocallyOfFiniteType (Spec.map φ)))
  algebraize [φ.hom, ψ.hom]
  refine (Scheme.homeoOfIso (pullbackSpecIso k A K)).isHomeomorph.topologicalKrullDim_eq.trans ?_
  have (R : CommRingCat.{u}) : topologicalKrullDim (Spec R) = ringKrullDim R :=
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R
  rw [this, this]
  exact Algebra.FiniteType.ringKrullDim_tensorProduct_field' k A K

/-- The base change of an affine scheme `W` locally of finite type over a field `k` to a field
extension of `k` has the dimension of `W`. -/
lemma topologicalKrullDim_pullback_field_of_isAffine {W : Scheme.{u}} [IsAffine W] {K : Type u}
    [Field K] (f : W ⟶ Spec (.of k)) (q : Spec (.of K) ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    topologicalKrullDim (pullback f q : Scheme.{u}) = topologicalKrullDim W := by
  let e : pullback f q ≅ pullback (W.isoSpec.inv ≫ f) q :=
    pullback.mapIso W.isoSpec (Iso.refl _) (Iso.refl _) (by simp) (by simp)
  rw [(Scheme.homeoOfIso e).isHomeomorph.topologicalKrullDim_eq,
    topologicalKrullDim_pullback_Spec_field,
    (Scheme.homeoOfIso W.isoSpec).isHomeomorph.topologicalKrullDim_eq]

/-- **Dimension is invariant under base change of the field.** For a scheme `X` locally of finite
type over a field `k` and a field extension `K` of `k`, the base change `X ×ₖ K` has the
dimension of `X`. -/
theorem topologicalKrullDim_pullback_field {K : Type u} [Field K]
    (q : Spec (.of K) ⟶ Spec (.of k)) [LocallyOfFiniteType p] :
    topologicalKrullDim (pullback p q : Scheme.{u}) = topologicalKrullDim X := by
  let 𝒰 := X.affineCover
  rw [(Scheme.Pullback.openCoverOfLeft 𝒰 p q).topologicalKrullDim_eq_iSup,
    𝒰.topologicalKrullDim_eq_iSup]
  refine iSup_congr fun (i : 𝒰.I₀) ↦ ?_
  have : IsAffine (𝒰.X i) := inferInstanceAs (IsAffine (Spec _))
  exact topologicalKrullDim_pullback_field_of_isAffine (𝒰.f i ≫ p) q

/-- A quasi-compact scheme locally of finite type over a field has finite Krull dimension. -/
lemma topologicalKrullDim_ne_top_of_compactSpace [LocallyOfFiniteType p] [CompactSpace X] :
    topologicalKrullDim X ≠ ⊤ := by
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
    (fun U : X.affineOpens ↦ (U : Set X)) (fun U ↦ U.val.isOpen)
    (fun x _ ↦ by
      obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
      exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hx⟩)
  have hcov : iSup (fun U : S ↦ (U.val : X.Opens)) = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    obtain ⟨U, hUS, hx⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ x))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨U, hUS⟩, hx⟩
  rw [topologicalKrullDim_eq_iSup_of_iSup_eq_top _ hcov, ← lt_top_iff_ne_top]
  have hfin (U : S) : topologicalKrullDim (U.val : X.Opens) < ⊤ := by
    rw [U.val.property.topologicalKrullDim_eq, lt_top_iff_ne_top]
    rcases subsingleton_or_nontrivial Γ(X, U.val) with h | h
    · rw [ringKrullDim_eq_bot_of_subsingleton]
      exact bot_ne_top
    · let := p.sectionsAlgebra U.val
      have := p.finiteType_sectionsAlgebra U.val.property
      have := Algebra.FiniteType.finiteRingKrullDim k (A := Γ(X, U.val))
      exact ringKrullDim_ne_top
  exact (iSup_le fun U ↦ Finset.le_sup (f := fun V : X.affineOpens ↦
    topologicalKrullDim (V : X.Opens)) U.property).trans_lt
      ((Finset.sup_lt_iff bot_lt_top).mpr fun U hU ↦ hfin ⟨U, hU⟩)

/-- In a quasi-compact scheme locally of finite type over a field, every ascending chain of
irreducible closed subsets stabilises. -/
lemma wellFoundedGT_irreducibleCloseds_of_compactSpace [LocallyOfFiniteType p] [CompactSpace X] :
    WellFoundedGT (IrreducibleCloseds X) :=
  IrreducibleCloseds.wellFoundedGT_of_topologicalKrullDim_ne_top
    (topologicalKrullDim_ne_top_of_compactSpace p)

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
  · rcases isEmpty_or_nonempty U with h | _
    · exact (@topologicalKrullDim_eq_bot_of_isEmpty _ _ h).trans_le bot_le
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

/-- A nonempty affine scheme with an open immersion into an integral scheme locally of finite type
over a field has the dimension of the target. -/
lemma topologicalKrullDim_eq_of_isOpenImmersion [LocallyOfFiniteType p] {W : Scheme.{u}}
    (f : W ⟶ X) [IsOpenImmersion f] [IsAffine W] [Nonempty W] :
    topologicalKrullDim W = topologicalKrullDim X := by
  have : Nonempty f.opensRange := ⟨⟨_, Classical.arbitrary W, rfl⟩⟩
  rw [topologicalKrullDim_eq_of_isAffineOpen p (isAffineOpen_opensRange f)]
  exact f.isOpenEmbedding.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq

/-- **Dimension of products.** For integral schemes `X` and `Y` locally of finite type over a
field `k`, `dim (X ×ₖ Y) = dim X + dim Y`. -/
theorem topologicalKrullDim_pullback {Y : Scheme.{u}} [IsIntegral Y] (q : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [LocallyOfFiniteType q] :
    topologicalKrullDim (pullback p q : Scheme.{u}) =
      topologicalKrullDim X + topologicalKrullDim Y := by
  let 𝒰 := X.affineCover
  let 𝒱 := Y.affineCover
  have e : topologicalKrullDim (pullback p q : Scheme.{u}) = ⨆ ij : 𝒰.I₀ × 𝒱.I₀,
      topologicalKrullDim (pullback (𝒰.f ij.1 ≫ p) (𝒱.f ij.2 ≫ q) : Scheme.{u}) :=
    (Scheme.Pullback.openCoverOfLeftRight 𝒰 𝒱 p q).topologicalKrullDim_eq_iSup
  rw [e]
  refine le_antisymm (iSup_le fun ⟨i, j⟩ ↦ ?_) ?_
  · rcases isEmpty_or_nonempty (𝒰.X i) with _ | _
    · have : IsEmpty (pullback (𝒰.f i ≫ p) (𝒱.f j ≫ q) : Scheme.{u}) :=
        ⟨fun z ↦ isEmptyElim ((pullback.fst (𝒰.f i ≫ p) (𝒱.f j ≫ q)).base z :)⟩
      exact topologicalKrullDim_eq_bot_of_isEmpty.trans_le bot_le
    rcases isEmpty_or_nonempty (𝒱.X j) with _ | _
    · have : IsEmpty (pullback (𝒰.f i ≫ p) (𝒱.f j ≫ q) : Scheme.{u}) :=
        ⟨fun z ↦ isEmptyElim ((pullback.snd (𝒰.f i ≫ p) (𝒱.f j ≫ q)).base z :)⟩
      exact topologicalKrullDim_eq_bot_of_isEmpty.trans_le bot_le
    rw [topologicalKrullDim_pullback_of_isAffine,
      topologicalKrullDim_eq_of_isOpenImmersion p (𝒰.f i),
      topologicalKrullDim_eq_of_isOpenImmersion q (𝒱.f j)]
  · obtain ⟨x⟩ := ‹IsIntegral X›.nonempty
    obtain ⟨y⟩ := ‹IsIntegral Y›.nonempty
    have : Nonempty (𝒰.X (𝒰.idx x)) := ⟨(𝒰.covers x).choose⟩
    have : Nonempty (𝒱.X (𝒱.idx y)) := ⟨(𝒱.covers y).choose⟩
    refine le_of_eq_of_le ?_ (le_iSup _ (𝒰.idx x, 𝒱.idx y))
    rw [topologicalKrullDim_pullback_of_isAffine,
      topologicalKrullDim_eq_of_isOpenImmersion p (𝒰.f _),
      topologicalKrullDim_eq_of_isOpenImmersion q (𝒱.f _)]

end Field

end AlgebraicGeometry
