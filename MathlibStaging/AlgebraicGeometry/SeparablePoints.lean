/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.RingTheory.Smooth.SeparablePoints
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import MathlibStaging.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Separable points of smooth schemes over a field

Let `X` be a smooth scheme over a field `K`. Every nonempty open of `X` contains a point whose
residue field is a finite separable extension of `K`
(`AlgebraicGeometry.Smooth.exists_fromSpec_finite_isSeparable`, stated with the morphism
`Spec κ ⟶ X` of such a point). Consequently every nonempty open of `X` has an `L`-point for some
finite Galois extension `L` of `K` (`AlgebraicGeometry.Smooth.exists_fromSpec_isGalois`): over a
separably closed field, rational points of smooth schemes are dense.

The algebraic input is `Algebra.Smooth.exists_isMaximal_finite_isSeparable`. The same holds for
schemes that are only geometrically reduced and locally of finite type over `K`, since their
smooth locus is dense (`AlgebraicGeometry.Scheme.Hom.dense_smoothLocus_of_geometricallyReduced`).

## Main results

* `AlgebraicGeometry.Smooth.exists_fromSpec_finite_isSeparable`: points with finite separable
  residue fields are dense in a smooth scheme over a field.
* `AlgebraicGeometry.Smooth.exists_fromSpec_isGalois`: every nonempty open of a smooth scheme over
  `K` has a point with values in a finite Galois extension of `K`.
* `AlgebraicGeometry.exists_fromSpec_finite_isSeparable_of_geometricallyReduced`,
  `AlgebraicGeometry.exists_fromSpec_isGalois_of_geometricallyReduced`: the same for geometrically
  reduced schemes locally of finite type over `K`.
* `AlgebraicGeometry.exists_fromSpec_isGalois_of_perfectField`: over a perfect field, every
  nonempty scheme locally of finite type has a point with values in a finite Galois extension.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))

/-- The `K`-point of `X` given by a `K`-algebra map from the sections of an affine open to a
field lies over `Spec K`. -/
lemma IsAffineOpen.SpecMap_fromSpec_comp {V : X.Opens} (hV : IsAffineOpen V) {L : Type u}
    [Field L] [Algebra K L] (φ : Γ(X, V) ⟶ .of L)
    (hφ : ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appLE ⊤ V le_top ≫ φ).hom = algebraMap K L) :
    Spec.map φ ≫ hV.fromSpec ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
  rw [← SpecMap_appLE_fromSpec f (isAffineOpen_top _) hV le_top, IsAffineOpen.fromSpec_top,
    Scheme.isoSpec_Spec_inv, ← Spec.map_comp_assoc, ← Spec.map_comp]
  exact congr_arg Spec.map (CommRingCat.hom_ext hφ)

/-- **Density of separable points.** Every nonempty open `U` of a smooth scheme `X` over a field
`K` contains a point whose residue field is a finite separable extension of `K`; here this is
stated with the morphism `Spec κ ⟶ X` over `Spec K` of such a point. -/
theorem Smooth.exists_fromSpec_finite_isSeparable [Smooth f] {U : X.Opens}
    (hU : (U : Set X).Nonempty) :
    ∃ (κ : Type u) (_ : Field κ) (_ : Algebra K κ), Module.Finite K κ ∧
      Algebra.IsSeparable K κ ∧ ∃ g : Spec (.of κ) ⟶ X,
        g ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K κ)) ∧ Set.range g ⊆ U := by
  obtain ⟨x, hx⟩ := hU
  obtain ⟨V, hV, hxV, hVU⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens) hx
  let φ := (Scheme.ΓSpecIso (.of K)).inv ≫ f.appLE ⊤ V le_top
  have hφ : φ.hom.Smooth := RingHom.Smooth.comp
    (RingHom.Smooth.of_bijective (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv))
    (HasRingHomProperty.appLE (P := @Smooth) f inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ _)
  algebraize [φ.hom]
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  obtain ⟨m, _, _, _⟩ := Algebra.Smooth.exists_isMaximal_finite_isSeparable (K := K) (S := Γ(X, V))
  refine ⟨m.ResidueField, inferInstance, inferInstance, inferInstance, inferInstance,
    Spec.map (CommRingCat.ofHom (algebraMap Γ(X, V) m.ResidueField)) ≫ hV.fromSpec, ?_, ?_⟩
  · refine hV.SpecMap_fromSpec_comp f _ ?_
    exact (IsScalarTower.algebraMap_eq K Γ(X, V) m.ResidueField).symm
  · rintro _ ⟨y, rfl⟩
    exact hVU (hV.range_fromSpec.le ⟨_, rfl⟩)

/-- A point of `X` with values in a finite separable extension `κ` of `K` gives a point with values
in a finite Galois extension `L` of `K` (the normal closure of `κ`), with the same image. -/
theorem exists_fromSpec_isGalois_of_finite_isSeparable {κ : Type u} [Field κ] [Algebra K κ]
    [Module.Finite K κ] [Algebra.IsSeparable K κ] (g : Spec (.of κ) ⟶ X)
    (hg : g ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K κ))) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L), FiniteDimensional K L ∧ IsGalois K L ∧
      ∃ g' : Spec (.of L) ⟶ X, g' ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K L)) ∧
        Set.range g' ⊆ Set.range g := by
  let L := IntermediateField.normalClosure K κ (AlgebraicClosure κ)
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance,
    Spec.map (CommRingCat.ofHom (algebraMap κ L)) ≫ g, ?_, ?_⟩
  · rw [Category.assoc, hg, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq]
  · rintro _ ⟨y, rfl⟩
    exact ⟨_, rfl⟩

/-- Every nonempty open `U` of a smooth scheme `X` over a field `K` has a point with values in a
finite Galois extension `L` of `K`. -/
theorem Smooth.exists_fromSpec_isGalois [Smooth f] {U : X.Opens} (hU : (U : Set X).Nonempty) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L), FiniteDimensional K L ∧ IsGalois K L ∧
      ∃ g : Spec (.of L) ⟶ X, g ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K L)) ∧
        Set.range g ⊆ U := by
  obtain ⟨κ, _, _, _, _, g, hg, hgU⟩ := exists_fromSpec_finite_isSeparable f hU
  obtain ⟨L, _, _, _, _, g', hg', hg'U⟩ := exists_fromSpec_isGalois_of_finite_isSeparable f g hg
  exact ⟨L, _, _, inferInstance, inferInstance, g', hg', hg'U.trans hgU⟩

/-- **Separable points of geometrically reduced schemes.** Let `X` be geometrically reduced and
locally of finite type over a field `K`. Every nonempty open `U` of `X` contains a point whose
residue field is a finite separable extension of `K`: the smooth locus of `X` is dense
(`AlgebraicGeometry.Scheme.Hom.dense_smoothLocus_of_geometricallyReduced`), and
`AlgebraicGeometry.Smooth.exists_fromSpec_finite_isSeparable` applies to it. -/
theorem exists_fromSpec_finite_isSeparable_of_geometricallyReduced [GeometricallyReduced f]
    [LocallyOfFiniteType f] {U : X.Opens} (hU : (U : Set X).Nonempty) :
    ∃ (κ : Type u) (_ : Field κ) (_ : Algebra K κ), Module.Finite K κ ∧
      Algebra.IsSeparable K κ ∧ ∃ g : Spec (.of κ) ⟶ X,
        g ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K κ)) ∧ Set.range g ⊆ U := by
  obtain ⟨x, hxU, hx⟩ :=
    f.dense_smoothLocus_of_geometricallyReduced.inter_open_nonempty U U.isOpen hU
  let W := U ⊓ f.smoothLocus
  have : Smooth (W.ι ≫ f) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq, eq_top_iff]
    rintro ⟨y, hy⟩ -
    exact hy.2
  obtain ⟨κ, _, _, _, _, g, hg, -⟩ := Smooth.exists_fromSpec_finite_isSeparable (W.ι ≫ f)
    (U := ⊤) ⟨⟨x, hxU, hx⟩, trivial⟩
  refine ⟨κ, _, _, inferInstance, inferInstance, g ≫ W.ι, by rwa [Category.assoc], ?_⟩
  rintro _ ⟨y, rfl⟩
  exact (g y).property.1

/-- Let `X` be geometrically reduced and locally of finite type over a field `K`. Every nonempty
open `U` of `X` has a point with values in a finite Galois extension `L` of `K`. Over a separably
closed field, rational points of geometrically reduced schemes of finite type are dense. -/
theorem exists_fromSpec_isGalois_of_geometricallyReduced [GeometricallyReduced f]
    [LocallyOfFiniteType f] {U : X.Opens} (hU : (U : Set X).Nonempty) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L), FiniteDimensional K L ∧ IsGalois K L ∧
      ∃ g : Spec (.of L) ⟶ X, g ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K L)) ∧
        Set.range g ⊆ U := by
  obtain ⟨κ, _, _, _, _, g, hg, hgU⟩ :=
    exists_fromSpec_finite_isSeparable_of_geometricallyReduced f hU
  obtain ⟨L, _, _, _, _, g', hg', hg'U⟩ := exists_fromSpec_isGalois_of_finite_isSeparable f g hg
  exact ⟨L, _, _, inferInstance, inferInstance, g', hg', hg'U.trans hgU⟩

/-- Over a perfect field `K`, a nonempty scheme locally of finite type over `K` has a point with
values in a finite Galois extension of `K`: the residue field of a closed point is finite over `K`
(`X` is Jacobson) and separable since `K` is perfect. -/
theorem exists_fromSpec_isGalois_of_perfectField [PerfectField K] [LocallyOfFiniteType f]
    [Nonempty X] :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L), FiniteDimensional K L ∧ IsGalois K L ∧
      ∃ g : Spec (.of L) ⟶ X, g ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
  have := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨x, -, hx⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := X))
    isClosed_univ.isLocallyClosed
  have hx : IsClosed {x} := hx
  rw [isClosed_singleton_iff_isClosedImmersion] at hx
  have : IsFinite (X.fromSpecResidueField x ≫ f) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  have hfin : (Spec.preimage (X.fromSpecResidueField x ≫ f)).hom.Finite := by
    rwa [← IsFinite.SpecMap_iff, Spec.map_preimage]
  let : Algebra K (X.residueField x) := (Spec.preimage (X.fromSpecResidueField x ≫ f)).hom.toAlgebra
  have : Module.Finite K (X.residueField x) := hfin
  obtain ⟨L, _, _, _, _, g, hg, -⟩ :=
    exists_fromSpec_isGalois_of_finite_isSeparable (κ := X.residueField x) f
      (X.fromSpecResidueField x) (Spec.map_preimage (X.fromSpecResidueField x ≫ f)).symm
  exact ⟨L, _, _, inferInstance, inferInstance, g, hg⟩

end AlgebraicGeometry
