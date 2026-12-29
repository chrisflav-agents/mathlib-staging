/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.SeparablePoints
public import Mathlib.AlgebraicGeometry.AffineSpace

/-!
# Examples of separable points

Usage examples (tests) for `MathlibStaging.AlgebraicGeometry.SeparablePoints`.
-/

universe u

open CategoryTheory AlgebraicGeometry

/-- Every nonempty open of affine `n`-space over a field has a point over a finite Galois
extension. -/
example {K : Type u} [Field K] (n : Type u) [Finite n] {U : (𝔸(n; Spec (.of K))).Opens}
    (hU : (U : Set (𝔸(n; Spec (.of K)))).Nonempty) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L), FiniteDimensional K L ∧ IsGalois K L ∧
      ∃ g : Spec (.of L) ⟶ 𝔸(n; Spec (.of K)),
        g ≫ 𝔸(n; Spec (.of K)) ↘ Spec (.of K) = Spec.map (CommRingCat.ofHom (algebraMap K L)) ∧
        Set.range g ⊆ U :=
  Smooth.exists_fromSpec_isGalois _ hU

/-- A nonzero smooth algebra over a field has a closed point with finite separable residue
field. -/
example {K S : Type*} [Field K] [CommRing S] [Algebra K S] [Algebra.Smooth K S] [Nontrivial S] :
    ∃ (m : Ideal S) (_ : m.IsMaximal), Module.Finite K m.ResidueField ∧
      Algebra.IsSeparable K m.ResidueField :=
  Algebra.Smooth.exists_isMaximal_finite_isSeparable

/-- A nonempty scheme that is geometrically reduced and locally of finite type over an arbitrary
(possibly imperfect) field has a point over a finite Galois extension. -/
example {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) [GeometricallyReduced f]
    [LocallyOfFiniteType f] [Nonempty X] :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L), FiniteDimensional K L ∧ IsGalois K L ∧
      ∃ g : Spec (.of L) ⟶ X, g ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
  obtain ⟨L, _, _, _, _, g, hg, -⟩ :=
    exists_fromSpec_isGalois_of_geometricallyReduced f (U := ⊤) Set.univ_nonempty
  exact ⟨L, _, _, inferInstance, inferInstance, g, hg⟩

/-- The smooth locus of a geometrically integral scheme of finite type over a field is dense. -/
example {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) [GeometricallyIntegral f]
    [LocallyOfFiniteType f] : Dense (f.smoothLocus : Set X) :=
  f.dense_smoothLocus_of_geometricallyReduced

/-- A finitely generated field extension that is geometrically reduced is formally smooth. -/
example {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.EssFiniteType K L]
    [Algebra.IsGeometricallyReduced K L] : Algebra.FormallySmooth K L :=
  .of_isGeometricallyReduced
