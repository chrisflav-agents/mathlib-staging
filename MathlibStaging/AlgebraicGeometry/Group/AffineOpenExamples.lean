/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.Group.AffineOpen
public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-!
# Examples: affine opens of smooth group schemes and Galois descent of their forms

Usage examples (tests) for `MathlibStaging.AlgebraicGeometry.Group.AffineOpen`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- Two points of a smooth, geometrically irreducible group scheme lie in a common affine open. -/
example {A : Over (Spec (.of K))} [GrpObj A] [Smooth A.hom] [GeometricallyIrreducible A.hom]
    (x y : A.left) : ∃ U : A.left.Opens, IsAffineOpen U ∧ x ∈ U ∧ y ∈ U := by
  obtain ⟨U, hU, h⟩ := Over.exists_isAffineOpen_subset (A := A) (s := {x, y}) (by simp)
  exact ⟨U, hU, h (by simp), h (by simp)⟩

/-- **Galois descent of forms of smooth group schemes.** A smooth, geometrically irreducible group
scheme `A` over `L` with any semilinear action of `Gal(L/K)` (for example a twisted action
`t_{c σ} ∘ σ` by a cocycle `c`) is the base change of a `K`-scheme. -/
example {A : Over (Spec (.of L))} [GrpObj A] [Smooth A.hom] [GeometricallyIrreducible A.hom]
    (ρ : A.left.SemilinearAction Gal(L/K) A.hom) :
    IsPullback (ρ.toDescent K) A.hom (ρ.descentToSpec K)
      (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
  ρ.isPullback_toDescent K

/-- The descent of a twisted form of a smooth, geometrically irreducible group scheme is smooth
over `K`. -/
example {A : Over (Spec (.of L))} [GrpObj A] [Smooth A.hom] [GeometricallyIrreducible A.hom]
    (ρ : A.left.SemilinearAction Gal(L/K) A.hom) : Smooth (ρ.descentToSpec K) :=
  ρ.descentToSpec_of_descendsAlong K @Smooth ‹_›
