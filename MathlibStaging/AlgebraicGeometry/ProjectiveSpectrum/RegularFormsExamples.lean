/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.ProjectiveSpectrum.RegularForms

/-!
# Examples: Albanese torsors of projective varieties

Usage examples (tests) for `MathlibStaging.AlgebraicGeometry.ProjectiveSpectrum.RegularForms`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry

variable {K : Type u} [Field K] [CharZero K] {S : Type u} [CommRing S] [IsDomain S]
  [Algebra (AlgebraicClosure K) S] [Algebra.FiniteType (AlgebraicClosure K) S]
  (𝒜 : ℕ → Submodule (AlgebraicClosure K) S) [GradedAlgebra 𝒜]
  (h𝒜 : Algebra.adjoin (AlgebraicClosure K) (𝒜 1 : Set S) = ⊤)

/-- A geometrically integral `K`-variety without a `K`-point that becomes isomorphic to `Proj S`
over the algebraic closure of `K` has an Albanese torsor. -/
example (X : Over (Spec (.of K))) [GeometricallyIntegral X.hom] [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom]
    (e : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))).obj X ≅
      Proj.over 𝒜) :
    ∃ (A P : Over (Spec (.of K))) (_ : GrpObj A) (_ : ModObj A P) (α : X ⟶ P),
      IsAlbaneseTorsor A α :=
  Over.exists_isAlbaneseTorsor_of_pullback_iso_proj 𝒜 _ X h𝒜 e

section CharZero

variable {k : Type u} [Field k] [CharZero k] {S : Type u} [CommRing S] [IsDomain S] [Algebra k S]
  [Algebra.FiniteType k S] (𝒜 : ℕ → Submodule k S) [GradedAlgebra 𝒜]
  (h𝒜 : Algebra.adjoin k (𝒜 1 : Set S) = ⊤)

/-- Over a field of characteristic zero, which is perfect and infinite, the regular differentials
of an integral `Proj S` form a finite-dimensional space. -/
example [IsIntegral (Proj 𝒜)] : FiniteDimensional k (Over.regularForms (Proj.over 𝒜)) :=
  Proj.finiteDimensional_regularForms h𝒜

end CharZero
