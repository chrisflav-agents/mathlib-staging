/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.ProjectiveSpectrum.AlbaneseCharP

/-!
# Examples: the Albanese variety in positive characteristic

Usage examples (tests) for `MathlibStaging.AlgebraicGeometry.ProjectiveSpectrum.AlbaneseCharP`.
-/

open CategoryTheory MonoidalCategory AlgebraicGeometry

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {S : Type u} [CommRing S] [Algebra k S]
  (𝒜 : ℕ → Submodule k S) [GradedAlgebra 𝒜] [IsDomain S] [Algebra.FiniteType k S]

/-- **Every projective variety over an algebraically closed field has an Albanese morphism.** -/
example (X : Over (Spec (.of k))) [GeometricallyIntegral X.hom] [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] (h𝒜 : Algebra.adjoin k (𝒜 1 : Set S) = ⊤) (e : X ≅ Proj.over 𝒜) :
    ∃ (A : Over (Spec (.of k))) (_ : GrpObj A) (α : X ⟶ A), IsAlbaneseHom α :=
  Over.exists_isAlbaneseHom_of_iso_proj_of_isAlgClosed 𝒜 X h𝒜 e

/-- **Albanese torsors in characteristic `p`**, over any field whose algebraic closure makes `X`
projective. -/
example {K : Type u} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (f : Spec (.of k) ⟶ Spec (.of K)) (X : Over (Spec (.of K))) [GeometricallyIntegral X.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] (h𝒜 : Algebra.adjoin k (𝒜 1 : Set S) = ⊤)
    (e : (Over.pullback f).obj X ≅ Proj.over 𝒜) :
    ∃ (A P : Over (Spec (.of K))) (_ : GrpObj A) (_ : ModObj A P) (α : X ⟶ P),
      IsAlbaneseTorsor A α :=
  Over.exists_isAlbaneseTorsor_of_pullback_iso_proj_of_charP 𝒜 p f X h𝒜 e

/-- The normalization satisfies Serre's condition. -/
example (X : Over (Spec (.of k))) [IsIntegral X.left] (p : ℕ) [Fact p.Prime] :
    Over.IsPowClosed (Over.normalization X) p :=
  Over.isPowClosed_normalization X p
