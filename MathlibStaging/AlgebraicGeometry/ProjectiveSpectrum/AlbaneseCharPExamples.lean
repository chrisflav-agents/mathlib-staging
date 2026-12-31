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

/-- **Projective varieties over any field have Albanese morphisms** (given a rational point), in
every characteristic. -/
example {K S : Type u} [Field K] [CommRing S] [Algebra K S] (𝒜 : ℕ → Submodule K S)
    [GradedAlgebra 𝒜] [IsDomain S] [Algebra.FiniteType K S] (X : Over (Spec (.of K)))
    [GeometricallyIntegral X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) (h𝒜 : Algebra.adjoin K (𝒜 1 : Set S) = ⊤)
    (e : X ≅ Proj.over 𝒜) :
    ∃ (A : Over (Spec (.of K))) (_ : GrpObj A) (α : X ⟶ A),
      IsAlbaneseHom α ∧ x₀ ≫ α = MonObj.one :=
  Over.exists_isAlbaneseHom_of_point_of_iso_proj 𝒜 X x₀ h𝒜 e

/-- **Projective varieties over any field have Albanese torsors**, without a rational point. -/
example {K S : Type u} [Field K] [CommRing S] [Algebra K S] (𝒜 : ℕ → Submodule K S)
    [GradedAlgebra 𝒜] [IsDomain S] [Algebra.FiniteType K S] (X : Over (Spec (.of K)))
    [GeometricallyIntegral X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    (h𝒜 : Algebra.adjoin K (𝒜 1 : Set S) = ⊤) (e : X ≅ Proj.over 𝒜) :
    ∃ (A P : Over (Spec (.of K))) (_ : GrpObj A) (_ : ModObj A P) (α : X ⟶ P),
      IsAlbaneseTorsor A α :=
  Over.exists_isAlbaneseTorsor_of_iso_proj 𝒜 X h𝒜 e
