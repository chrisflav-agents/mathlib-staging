/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.AlgClosed.AlbanesePurelyInseparable

/-!
# Examples: base change of the Albanese variety along purely inseparable extensions

Usage examples (tests) for `MathlibStaging.AlgebraicGeometry.AlgClosed.AlbanesePurelyInseparable`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.Obj

variable {K : Type u} [Field K]

/-- **The Albanese variety of a projective variety commutes with base change to an algebraic
closure**, over any field `K`, perfect or not. -/
example (X : Over (Spec (.of K))) [GeometricallyIntegral X.hom] [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] {S : Type u} [CommRing S] [Algebra K S] {𝒜 : ℕ → Submodule K S}
    [GradedAlgebra 𝒜] [IsDomain S] [Algebra.FiniteType K S]
    (h𝒜 : Algebra.adjoin K (𝒜 1 : Set S) = ⊤) (e : X ≅ Proj.over 𝒜)
    {A : Over (Spec (.of K))} [GrpObj A] {δ : X ⊗ X ⟶ A} (hδ : IsAlbaneseCocycle δ) :
    IsAlbaneseCocycle
      (Functor.LaxMonoidal.μ (Over.pullback
          (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))) X X ≫
        (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))).map δ) :=
  hδ.pullback_of_normal_of_iso_proj h𝒜 e

/-- Cocycles on a proper geometrically integral scheme with values in a commutative separated
group scheme of finite type factor through an abelian subvariety. -/
example {X G : Over (Spec (.of K))} [GeometricallyIntegral X.hom] [IsProper X.hom] [GrpObj G]
    [IsCommMonObj G] [IsSeparated G.hom] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom]
    (ε : X ⊗ X ⟶ G) (hε : Over.IsCocycle ε) :
    ∃ (C : Over (Spec (.of K))) (_ : GrpObj C) (i : C ⟶ G) (ε₀ : X ⊗ X ⟶ C),
      IsAbelianVariety C ∧ IsMonHom i ∧ Mono i ∧ ε₀ ≫ i = ε :=
  Over.exists_comp_eq_of_isCocycle ε hε
