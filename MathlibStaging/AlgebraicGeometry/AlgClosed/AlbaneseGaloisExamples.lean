/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.ProjectiveSpectrum.RegularForms

/-!
# Examples: Galois actions on Albanese varieties and base change

Usage examples (tests) for `MathlibStaging.AlgebraicGeometry.AlgClosed.AlbaneseGalois` and
`MathlibStaging.AlgebraicGeometry.Group.GaloisDescent`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  AlgebraicGeometry.Over
open scoped CategoryTheory.Obj

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  {X : Over (Spec (.of K))} [Nonempty X.left] [QuasiCompact X.hom]
  {A' : Over (Spec (.of L))} [GrpObj A']
  {δ' : (Over.pullback (specOver K L).hom).obj X ⊗ (Over.pullback (specOver K L).hom).obj X ⟶ A'}
  (hδ' : IsAlbaneseCocycle δ')

/-- The Galois group acts on the Albanese variety of `X_L`, making the Albanese cocycle
equivariant for the action through `L` on `X_L`. -/
example : (hδ'.galoisAction (galoisBaseChange Gal(L/K) X)).IsEquivariant
    ((galoisBaseChange Gal(L/K) X).prod (galoisBaseChange Gal(L/K) X)) δ'.left :=
  hδ'.isEquivariant_galoisAction _

/-- It acts by homomorphisms, and its descent is an abelian variety over `K`, the Albanese
variety of `X`. -/
example : ∃ (A : Over (Spec (.of K))) (_ : GrpObj A) (δ : X ⊗ X ⟶ A), IsAlbaneseCocycle δ := by
  obtain ⟨A, _, δ, -, hδ, -⟩ := hδ'.exists_isAlbaneseCocycle_of_isGaloisGroup Gal(L/K)
  exact ⟨A, _, δ, hδ⟩

/-- The Albanese variety of `X` base-changes to the Albanese variety of `X_L`. -/
example {A : Over (Spec (.of K))} [GrpObj A] {δ : X ⊗ X ⟶ A} (hδ : IsAlbaneseCocycle δ) :
    IsAlbaneseCocycle (Functor.LaxMonoidal.μ (Over.pullback (specOver K L).hom) X X ≫
      (Over.pullback (specOver K L).hom).map δ) :=
  hδ.pullback_of_isGalois hδ'

/-- The Albanese torsor of `X` base-changes to the Albanese torsor of `X_L`. -/
example {A P : Over (Spec (.of K))} [GrpObj A] [ModObj A P] [Over.IsTorsor A P] {α : X ⟶ P}
    (hα : IsAlbaneseCocycle (Over.torsorDiffHom A α)) :
    IsAlbaneseTorsor ((Over.pullback (specOver K L).hom).obj A)
      ((Over.pullback (specOver K L).hom).map α) :=
  hα.isAlbaneseTorsor_pullback_of_isGalois hδ'

/-- Two Galois actions on `A'` making `δ'` equivariant agree. -/
example (ρ : A'.left.SemilinearAction Gal(L/K) A'.hom)
    (hρ : ρ.IsEquivariant ((galoisBaseChange Gal(L/K) X).prod (galoisBaseChange Gal(L/K) X))
      δ'.left) :
    ρ = hδ'.galoisAction (galoisBaseChange Gal(L/K) X) :=
  hδ'.galoisAction_unique _ ρ hρ

/-- In characteristic zero, for a projective variety over an algebraic closure, the Albanese
variety exists over `K` and commutes with base change to a finite Galois extension. -/
example {k : Type u} [Field k] [IsAlgClosed k] [CharZero K] {S : Type u} [CommRing S]
    [Algebra k S] (𝒜 : ℕ → Submodule k S) [GradedAlgebra 𝒜] [IsDomain S]
    [Algebra.FiniteType k S] (h𝒜 : Algebra.adjoin k (𝒜 1 : Set S) = ⊤)
    (f : Spec (.of k) ⟶ Spec (.of L)) (Y : Over (Spec (.of K))) [GeometricallyIntegral Y.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    (e : (Over.pullback (f ≫ (specOver K L).hom)).obj Y ≅ Proj.over 𝒜) :
    ∃ (A : Over (Spec (.of K))) (_ : GrpObj A) (δ : Y ⊗ Y ⟶ A), IsAlbaneseCocycle δ ∧
      IsAlbaneseCocycle (Functor.LaxMonoidal.μ (Over.pullback (specOver K L).hom) Y Y ≫
        (Over.pullback (specOver K L).hom).map δ) := by
  obtain ⟨A, _, δ, hδ⟩ :=
    Over.exists_isAlbaneseCocycle_of_pullback_iso_proj 𝒜 (f ≫ (specOver K L).hom) Y h𝒜 e
  exact ⟨A, _, δ, hδ, Over.isAlbaneseCocycle_pullback_of_pullback_iso_proj 𝒜 f Y h𝒜 e hδ⟩

end
