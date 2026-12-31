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

section projective

open Over

variable (X : Over (Spec (.of K))) [GeometricallyIntegral X.hom] {S : Type u} [CommRing S]
  [Algebra K S] {𝒜 : ℕ → Submodule K S} [GradedAlgebra 𝒜] [IsDomain S] [Algebra.FiniteType K S]
  (h𝒜 : Algebra.adjoin K (𝒜 1 : Set S) = ⊤) (e : X ≅ Proj.over 𝒜)

include h𝒜 e

/-- **The Albanese variety of a projective variety commutes with base change to an algebraic
closure**, over any field `K`, perfect or not. -/
example {A : Over (Spec (.of K))} [GrpObj A] {δ : X ⊗ X ⟶ A} (hδ : IsAlbaneseCocycle δ) :
    letI 𝔅 := Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
    IsAlbaneseCocycle (Functor.LaxMonoidal.μ 𝔅 X X ≫ 𝔅.map δ) :=
  hδ.pullback_of_normal_of_iso_proj h𝒜 e

/-- **The Albanese morphism of a projective variety with a rational point commutes with base
change to an algebraic closure**, over any field `K`: the base change of `x ↦ δ(x, x₀)` is the
Albanese morphism of `X_{K̄}`. -/
example {A : Over (Spec (.of K))} [GrpObj A] {δ : X ⊗ X ⟶ A} (hδ : IsAlbaneseCocycle δ)
    (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) :
    letI 𝔅 := Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
    IsAlbaneseHom (𝔅.map (CartesianMonoidalCategory.lift (𝟙 X)
      (CartesianMonoidalCategory.toUnit X ≫ x₀) ≫ δ)) :=
  hδ.isAlbaneseHom_pullback_of_normal_of_iso_proj h𝒜 e x₀

/-- **The Albanese torsor of a projective variety commutes with base change to an algebraic
closure**, over any field `K`, and becomes trivial there: `P_{K̄} ≅ A_{K̄}` as torsors, turning
`α_{K̄}` into an Albanese morphism of `X_{K̄}`. -/
example {A P : Over (Spec (.of K))} [GrpObj A] [ModObj A P] [Over.IsTorsor A P] {α : X ⟶ P}
    (hα : IsAlbaneseCocycle (Over.torsorDiffHom A α)) :
    letI 𝔅 := Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
    IsAlbaneseTorsor (𝔅.obj A) (𝔅.map α) ∧
      ∃ i : 𝔅.obj P ≅ 𝔅.obj A,
        (letI := ModObj.regular (𝔅.obj A)
         haveI := Over.IsTorsor.regular (𝔅.obj A)
         IsEquivariant (𝟙 (𝔅.obj A)) i.hom) ∧
        letI 𝔅 := Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
    IsAlbaneseHom (𝔅.map α ≫ i.hom) :=
  hα.isAlbaneseTorsor_pullback_of_isAlgClosure_of_iso_proj h𝒜 e

/-- The Albanese torsor of a projective variety commutes with base change to a separable closure
(more generally, to any normal extension). -/
example {A P : Over (Spec (.of K))} [GrpObj A] [ModObj A P] [Over.IsTorsor A P] {α : X ⟶ P}
    (hα : IsAlbaneseCocycle (Over.torsorDiffHom A α)) :
    letI 𝔅s := Over.pullback (Spec.map (CommRingCat.ofHom
      (algebraMap K (separableClosure K (AlgebraicClosure K)))))
    IsAlbaneseTorsor (𝔅s.obj A) (𝔅s.map α) :=
  hα.isAlbaneseTorsor_pullback_of_normal_of_iso_proj h𝒜 e

end projective

/-- Cocycles on a proper geometrically integral scheme with values in a commutative separated
group scheme of finite type factor through an abelian subvariety. -/
example {X G : Over (Spec (.of K))} [GeometricallyIntegral X.hom] [IsProper X.hom] [GrpObj G]
    [IsCommMonObj G] [IsSeparated G.hom] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom]
    (ε : X ⊗ X ⟶ G) (hε : Over.IsCocycle ε) :
    ∃ (C : Over (Spec (.of K))) (_ : GrpObj C) (i : C ⟶ G) (ε₀ : X ⊗ X ⟶ C),
      IsAbelianVariety C ∧ IsMonHom i ∧ Mono i ∧ ε₀ ≫ i = ε :=
  Over.exists_comp_eq_of_isCocycle ε hε
