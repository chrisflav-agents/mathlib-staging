/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.AlgClosed.AlbaneseTorsor

/-!
# Examples: Albanese torsors over arbitrary fields

Usage examples (tests) for `MathlibStaging.AlgebraicGeometry.AlgClosed.AlbaneseTorsor`.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Over

variable {K : Type u} [Field K]

/-- Over any field, an Albanese cocycle of a geometrically integral scheme of finite type is the
difference cocycle of an Albanese torsor. -/
example {X A : Over (Spec (.of K))} [GrpObj A] [GeometricallyIntegral X.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [Nonempty X.left] {δ : X ⊗ X ⟶ A}
    (hδ : IsAlbaneseCocycle δ) :
    ∃ (P : Over (Spec (.of K))) (_ : ModObj A P) (_ : IsTorsor A P) (α : X ⟶ P),
      torsorDiffHom A α = δ ∧ IsAlbaneseTorsor A α :=
  hδ.exists_isAlbaneseTorsor_of_geometricallyReduced

/-- Over any field `K`, a geometrically integral scheme of finite type has an Albanese torsor as
soon as its base change to an algebraic closure of `K` has an Albanese morphism (for some
point). -/
example (X : Over (Spec (.of K))) [GeometricallyIntegral X.hom] [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom]
    (x₀ : 𝟙_ (Over (Spec (.of (AlgebraicClosure K)))) ⟶
      (Over.pullback (specOver K (AlgebraicClosure K)).hom).obj X)
    (h : ∃ (A : Over (Spec (.of (AlgebraicClosure K)))) (_ : GrpObj A)
      (α : (Over.pullback (specOver K (AlgebraicClosure K)).hom).obj X ⟶ A), IsAlbaneseHom α) :
    ∃ (A P : Over (Spec (.of K))) (_ : GrpObj A) (_ : ModObj A P) (α : X ⟶ P),
      IsAlbaneseTorsor A α :=
  exists_isAlbaneseTorsor_of_pullback _ X x₀ h
