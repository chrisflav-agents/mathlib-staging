/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.AlgClosed.AlbaneseGaloisLimit

/-!
# Examples: group schemes and the Albanese variety over a Galois extension

Usage examples (tests) for `MathlibStaging.AlgebraicGeometry.Group.LimitDescent`,
`MathlibStaging.AlgebraicGeometry.Group.FiniteGaloisLimit` and
`MathlibStaging.AlgebraicGeometry.AlgClosed.AlbaneseGaloisLimit`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry FiniteGaloisIntermediateField
open scoped CategoryTheory.Obj

variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]

/-- A group scheme of finite type over `Ω` comes, as a group scheme, from a finite Galois
subextension. -/
example (B : Over (Spec (.of Ω))) [GrpObj B] [IsAbelianVariety B] :
    ∃ (L : (FiniteGaloisIntermediateField K Ω)ᵒᵖ) (B₀ : Over (Spec (.of L.unop))) (_ : GrpObj B₀)
      (e : (Over.pullback (X := Spec (.of Ω)) ((specCone K Ω).π.app L)).obj B₀ ≅ B),
      IsMonHom e.hom ∧ QuasiCompact B₀.hom ∧ QuasiSeparated B₀.hom ∧
        LocallyOfFinitePresentation B₀.hom :=
  Over.exists_grpObj_of_isLimit (isLimitSpecCone K Ω) B

/-- An abelian variety over `Ω` with a cocycle on `X_Ω` comes from an abelian variety with a
cocycle on `X_L`, for a finite Galois subextension `L`. -/
example (X : Over (Spec (.of K))) [QuasiCompact X.hom] [QuasiSeparated X.hom]
    (B : Over (Spec (.of Ω))) [GrpObj B] [IsAbelianVariety B]
    (ε : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).obj X ⊗
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).obj X ⟶ B)
    (hε : Over.IsCocycle ε) :
    ∃ (L : (FiniteGaloisIntermediateField K Ω)ᵒᵖ) (B' : Over (Spec (.of L.unop))) (_ : GrpObj B')
      (ε' : (Over.pullback (specToBase L.unop)).obj X ⊗ (Over.pullback (specToBase L.unop)).obj X ⟶
        B'), IsAbelianVariety B' ∧ Over.IsCocycle ε' :=
  have ⟨L, B', _, _, ε', hB', _, hε', _⟩ := Over.exists_isCocycle_of_isGalois X B ε hε
  ⟨L, B', _, ε', hB', hε'⟩

/-- Over an algebraic extension `Ω/K` (for example an algebraic closure of an imperfect field), an
abelian variety over `Ω` with a cocycle on `X_Ω` comes from an abelian variety with a cocycle on
`X_L`, for a finite subextension `L`. -/
example {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    (X : Over (Spec (.of K))) [QuasiCompact X.hom] [QuasiSeparated X.hom]
    (B : Over (Spec (.of Ω))) [GrpObj B] [IsAbelianVariety B]
    (ε : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).obj X ⊗
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).obj X ⟶ B)
    (hε : Over.IsCocycle ε) :
    ∃ (L : (FiniteIntermediateField K Ω)ᵒᵖ) (B' : Over (Spec (.of L.unop.val))) (_ : GrpObj B')
      (ε' : (Over.pullback (IntermediateField.specToBase L.unop.val)).obj X ⊗
        (Over.pullback (IntermediateField.specToBase L.unop.val)).obj X ⟶ B'),
        IsAbelianVariety B' ∧ Over.IsCocycle ε' :=
  have ⟨L, B', _, _, ε', hB', _, hε', _⟩ := Over.exists_isCocycle_of_isAlgebraic X B ε hε
  ⟨L, B', _, ε', hB', hε'⟩

/-- The Albanese variety of `X` commutes with base change to an algebraic
closure `Ω`, if `X_Ω` is projective. -/
example [IsAlgClosed Ω] (X : Over (Spec (.of K))) [GeometricallyIntegral X.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] {S : Type u} [CommRing S] [Algebra Ω S]
    {𝒜 : ℕ → Submodule Ω S} [GradedAlgebra 𝒜] [IsDomain S] [Algebra.FiniteType Ω S]
    (h𝒜 : Algebra.adjoin Ω (𝒜 1 : Set S) = ⊤)
    (e : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).obj X ≅ Proj.over 𝒜)
    {A : Over (Spec (.of K))} [GrpObj A] {δ : X ⊗ X ⟶ A} (hδ : IsAlbaneseCocycle δ) :
    IsAlbaneseCocycle
      (Functor.LaxMonoidal.μ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))) X X ≫
        (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).map δ) :=
  hδ.pullback_of_isAlgClosed_of_pullback_iso_proj h𝒜 e

/-- The Albanese morphism of `X` with a rational point commutes with base
change to an algebraic closure `Ω`, if `X_Ω` is projective. -/
example [IsAlgClosed Ω] (X : Over (Spec (.of K))) [GeometricallyIntegral X.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] {S : Type u} [CommRing S] [Algebra Ω S]
    {𝒜 : ℕ → Submodule Ω S} [GradedAlgebra 𝒜] [IsDomain S] [Algebra.FiniteType Ω S]
    (h𝒜 : Algebra.adjoin Ω (𝒜 1 : Set S) = ⊤)
    (e : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).obj X ≅ Proj.over 𝒜)
    {A : Over (Spec (.of K))} [GrpObj A] {δ : X ⊗ X ⟶ A} (hδ : IsAlbaneseCocycle δ)
    (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) :
    IsAlbaneseHom ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).map
      (CartesianMonoidalCategory.lift (𝟙 X) (CartesianMonoidalCategory.toUnit X ≫ x₀) ≫ δ)) :=
  hδ.isAlbaneseHom_pullback_of_isAlgClosed_of_pullback_iso_proj h𝒜 e x₀

/-- The Albanese torsor of `X` becomes trivial after base change to an
algebraic closure `Ω`, if `X_Ω` is projective. -/
example [IsAlgClosed Ω] (X : Over (Spec (.of K))) [GeometricallyIntegral X.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] {S : Type u} [CommRing S] [Algebra Ω S]
    {𝒜 : ℕ → Submodule Ω S} [GradedAlgebra 𝒜] [IsDomain S] [Algebra.FiniteType Ω S]
    (h𝒜 : Algebra.adjoin Ω (𝒜 1 : Set S) = ⊤)
    (e : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).obj X ≅ Proj.over 𝒜)
    {A P : Over (Spec (.of K))} [GrpObj A] [ModObj A P] [Over.IsTorsor A P] {α : X ⟶ P}
    (hα : IsAlbaneseCocycle (Over.torsorDiffHom A α)) :
    ∃ i : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).obj P ≅
        (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).obj A,
      IsAlbaneseHom ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).map α ≫
        i.hom) :=
  have ⟨i, _, hi⟩ := (hα.isAlbaneseTorsor_pullback_of_isAlgClosed_of_pullback_iso_proj h𝒜 e).2
  ⟨i, hi⟩

/-- **The Albanese variety of a projective variety commutes with base change to a separable
closure**, over any field `K` (perfect or not) and in every characteristic. -/
example {S : Type u} [CommRing S] [Algebra K S] (𝒜 : ℕ → Submodule K S) [GradedAlgebra 𝒜]
    [IsDomain S] [Algebra.FiniteType K S] (X : Over (Spec (.of K))) [GeometricallyIntegral X.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] (h𝒜 : Algebra.adjoin K (𝒜 1 : Set S) = ⊤)
    (e : X ≅ Proj.over 𝒜) {A : Over (Spec (.of K))} [GrpObj A] {δ : X ⊗ X ⟶ A}
    (hδ : IsAlbaneseCocycle δ) :
    letI 𝔅 := Over.pullback (Spec.map (CommRingCat.ofHom
      (algebraMap K (separableClosure K (AlgebraicClosure K)))))
    IsAlbaneseCocycle (Functor.LaxMonoidal.μ 𝔅 X X ≫ 𝔅.map δ) :=
  hδ.pullback_of_iso_proj h𝒜 e
