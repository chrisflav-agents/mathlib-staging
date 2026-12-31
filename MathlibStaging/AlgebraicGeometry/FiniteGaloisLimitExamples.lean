/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.FiniteGaloisLimit

/-!
# Examples: spreading out over a Galois extension

Usage examples (tests) for `MathlibStaging.AlgebraicGeometry.FiniteGaloisLimit` and
`MathlibStaging.AlgebraicGeometry.AffineTransitionLimit`: for a Galois extension `Ω/K` (for
example an algebraic closure of a perfect field), `Spec Ω = lim Spec L` over the finite Galois
subextensions `L`, so finitely presented data over `Ω` descends to some `L`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry FiniteGaloisIntermediateField

variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]

/-- An affine scheme of finite presentation over `Ω` is the base change of an affine scheme of
finite presentation over some finite Galois subextension `L`. -/
example {Y : Scheme.{u}} [IsAffine Y] (g : Y ⟶ Spec (.of Ω)) [LocallyOfFinitePresentation g] :
    ∃ (L : (FiniteGaloisIntermediateField K Ω)ᵒᵖ) (X : Scheme.{u}) (f : X ⟶ Spec (.of L.unop))
      (h : Y ⟶ X), IsAffine X ∧ LocallyOfFinitePresentation f ∧
        IsPullback h g f (Spec.map (CommRingCat.ofHom (algebraMap L.unop Ω))) :=
  Scheme.exists_isPullback_of_isAffine_of_isLimit _ _ (isLimitSpecCone K Ω) g

/-- A morphism over `Ω` from the base change of a qcqs scheme `X` over a finite Galois `L` to a
scheme `Y` locally of finite presentation over `L` comes from a larger finite Galois `L'`. -/
example {L : (FiniteGaloisIntermediateField K Ω)ᵒᵖ} {X Y : Scheme.{u}} (f : X ⟶ Spec (.of L.unop))
    [QuasiCompact f] [QuasiSeparated f] (g : Y ⟶ Spec (.of L.unop))
    [LocallyOfFinitePresentation g]
    (a : pullback f (Spec.map (CommRingCat.ofHom (algebraMap L.unop Ω))) ⟶ Y)
    (ha : a ≫ g = pullback.fst _ _ ≫ f) :
    ∃ (L' : Over L) (b : (baseChangeDiagram (specDiagram K Ω) f).obj L' ⟶ Y),
      b ≫ g = pullback.fst _ _ ≫ f ∧ (baseChangeCone _ (specCone K Ω) f).π.app L' ≫ b = a :=
  Scheme.exists_hom_of_isLimit _ _ (isLimitSpecCone K Ω) f g a ha

/-- Two schemes of finite presentation over a finite Galois `L` whose base changes to `Ω` are
isomorphic become isomorphic over a larger finite Galois `L'`. -/
example {L : (FiniteGaloisIntermediateField K Ω)ᵒᵖ} {X X' : Scheme.{u}}
    (f : X ⟶ Spec (.of L.unop)) [QuasiCompact f] [QuasiSeparated f]
    [LocallyOfFinitePresentation f] (f' : X' ⟶ Spec (.of L.unop)) [QuasiCompact f']
    [QuasiSeparated f'] [LocallyOfFinitePresentation f']
    (e : pullback f (Spec.map (CommRingCat.ofHom (algebraMap L.unop Ω))) ≅
      pullback f' (Spec.map (CommRingCat.ofHom (algebraMap L.unop Ω))))
    (he : e.hom ≫ pullback.snd _ _ = pullback.snd _ _) :
    ∃ (L' : Over L) (e' : (baseChangeDiagram (specDiagram K Ω) f).obj L' ≅
      (baseChangeDiagram (specDiagram K Ω) f').obj L'),
        e'.hom ≫ pullback.snd _ _ = pullback.snd _ _ :=
  have ⟨L', e', he', _⟩ := Scheme.exists_iso_of_isLimit _ _ (isLimitSpecCone K Ω) f f' e he
  ⟨L', e', he'⟩

/-- A qcqs scheme of finite presentation over `Ω` is the base change of a qcqs scheme of finite
presentation over some finite Galois subextension `L`. -/
example {Y : Scheme.{u}} (g : Y ⟶ Spec (.of Ω)) [QuasiCompact g] [QuasiSeparated g]
    [LocallyOfFinitePresentation g] :
    ∃ (L : (FiniteGaloisIntermediateField K Ω)ᵒᵖ) (X : Scheme.{u}) (f : X ⟶ Spec (.of L.unop))
      (h : Y ⟶ X), QuasiCompact f ∧ QuasiSeparated f ∧ LocallyOfFinitePresentation f ∧
        IsPullback h g f (Spec.map (CommRingCat.ofHom (algebraMap L.unop Ω))) :=
  Scheme.exists_isPullback_of_isLimit _ (isLimitSpecCone K Ω) g

/-- Over an algebraic extension `Ω/K`, for example an algebraic closure of an imperfect field, an
affine scheme of finite presentation over `Ω` is the base change of an affine scheme of finite
presentation over some finite subextension `L`. -/
example {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] {Y : Scheme.{u}}
    [IsAffine Y] (g : Y ⟶ Spec (.of Ω)) [LocallyOfFinitePresentation g] :
    ∃ (L : (FiniteIntermediateField K Ω)ᵒᵖ) (X : Scheme.{u}) (f : X ⟶ Spec (.of L.unop.val))
      (h : Y ⟶ X), IsAffine X ∧ LocallyOfFinitePresentation f ∧
        IsPullback h g f (Spec.map (CommRingCat.ofHom (algebraMap L.unop.val Ω))) :=
  Scheme.exists_isPullback_of_isAffine_of_isLimit _ _
    (FiniteIntermediateField.isLimitSpecCone K Ω) g
