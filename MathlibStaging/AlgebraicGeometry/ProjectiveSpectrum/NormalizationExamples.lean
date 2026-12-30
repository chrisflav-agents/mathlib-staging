/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.ProjectiveSpectrum.Normalization

/-!
# Examples: normalization of projective varieties in positive characteristic

Usage examples (tests) for `MathlibStaging.AlgebraicGeometry.ProjectiveSpectrum.Normalization` and
the separable graded Noether normalization behind it.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

variable {k : Type u} [Field k] {S : Type u} [CommRing S] [IsDomain S] [Algebra k S]
  [Algebra.FiniteType k S] (𝒜 : ℕ → Submodule k S) [GradedAlgebra 𝒜]
  (h𝒜 : Algebra.adjoin k (𝒜 1 : Set S) = ⊤)

/-- Over an infinite perfect field, e.g. `𝔽̄_p`, the regular differentials of an integral `Proj S`
form a finite-dimensional space. -/
example [PerfectField k] [Infinite k] [IsIntegral (Proj 𝒜)] :
    FiniteDimensional k (Over.regularForms (Proj.over 𝒜)) :=
  Proj.finiteDimensional_regularForms h𝒜

/-- Over an infinite perfect field, the normalization of a projective variety is geometrically
integral and of finite type. -/
example [PerfectField k] [Infinite k] (X : Over (Spec (.of k))) [GeometricallyIntegral X.hom]
    (e : X ≅ Proj.over 𝒜) :
    GeometricallyIntegral (Over.normalization X).hom ∧
      LocallyOfFiniteType (Over.normalization X).hom :=
  ⟨inferInstance, Over.locallyOfFiniteType_normalization_of_iso_proj X h𝒜 e⟩

/-- Over an algebraically closed field of any characteristic, a projective variety has an Albanese
morphism as soon as isogeny-maximal generating morphisms from its normalization pull back invariant
differentials injectively. -/
example [IsAlgClosed k] (X : Over (Spec (.of k))) [GeometricallyIntegral X.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] (e : X ≅ Proj.over 𝒜)
    (hinj : ∀ (C : Over (Spec (.of k))) [GrpObj C] [IsAbelianVariety C]
      (γ : Over.normalization X ⟶ C),
        haveI := Over.locallyOfFiniteType_normalization_of_iso_proj X h𝒜 e
        Over.IsIsogenyMaximal γ → Function.Injective
          (InvariantDifferential.pullbackAt γ (genericPoint (Over.normalization X).left))) :
    ∃ (A : Over (Spec (.of k))) (_ : GrpObj A) (α : X ⟶ A),
      IsAlbaneseHom α :=
  Over.exists_isAlbaneseHom_of_iso_proj_of_injective_normalization' X h𝒜 e hinj

/-- On every nonempty affine open `U` of the normalization of an integral scheme, a rational
function whose `p`-th power is a section over `U` is a section over `U` (Serre's condition
`R(V)^p ∩ 𝒪_P = 𝒪_P^p`). -/
example (X : Scheme.{u}) [IsIntegral X] {U : X.normalization.Opens} (hU : IsAffineOpen U)
    [Nonempty U] (p : ℕ) [Fact p.Prime] {t : X.normalization.functionField}
    {s : Γ(X.normalization, U)} (hs : X.normalization.germToFunctionField U s = t ^ p) :
    ∃ s' : Γ(X.normalization, U), X.normalization.germToFunctionField U s' = t :=
  X.exists_germToFunctionField_normalization_eq_of_pow hU (Fact.out : p.Prime).ne_zero hs

/-- Serre's condition `R(V)^p ∩ 𝒪_P = 𝒪_P^p` for the normalization `Over.normalization X` of an
integral scheme over `k`, as used by the characteristic-`p` Albanese construction: its underlying
scheme is the normalization `X.left.normalization`. -/
example (X : Over (Spec (.of k))) [IsIntegral X.left] {U : (Over.normalization X).left.Opens}
    (hU : IsAffineOpen U) [Nonempty U] (p : ℕ) [Fact p.Prime]
    {t : (Over.normalization X).left.functionField} {s : Γ((Over.normalization X).left, U)}
    (hs : (Over.normalization X).left.germToFunctionField U s = t ^ p) :
    ∃ s' : Γ((Over.normalization X).left, U),
      (Over.normalization X).left.germToFunctionField U s' = t :=
  -- `(Over.normalization X).left` unfolds to `X.left.normalization`, but instance search does not
  -- see through this unfolding: restate `U` as an open of `X.left.normalization` to transport the
  -- instance `Nonempty U`.
  let V : X.left.normalization.Opens := U
  have : Nonempty V := ‹Nonempty U›
  Scheme.exists_germToFunctionField_normalization_eq_of_pow X.left (U := V) hU
    (Fact.out : p.Prime).ne_zero hs
