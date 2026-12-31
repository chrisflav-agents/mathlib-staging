/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.ProjectiveSpectrum.BaseChange

/-!
# Examples: base change of `Proj`

Usage examples (tests) for `MathlibStaging.AlgebraicGeometry.ProjectiveSpectrum.BaseChange`.
-/

open CategoryTheory AlgebraicGeometry TensorProduct HomogeneousLocalization

universe u

/-- The degree zero part of a localization commutes with flat base change. -/
example {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] (𝒜 : ℕ → Submodule R A)
    [GradedAlgebra 𝒜] (S : Type u) [CommRing S] [Algebra R S] [Module.Flat R S] {f : A} {d : ℕ}
    (hf : f ∈ 𝒜 d) : Function.Bijective (Away.baseChangeHom 𝒜 S f) :=
  Away.bijective_baseChangeHom S hf

/-- `Proj` commutes with flat base change. -/
example {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] (𝒜 : ℕ → Submodule R A)
    [GradedAlgebra 𝒜] (S : Type u) [CommRing S] [Algebra R S] [Module.Flat R S] :
    IsPullback (Proj.baseChangeMap 𝒜 S) (Proj.toSpec (GradedAlgebra.baseChangeGrading 𝒜 S))
      (Proj.toSpec 𝒜) (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  Proj.isPullback_baseChangeMap 𝒜 S

/-- **Projective varieties stay projective after a field extension**: `X_L ≅ Proj (L ⊗[K] S)`,
with `L ⊗[K] S` a domain generated in degree `1`. -/
example {K S : Type u} [Field K] [CommRing S] [Algebra K S] (𝒜 : ℕ → Submodule K S)
    [GradedAlgebra 𝒜] [IsDomain S] (X : Over (Spec (.of K))) [GeometricallyIntegral X.hom]
    (h𝒜 : Algebra.adjoin K (𝒜 1 : Set S) = ⊤) (e : X ≅ Proj.over 𝒜) (L : Type u) [Field L]
    [Algebra K L] :
    IsDomain (L ⊗[K] S) ∧
      Algebra.adjoin L ((𝒜 1).baseChange L : Set (L ⊗[K] S)) = ⊤ ∧
      Nonempty ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).obj X ≅
        Proj.over (GradedAlgebra.baseChangeGrading 𝒜 L)) :=
  ⟨Over.isDomain_tensorProduct_of_iso_proj X h𝒜 e L, Proj.adjoin_baseChange_eq_top 𝒜 L h𝒜,
    ⟨(Over.pullback _).mapIso e ≪≫ Proj.pullbackOverIso 𝒜 L⟩⟩
