/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.EffectiveDescent.Galois
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-!
# Examples of Galois descent of schemes

Usage examples (tests) for `MathlibStaging.AlgebraicGeometry.EffectiveDescent.Galois`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- `Spec L` with the action of the Galois group is the base change of `Spec L^G`. -/
example : IsPullback ((Scheme.SemilinearAction.spec Gal(L/K) L).toAffineDescent K) (𝟙 _)
    ((Scheme.SemilinearAction.spec Gal(L/K) L).affineDescentToSpec K)
    (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
  Scheme.SemilinearAction.isPullback_toAffineDescent K _

/-- The base change of an affine `K`-scheme, with the Galois action on the second factor, is the
base change of the invariants of its ring of functions. -/
example {Y : Scheme.{u}} [IsAffine Y] (f : Y ⟶ Spec (.of K)) :
    IsPullback ((Scheme.SemilinearAction.baseChange Gal(L/K) f).toAffineDescent K)
      (pullback.snd _ _) ((Scheme.SemilinearAction.baseChange Gal(L/K) f).affineDescentToSpec K)
      (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
  Scheme.SemilinearAction.isPullback_toAffineDescent K _

/-- **Galois descent of separated schemes with a stable affine cover.** -/
example {X : Scheme.{u}} {p : X ⟶ Spec (.of L)} [IsSeparated p]
    (ρ : X.SemilinearAction Gal(L/K) p) (h : ∀ x : X, ∃ U : ρ.StableAffineOpens, x ∈ U.val) :
    letI := Scheme.SemilinearAction.HasStableAffineCover.of_isAffineHom_diagonal ρ h
    IsPullback (ρ.toDescent K) p (ρ.descentToSpec K)
      (Spec.map (CommRingCat.ofHom (algebraMap K L))) ∧
    ∀ σ : Gal(L/K), ρ.act σ ≫ ρ.toDescent K = ρ.toDescent K :=
  letI := Scheme.SemilinearAction.HasStableAffineCover.of_isAffineHom_diagonal ρ h
  ⟨ρ.isPullback_toDescent K, ρ.act_toDescent K⟩

/-- The pieces of the descent: the descent of a stable affine open is an open subscheme. -/
example {X : Scheme.{u}} {p : X ⟶ Spec (.of L)} (ρ : X.SemilinearAction Gal(L/K) p)
    [ρ.HasStableAffineCover] (U : ρ.StableAffineOpens) :
    IsOpenImmersion (ρ.descentι K U) :=
  inferInstance

/-- Equivariant morphisms of affine schemes descend, and the descent is compatible with the
base change. -/
example {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] {p : X ⟶ Spec (.of L)}
    {p' : Y ⟶ Spec (.of L)} {ρ : X.SemilinearAction Gal(L/K) p}
    {ρ' : Y.SemilinearAction Gal(L/K) p'} {f : Y ⟶ X} (hf : ρ.IsEquivariant ρ' f) :
    IsPullback (ρ'.toAffineDescent K) f (hf.affineDescentMap K) (ρ.toAffineDescent K) :=
  hf.isPullback_affineDescentMap K

/-- Descent is unique: the descent of `Y ×[Spec K] Spec L` is `Y`. -/
example {Y : Scheme.{u}} (f : Y ⟶ Spec (.of K))
    [(Scheme.SemilinearAction.baseChange Gal(L/K) (L := L) f).HasStableAffineCover] :
    (Scheme.SemilinearAction.baseChange Gal(L/K) (L := L) f).descent K ≅ Y :=
  asIso (Scheme.SemilinearAction.descentToBaseChange Gal(L/K) K f)

/-- Smoothness and universal closedness descend. -/
example {X : Scheme.{u}} {p : X ⟶ Spec (.of L)} (ρ : X.SemilinearAction Gal(L/K) p)
    [ρ.HasStableAffineCover] [Smooth p] [UniversallyClosed p] :
    Smooth (ρ.descentToSpec K) ∧ UniversallyClosed (ρ.descentToSpec K) :=
  ⟨ρ.descentToSpec_of_descendsAlong K @Smooth ‹_›,
    ρ.descentToSpec_of_descendsAlong K @UniversallyClosed ‹_›⟩

/-- **Galois descent of morphisms**: equivariant morphisms correspond to morphisms of the descents
over `Spec K`. -/
example {X Y : Scheme.{u}} {p : X ⟶ Spec (.of L)} {p' : Y ⟶ Spec (.of L)}
    (ρ : X.SemilinearAction Gal(L/K) p) (ρ' : Y.SemilinearAction Gal(L/K) p')
    [ρ.HasStableAffineCover] [ρ'.HasStableAffineCover] :
    {f : Y ⟶ X // ρ.IsEquivariant ρ' f} ≃
      {f₀ : ρ'.descent K ⟶ ρ.descent K // f₀ ≫ ρ.descentToSpec K = ρ'.descentToSpec K} :=
  ρ.isEquivariantEquiv K ρ'

/-- An equivariant morphism is the base change of its descent. -/
example {X Y : Scheme.{u}} {p : X ⟶ Spec (.of L)} {p' : Y ⟶ Spec (.of L)}
    {ρ : X.SemilinearAction Gal(L/K) p} {ρ' : Y.SemilinearAction Gal(L/K) p'}
    [ρ.HasStableAffineCover] [ρ'.HasStableAffineCover] {f : Y ⟶ X} (hf : ρ.IsEquivariant ρ' f) :
    IsPullback (ρ'.toDescent K) f (hf.descentMap K) (ρ.toDescent K) :=
  hf.isPullback_descentMap K

/-- `Gal(L/K)`-invariant morphisms out of `X` factor through the descent. -/
example {X T : Scheme.{u}} {p : X ⟶ Spec (.of L)} (ρ : X.SemilinearAction Gal(L/K) p)
    [ρ.HasStableAffineCover] (h : X ⟶ T) (hh : ∀ σ, ρ.act σ ≫ h = h) :
    ρ.toDescent K ≫ ρ.descDescent K h hh = h :=
  ρ.toDescent_descDescent K h hh

end
