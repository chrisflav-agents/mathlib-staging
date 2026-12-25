/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} {K : Type u} [Field K] [IsAlgClosed K]

/-- If `X` is an integral scheme that is universally closed over an algebraically closed field `K`
(for example proper), then the structure map `K → Γ(X, ⊤)` is an isomorphism, i.e. every global
function on `X` is constant. -/
instance isIso_appTop_of_universallyClosed (f : X ⟶ Spec (.of K)) [IsIntegral X]
    [UniversallyClosed f] : IsIso f.appTop := by
  let F := (Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop
  have hF : F.hom.IsIntegral := by
    apply RingHom.isIntegral_respectsIso.2 (e := (Scheme.ΓSpecIso _).symm.commRingCatIsoToRingEquiv)
    exact isIntegral_appTop_of_universallyClosed f
  have : IsIso F := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact IsAlgClosed.ringHom_bijective_of_isIntegral F.hom hF
  have : f.appTop = (Scheme.ΓSpecIso (.of K)).hom ≫ F := by simp [F]
  rw [this]
  infer_instance

/-- If `X` is an integral scheme that is universally closed over an algebraically closed field `K`
(for example proper), then every morphism from `X` to an affine scheme is constant: it factors
through the structure morphism `X ⟶ Spec K`. -/
theorem exists_eq_comp_of_universallyClosed_of_isAffine (f : X ⟶ Spec (.of K)) [IsIntegral X]
    [UniversallyClosed f] (g : X ⟶ Y) [IsAffine Y] :
    ∃ s : Spec (.of K) ⟶ Y, g = f ≫ s := by
  refine ⟨(Spec (.of K)).toSpecΓ ≫ Spec.map (g.appTop ≫ inv f.appTop) ≫ Y.isoSpec.inv, ?_⟩
  rw [← Category.assoc, ← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc,
    Category.assoc, ← Spec.map_comp_assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
    ← Scheme.toSpecΓ_naturality_assoc, ← Scheme.isoSpec_hom, Iso.hom_inv_id, Category.comp_id]

/-- A variant of `exists_eq_comp_of_universallyClosed_of_isAffine` for `K`-morphisms: if `X` is an
integral scheme that is universally closed over an algebraically closed field `K`, then every
`K`-morphism from `X` to an affine `K`-scheme factors through a `K`-point. -/
theorem exists_eq_comp_of_universallyClosed_of_isAffine' (f : X ⟶ Spec (.of K)) [IsIntegral X]
    [UniversallyClosed f] (q : Y ⟶ Spec (.of K)) (g : X ⟶ Y) (hg : g ≫ q = f) [IsAffine Y] :
    ∃ s : Spec (.of K) ⟶ Y, s ≫ q = 𝟙 _ ∧ g = f ≫ s := by
  obtain ⟨s, rfl⟩ := exists_eq_comp_of_universallyClosed_of_isAffine f g
  refine ⟨s, ext_of_isAffine ?_, rfl⟩
  rw [← cancel_mono f.appTop, ← Scheme.Hom.comp_appTop, ← Category.assoc, hg]
  simp

end AlgebraicGeometry
