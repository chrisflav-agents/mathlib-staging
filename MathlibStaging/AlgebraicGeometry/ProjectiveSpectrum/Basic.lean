/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-!
-/

@[expose] public section

open CategoryTheory HomogeneousLocalization

namespace AlgebraicGeometry.Proj

variable {σ A : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ)
  [GradedRing 𝒜]

/-- Restricted to `D₊(f)`, the structure map `Proj A ⟶ Spec A₀` is `A₀ → A_(f)` on sections. -/
lemma toSpecZero_appTop_map (f : A) {m : ℕ} (f_deg : f ∈ 𝒜 m) (hm : 0 < m) :
    (toSpecZero 𝒜).appTop ≫ (Proj 𝒜).presheaf.map (homOfLE le_top : basicOpen 𝒜 f ⟶ ⊤).op =
      (Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom (fromZeroRingHom 𝒜 _) ≫ awayToSection 𝒜 f := by
  have h := congrArg Scheme.Hom.appTop (awayι_toSpecZero 𝒜 f f_deg hm)
  rw [Scheme.Hom.comp_appTop, awayι, Scheme.Hom.comp_appTop] at h
  have h2 : (toSpecZero 𝒜).appTop ≫ (basicOpen 𝒜 f).ι.appTop =
      (Spec.map (CommRingCat.ofHom (fromZeroRingHom 𝒜 _))).appTop ≫
        (basicOpenToSpec 𝒜 f).appTop := by
    rw [← h, ← basicOpenIsoSpec_hom 𝒜 f f_deg hm, Category.assoc, Category.assoc,
      ← Scheme.Hom.comp_appTop (basicOpenIsoSpec 𝒜 f f_deg hm).hom, Iso.hom_inv_id,
      Scheme.Hom.id_appTop, Category.comp_id]
  have h3 := congrArg (· ≫ (basicOpen 𝒜 f).topIso.hom) h2
  simp only [Category.assoc] at h3
  have e : (basicOpenToSpec 𝒜 f).appTop = _ := basicOpenToSpec_app_top 𝒜 f
  rw [e, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Scheme.ΓSpecIso_naturality_assoc] at h3
  have e2 : (basicOpen 𝒜 f).ι.appTop ≫ (basicOpen 𝒜 f).topIso.hom =
      (Proj 𝒜).presheaf.map (homOfLE le_top : basicOpen 𝒜 f ⟶ ⊤).op :=
    ((Proj 𝒜).presheaf.map_comp _ _).symm
  rw [← h3, e2]

end AlgebraicGeometry.Proj
