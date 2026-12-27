/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.AlgebraicGeometry.Restrict

/-!
-/

@[expose] public section

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

lemma isIso_morphismRestrict_congr {X Y : Scheme.{u}} {f g : X ⟶ Y}
    (e : f = g) (U : Y.Opens) : IsIso (f ∣_ U) ↔ IsIso (g ∣_ U) := by
  subst e; rfl

/-- Restrictions of isomorphisms are stable under base change: if `f'` is the base change of `f`
along `gY` and `f` restricts to an isomorphism over `U`, then `f'` restricts to an isomorphism over
the preimage of `U`. -/
lemma isIso_morphismRestrict_of_isPullback {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {gX : X' ⟶ X} {gY : Y' ⟶ Y} (H : IsPullback gX f' f gY) (U : Y.Opens) [IsIso (f ∣_ U)] :
    IsIso (f' ∣_ gY ⁻¹ᵁ U) := by
  have hU : IsIso (pullback.snd f U.ι) := by
    rw [← pullbackRestrictIsoRestrict_hom_morphismRestrict]; infer_instance
  let V := gY ⁻¹ᵁ U
  have H₁ : IsPullback (pullback.fst f' V.ι ≫ gX) (pullback.snd f' V.ι) f (gY ∣_ U ≫ U.ι) := by
    rw [morphismRestrict_ι]
    exact (IsPullback.of_hasPullback f' V.ι).paste_horiz H
  have H₂ : IsPullback (pullback.lift (pullback.fst f' V.ι ≫ gX) (pullback.snd f' V.ι ≫ gY ∣_ U)
      (by rw [H₁.w, Category.assoc]))
      (pullback.snd f' V.ι) (pullback.snd f U.ι) (gY ∣_ U) :=
    IsPullback.of_right (by simpa using H₁) (by simp) (IsPullback.of_hasPullback f U.ι)
  have : IsIso (pullback.snd f' V.ι) :=
    MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms _) H₂ hU
  rw [← pullbackRestrictIsoRestrict_hom_morphismRestrict] at this
  exact IsIso.of_isIso_comp_left (pullbackRestrictIsoRestrict f' V).hom _

end AlgebraicGeometry
