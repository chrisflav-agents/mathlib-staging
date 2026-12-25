/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace

namespace AlgebraicGeometry

universe u

variable {X Y Z W : Scheme.{u}}

/-- A quasi-compact morphism is scheme-theoretically dominant onto its scheme-theoretic image. -/
instance Scheme.Hom.isSchemeTheoreticallyDominant_toImage (f : X ⟶ Y) [QuasiCompact f] :
    IsSchemeTheoreticallyDominant f.toImage := by
  refine ⟨Scheme.IdealSheafData.ext_of_iSup_eq_top (ι := Y.affineOpens)
    (fun U ↦ ⟨f.imageι ⁻¹ᵁ U, U.property.preimage _⟩) (eq_top_iff.mpr fun x _ ↦ ?_) fun U ↦ ?_⟩
  · obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (f.imageι x)) isOpen_univ
    exact Opens.mem_iSup.mpr ⟨⟨U, hU⟩, hxU⟩
  · rw [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply,
      ← RingHom.injective_iff_ker_eq_bot]
    exact f.toImage_app_injective U

/-- Precomposing with a scheme-theoretically dominant morphism does not change the kernel. -/
lemma Scheme.Hom.ker_comp_of_isSchemeTheoreticallyDominant (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsSchemeTheoreticallyDominant f] : (f ≫ g).ker = g.ker := by
  rw [Scheme.Hom.ker_comp, f.ker_eq_bot, Scheme.IdealSheafData.map_bot]

/-- Let `i` be a closed immersion and `p` a scheme-theoretically dominant morphism. If `p ≫ f`
factors through `i`, then the kernel of `i` is contained in the kernel of `f`, so that `f` itself
factors through `i` (`IsClosedImmersion.lift`). -/
lemma IsClosedImmersion.ker_le_ker_of_comp_eq (i : Z ⟶ Y) (p : W ⟶ X) (f : X ⟶ Y) (g : W ⟶ Z)
    [IsSchemeTheoreticallyDominant p] (h : p ≫ f = g ≫ i) : i.ker ≤ f.ker := by
  rw [← p.ker_comp_of_isSchemeTheoreticallyDominant f, h]
  exact Scheme.Hom.le_ker_comp g i

section field

variable {S : Scheme.{u}} [Subsingleton S] [IsIntegral S]

/-- Let `f : X ⟶ Y` be a quasi-compact scheme-theoretically dominant morphism, where `Y` lies over
the spectrum `S` of a field. Then the base change of `f` along a morphism `Spec K ⟶ S` from the
spectrum of a field is again scheme-theoretically dominant, and its source is the base change of
`X`. -/
lemma IsSchemeTheoreticallyDominant.pullback_snd_of_isPullback (f : X ⟶ Y) (pY : Y ⟶ S)
    [IsSchemeTheoreticallyDominant f] [QuasiCompact f] {K : Type u} [Field K]
    (y : Spec (.of K) ⟶ S) {Z : Scheme.{u}} {fst : Z ⟶ Y} {snd : Z ⟶ Spec (.of K)}
    (h : IsPullback fst snd pY y) :
    IsSchemeTheoreticallyDominant (pullback.snd f fst) ∧
      IsPullback (pullback.fst f fst) (pullback.snd f fst ≫ snd) (f ≫ pY) y := by
  have : Flat fst := MorphismProperty.of_isPullback h.flip (inferInstanceAs (Flat y))
  exact ⟨inferInstance, (IsPullback.of_hasPullback f fst).paste_vert h⟩

end field

end AlgebraicGeometry
