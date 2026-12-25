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

/-- If `f : X ⟶ Y` is dominant, `X` is irreducible and `Y` is reduced, then `f.appLE V U e` is
injective for every nonempty `U`. -/
lemma Scheme.Hom.appLE_injective_of_isDominant [IrreducibleSpace X]
    [IsReduced Y] (f : X ⟶ Y) [IsDominant f] {U : X.Opens} {V : Y.Opens} (e : U ≤ f ⁻¹ᵁ V)
    [Nonempty U] : Function.Injective (f.appLE V U e) := by
  refine (injective_iff_map_eq_zero (f.appLE V U e).hom).mpr fun s hs ↦ ?_
  by_contra h
  rw [← basicOpen_eq_bot_iff, ← ne_eq, ← SetLike.coe_ne_coe, Opens.coe_bot,
    Set.ne_empty_iff_nonempty] at h
  obtain ⟨x, hx⟩ := f.denseRange.exists_mem_open (Y.basicOpen s).isOpen h
  obtain ⟨y, hyU, hy⟩ := nonempty_preirreducible_inter U.isOpen (f ⁻¹ᵁ Y.basicOpen s).isOpen
    ⟨_, (Classical.arbitrary U).property⟩ ⟨x, hx⟩
  have := X.basicOpen_appLE f U V e s
  rw [hs, Scheme.basicOpen_zero] at this
  exact (congrArg (y ∈ ·) this).mpr ⟨hyU, hy⟩

end AlgebraicGeometry
