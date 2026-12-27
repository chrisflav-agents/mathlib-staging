/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import MathlibStaging.AlgebraicGeometry.IdealSheaf.Subscheme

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

/-- The kernel of the base change of the closed immersion `f.imageι` along `g` is the pullback of
the kernel of `f`. -/
lemma Scheme.Hom.ker_pullbackSnd_imageι (f : X ⟶ Z) (g : Y ⟶ Z) :
    (pullback.snd f.imageι g).ker = f.ker.comap g := by
  rw [← pullbackSymmetry_hom_comp_fst, Scheme.Hom.ker_comp_of_isIso,
    Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, Scheme.IdealSheafData.ker_subschemeι]

/-- **The scheme-theoretic image commutes with flat base change.** For a quasi-compact
`f : X ⟶ S` and a flat `g : Y ⟶ S`, the kernel of the base change `pullback.snd f g` is the
pullback along `g` of the kernel of `f`. The comparison morphism
`pullback f g ⟶ pullback f.imageι g` is the base change of the scheme-theoretically dominant
`f.toImage` along a flat morphism, so it does not change kernels. -/
lemma Scheme.Hom.ker_pullbackSnd_of_flat (f : X ⟶ Z) (g : Y ⟶ Z) [QuasiCompact f] [Flat g] :
    (pullback.snd f g).ker = f.ker.comap g := by
  let h : pullback f g ⟶ pullback f.imageι g :=
    pullback.map f g f.imageι g f.toImage (𝟙 Y) (𝟙 Z) (by simp) (by simp)
  have hh : h ≫ pullback.snd f.imageι g = pullback.snd f g := by simp [h]
  have H : IsPullback h (pullback.fst f g) (pullback.fst f.imageι g) f.toImage :=
    IsPullback.of_right (by simpa [hh] using (IsPullback.of_hasPullback f g).flip)
      (by simp [h]) (IsPullback.of_hasPullback f.imageι g).flip
  have : IsSchemeTheoreticallyDominant h := .of_isPullback H.flip
  rw [← hh, h.ker_comp_of_isSchemeTheoreticallyDominant, ker_pullbackSnd_imageι]

/-- For a quasi-compact `f : X ⟶ S` and a flat `g : Y ⟶ S`, the scheme-theoretic image of the
base change `pullback.snd f g` is the base change of the scheme-theoretic image of `f`. -/
noncomputable def Scheme.Hom.imagePullbackSndIso (f : X ⟶ Z) (g : Y ⟶ Z) [QuasiCompact f]
    [Flat g] : (pullback.snd f g).image ≅ pullback f.imageι g :=
  have e : (pullback.snd f g).imageι.ker = (pullback.snd f.imageι g).ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, ker_pullbackSnd_of_flat, ker_pullbackSnd_imageι]
  have : IsIso (IsClosedImmersion.lift (pullback.snd f.imageι g) (pullback.snd f g).imageι
      e.ge) :=
    IsClosedImmersion.isIso_of_ker_eq _ (pullback.snd f.imageι g) _
      (IsClosedImmersion.lift_fac _ _ e.ge) e
  asIso (IsClosedImmersion.lift (pullback.snd f.imageι g) (pullback.snd f g).imageι e.ge)

@[reassoc (attr := simp)]
lemma Scheme.Hom.imagePullbackSndIso_hom_snd (f : X ⟶ Z) (g : Y ⟶ Z) [QuasiCompact f]
    [Flat g] :
    (imagePullbackSndIso f g).hom ≫ pullback.snd f.imageι g = (pullback.snd f g).imageι :=
  IsClosedImmersion.lift_fac _ _ _

@[reassoc (attr := simp)]
lemma Scheme.Hom.imagePullbackSndIso_inv_imageι (f : X ⟶ Z) (g : Y ⟶ Z) [QuasiCompact f]
    [Flat g] :
    (imagePullbackSndIso f g).inv ≫ (pullback.snd f g).imageι = pullback.snd f.imageι g := by
  rw [Iso.inv_comp_eq, imagePullbackSndIso_hom_snd]

/-- For a quasi-compact `f : X ⟶ S` and a flat `g : Y ⟶ S`, the closure of the image of the base
change `pullback.snd f g` is the preimage under `g` of the closure of the image of `f`. -/
lemma Scheme.Hom.closure_range_pullbackSnd_of_flat (f : X ⟶ Z) (g : Y ⟶ Z) [QuasiCompact f]
    [Flat g] : closure (Set.range (pullback.snd f g)) = g ⁻¹' closure (Set.range f) := by
  rw [← (pullback.snd f g).range_imageι, ← f.range_imageι, ← imagePullbackSndIso_hom_snd,
    Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.range_eq_univ.mpr (imagePullbackSndIso f g).hom.surjective, Set.image_univ,
    Scheme.Pullback.range_snd]

end AlgebraicGeometry
