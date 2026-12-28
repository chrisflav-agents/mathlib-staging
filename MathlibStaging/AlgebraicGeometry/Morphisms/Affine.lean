/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Intersections of affine opens inside an affine open

An affine scheme is separated, so the intersection of two affine opens contained in an affine
open `U` is affine, without any separatedness assumption on the ambient scheme.
-/

@[expose] public section

namespace AlgebraicGeometry

universe u

variable {X : Scheme.{u}} {U : X.Opens}

/-- The intersection of two affine opens contained in an affine open is affine. -/
lemma IsAffineOpen.inf_of_le (hU : IsAffineOpen U) {V W : X.Opens} (hV : IsAffineOpen V)
    (hW : IsAffineOpen W) (hVU : V ≤ U) (hWU : W ≤ U) : IsAffineOpen (V ⊓ W) := by
  have : IsAffine U := hU
  have h {V : X.Opens} (hVU : V ≤ U) : U.ι ''ᵁ U.ι ⁻¹ᵁ V = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr hVU]
  rw [← h hVU] at hV
  rw [← h hWU] at hW
  rw [← h (inf_le_left.trans hVU), Scheme.Hom.preimage_inf]
  exact U.ι.isAffineOpen_iff_of_isOpenImmersion.2
    ((U.ι.isAffineOpen_iff_of_isOpenImmersion.1 hV).inf
      (U.ι.isAffineOpen_iff_of_isOpenImmersion.1 hW))

/-- A nonempty finite intersection of affine opens contained in an affine open is affine. -/
lemma IsAffineOpen.iInf_of_le (hU : IsAffineOpen U) {ι : Sort*} [Finite ι] [Nonempty ι]
    {V : ι → X.Opens} (hV : ∀ i, IsAffineOpen (V i)) (hVU : ∀ i, V i ≤ U) :
    IsAffineOpen (⨅ i, V i) :=
  (InfClosed.iInf_mem_of_nonempty (s := {V | IsAffineOpen V ∧ V ≤ U})
    (fun _ h _ h' ↦ ⟨hU.inf_of_le h.1 h'.1 h.2 h'.2, inf_le_left.trans h.2⟩)
    fun i ↦ ⟨hV i, hVU i⟩).1

end AlgebraicGeometry
