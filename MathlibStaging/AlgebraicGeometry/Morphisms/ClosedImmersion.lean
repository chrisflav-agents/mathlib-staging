/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import MathlibStaging.AlgebraicGeometry.IdealSheaf.Basic
public import MathlibStaging.AlgebraicGeometry.IdealSheaf.Subscheme

/-!
-/

@[expose] public section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

universe u

variable {X Y Z : Scheme.{u}}

open Scheme.IdealSheafData in
/-- If the range of a quasi-compact morphism `f` from a reduced scheme is contained in the range of
a closed immersion `i`, then the kernel of `i` is contained in the kernel of `f`, so that `f`
factors through `i` (`IsClosedImmersion.lift`). -/
lemma IsClosedImmersion.ker_le_ker_of_range_subset (i : Z ⟶ Y) [IsClosedImmersion i] (f : X ⟶ Y)
    [IsReduced X] [QuasiCompact f] (h : Set.range f ⊆ Set.range i) : i.ker ≤ f.ker := by
  rw [f.ker_eq_vanishingIdeal, ← le_support_iff_le_vanishingIdeal, Closeds.closure_le,
    i.support_ker, i.isClosedEmbedding.isClosed_range.closure_eq]
  exact h

/-- A quasi-compact morphism with closed range, e.g. a universally closed one, is surjective onto
its scheme-theoretic image. -/
lemma Scheme.Hom.surjective_toImage (f : X ⟶ Y) [QuasiCompact f] (hf : IsClosed (Set.range f)) :
    Surjective f.toImage := by
  refine ⟨fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ : f.imageι y ∈ Set.range f := f.range_imageι_of_isClosed hf ▸ ⟨y, rfl⟩
  refine ⟨x, f.imageι.isClosedEmbedding.injective ?_⟩
  rw [← Scheme.Hom.comp_apply, f.toImage_imageι, hx]

end AlgebraicGeometry
