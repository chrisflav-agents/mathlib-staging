/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import MathlibStaging.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
-/

@[expose] public section

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

variable {X Y S : Scheme.{u}} [Subsingleton S] [IsIntegral S]

/-- Let `f : X ⟶ Y` be a quasi-compact scheme-theoretically dominant morphism over the spectrum `S`
of a field. If `X` is geometrically irreducible over `S`, then so is `Y`. -/
lemma GeometricallyIrreducible.of_isSchemeTheoreticallyDominant (f : X ⟶ Y) (pY : Y ⟶ S)
    [IsSchemeTheoreticallyDominant f] [QuasiCompact f] [GeometricallyIrreducible (f ≫ pY)] :
    GeometricallyIrreducible pY := by
  refine ⟨fun K _ y Z fst snd h ↦ ?_⟩
  obtain ⟨_, h'⟩ := IsSchemeTheoreticallyDominant.pullback_snd_of_isPullback f pY y h
  have : IrreducibleSpace (pullback f fst : Scheme) :=
    GeometricallyIrreducible.geometrically_irreducibleSpace _ _ _ h'
  have := ((irreducibleSpace_def _).mp this).image (pullback.snd f fst)
    (pullback.snd f fst).continuous.continuousOn
  rw [Set.top_eq_univ, Set.image_univ] at this
  rw [irreducibleSpace_def, Set.top_eq_univ, ← (pullback.snd f fst).denseRange.closure_eq]
  exact this.closure

end AlgebraicGeometry
