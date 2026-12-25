/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
-/

@[expose] public section

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

/-- Every base change of a morphism to the spectrum `S` of a field is flat. -/
lemma flat_fst_of_isPullback {S T Y Z : Scheme.{u}} [Subsingleton S]
    [IsIntegral S] {pY : Y ⟶ S} {y : T ⟶ S} {fst : Z ⟶ Y} {snd : Z ⟶ T}
    (h : IsPullback fst snd pY y) : Flat fst :=
  MorphismProperty.of_isPullback h.flip (inferInstanceAs (Flat y))

end AlgebraicGeometry
