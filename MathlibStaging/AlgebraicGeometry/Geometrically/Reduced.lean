/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.Noetherian

/-!
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty

namespace AlgebraicGeometry

variable {X Y Z : Scheme} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The composition of geometrically reduced morphisms is geometrically reduced, provided the first
one is flat and the second one is locally of finite type.

TODO: get rid of the flatness and finiteness hypotheses. -/
lemma GeometricallyReduced.comp [GeometricallyReduced f] [GeometricallyReduced g] [Flat f]
    [LocallyOfFiniteType g] : GeometricallyReduced (f ≫ g) := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ x ↦ ?_⟩
  have : IsReduced (pullback g x) :=
    GeometricallyReduced.geometrically_isReduced _ _ _ (.of_hasPullback _ _)
  have : IsLocallyNoetherian (pullback g x) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd g x)
  have : IsReduced (pullback f (pullback.fst g x)) :=
    GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian (pullback.snd _ _)
  exact isReduced_of_isOpenImmersion (pullbackRightPullbackFstIso g x f).inv

end AlgebraicGeometry
