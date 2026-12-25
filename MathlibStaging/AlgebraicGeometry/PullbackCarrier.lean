/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import MathlibStaging.CategoryTheory.Monoidal.Cartesian.Over

/-!
-/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry

universe u

variable {S : Scheme.{u}} {R T U V : Over S}

instance (f : T ⟶ U) [Surjective f.left] : Surjective (f ▷ R).left :=
  MorphismProperty.whiskerRight_left (P := @surjective) f ‹_›

instance (f : T ⟶ U) [Surjective f.left] : Surjective (R ◁ f).left :=
  MorphismProperty.whiskerLeft_left (P := @surjective) f ‹_›

instance (f : T ⟶ U) (g : R ⟶ V) [Surjective f.left] [Surjective g.left] :
    Surjective (f ⊗ₘ g).left :=
  MorphismProperty.tensorHom_left (P := @surjective) f g ‹_› ‹_›

end AlgebraicGeometry
