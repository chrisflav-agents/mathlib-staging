/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.Over

universe v u

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {X : C}

attribute [local instance] cartesianMonoidalCategory

/-- Whiskering `f : S ⟶ T` on the right by `R` is the base change of `f` along the first
projection `T ⊗ R ⟶ T`. -/
lemma isPullback_whiskerRight_left {R S T : Over X} (f : S ⟶ T) :
    IsPullback (f ▷ R).left (pullback.fst S.hom R.hom) (pullback.fst T.hom R.hom) f.left := by
  refine IsPullback.of_right ?_ (whiskerRight_left_fst f) (IsPullback.of_hasPullback _ _).flip
  simpa using (IsPullback.of_hasPullback S.hom R.hom).flip

/-- Whiskering `f : S ⟶ T` on the left by `R` is the base change of `f` along the second
projection `R ⊗ T ⟶ T`. -/
lemma isPullback_whiskerLeft_left {R S T : Over X} (f : S ⟶ T) :
    IsPullback (R ◁ f).left (pullback.snd R.hom S.hom) (pullback.snd R.hom T.hom) f.left := by
  refine IsPullback.of_right ?_ (whiskerLeft_left_snd f) (IsPullback.of_hasPullback _ _)
  simpa using IsPullback.of_hasPullback R.hom S.hom

end CategoryTheory.Over
