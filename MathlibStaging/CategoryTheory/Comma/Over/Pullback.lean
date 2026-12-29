/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
-/

@[expose] public section

universe v u

open CategoryTheory Limits

namespace CategoryTheory.Over

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
  (h : X ⟶ Z) (w : f ≫ g = h)

include w in
lemma isPullback_pullbackComp (T : Over Z) :
    IsPullback (pullback.fst (pullback.snd T.hom g) f ≫ pullback.fst _ _) (pullback.snd _ _)
      T.hom h := by
  subst w
  exact (IsPullback.of_hasPullback _ _).paste_horiz (IsPullback.of_hasPullback _ _)

/-- Pullback along `f` and then `g` is pullback along `h = f ≫ g`, with explicit components. -/
noncomputable
def pullbackCompIso : pullback g ⋙ pullback f ≅ pullback h :=
  NatIso.ofComponents
    (fun T ↦ Over.isoMk (isPullback_pullbackComp f g h w T).isoPullback (by simp))
    fun {T T'} φ ↦ by
      ext
      refine pullback.hom_ext ?_ ?_ <;> simp

@[reassoc (attr := simp)]
lemma pullbackCompIso_hom_app_left_fst (T : Over Z) :
    ((pullbackCompIso f g h w).hom.app T).left ≫ pullback.fst T.hom h =
      pullback.fst _ _ ≫ pullback.fst _ _ := by
  simp [pullbackCompIso]

@[reassoc (attr := simp)]
lemma pullbackCompIso_hom_app_left_snd (T : Over Z) :
    ((pullbackCompIso f g h w).hom.app T).left ≫ pullback.snd T.hom h = pullback.snd _ _ := by
  simp [pullbackCompIso]

@[reassoc (attr := simp)]
lemma pullbackCompIso_inv_app_left_fst_fst (T : Over Z) :
    ((pullbackCompIso f g h w).inv.app T).left ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      pullback.fst T.hom h := by
  simp [pullbackCompIso]

@[reassoc (attr := simp)]
lemma pullbackCompIso_inv_app_left_snd (T : Over Z) :
    ((pullbackCompIso f g h w).inv.app T).left ≫ pullback.snd _ _ = pullback.snd T.hom h := by
  simp [pullbackCompIso]

end CategoryTheory.Over
