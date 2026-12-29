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

/-- Pullback along `g` and then `f` is pullback along `h = f ≫ g`, with explicit components. For
`h = f ≫ g` this is the inverse of mathlib's `CategoryTheory.Over.pullbackComp`
(`CategoryTheory.Over.pullbackCompIso_eq_pullbackComp_symm`); taking `h` and `w : f ≫ g = h` as
arguments avoids rewriting along `w`, and the components are given by `pullback.lift`. -/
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
    ((pullbackCompIso f g h w).inv.app T).left ≫ pullback.fst (pullback.snd T.hom g) f ≫
      pullback.fst T.hom g = pullback.fst T.hom h := by
  simp [pullbackCompIso]

@[reassoc (attr := simp)]
lemma pullbackCompIso_inv_app_left_snd (T : Over Z) :
    ((pullbackCompIso f g h w).inv.app T).left ≫ pullback.snd (pullback.snd T.hom g) f =
      pullback.snd T.hom h := by
  simp [pullbackCompIso]

lemma pullbackCompIso_eq_pullbackComp_symm :
    pullbackCompIso f g (f ≫ g) rfl = (pullbackComp f g).symm := by
  refine Iso.ext (NatTrans.ext (funext fun T ↦ ?_))
  ext1
  refine pullback.hom_ext ?_ ?_ <;>
    simp [pullbackComp, conjugateIsoEquiv, conjugateEquiv, mapPullbackAdj]

/-- Compatibility of the isomorphisms `pullbackCompIso` for three composable morphisms. -/
lemma pullback_map_pullbackCompIso_inv_app_comp {W V U T : C} (a : W ⟶ V) (b : V ⟶ U)
    (c : U ⟶ T) {ab : W ⟶ U} {bc : V ⟶ T} {abc : W ⟶ T} (hab : a ≫ b = ab) (hbc : b ≫ c = bc)
    (habc : a ≫ bc = abc) (habc' : ab ≫ c = abc) (S : Over T) :
    (pullback a).map ((pullbackCompIso b c bc hbc).inv.app S) ≫
        (pullbackCompIso a b ab hab).hom.app ((pullback c).obj S) ≫
          (pullbackCompIso ab c abc habc').hom.app S =
      (pullbackCompIso a bc abc habc).hom.app S := by
  ext1
  refine pullback.hom_ext ?_ ?_
  · simp only [comp_left, Category.assoc, pullbackCompIso_hom_app_left_fst,
      pullbackCompIso_hom_app_left_fst_assoc, pullback_map_left]
    refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
    rw [Category.assoc]
    exact congrArg (_ ≫ ·) (pullbackCompIso_inv_app_left_fst_fst b c bc hbc S)
  · simp only [comp_left, Category.assoc, pullbackCompIso_hom_app_left_snd,
      pullback_map_left]
    exact pullback.lift_snd _ _ _

end CategoryTheory.Over
