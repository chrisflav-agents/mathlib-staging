/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.AlgebraicGeometry.Birational.RationalMap

/-!
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme

variable {X Y Z W : Scheme.{u}}

@[simp]
lemma PartialMap.compHom_compHom (f : X.PartialMap Y) (g : Y ⟶ Z) (h : Z ⟶ W) :
    (f.compHom g).compHom h = f.compHom (g ≫ h) := by
  ext <;> simp

@[simp]
lemma RationalMap.compHom_id (f : X ⤏ Y) : f.compHom (𝟙 Y) = f := by
  obtain ⟨f, rfl⟩ : ∃ f' : X.PartialMap Y, f'.toRationalMap = f := Quotient.exists_rep f
  rw [← RationalMap.compHom_toRationalMap, PartialMap.compHom_id]

@[simp]
lemma RationalMap.compHom_compHom (f : X ⤏ Y) (g : Y ⟶ Z) (h : Z ⟶ W) :
    (f.compHom g).compHom h = f.compHom (g ≫ h) := by
  obtain ⟨f, rfl⟩ : ∃ f' : X.PartialMap Y, f'.toRationalMap = f := Quotient.exists_rep f
  simp only [← RationalMap.compHom_toRationalMap, PartialMap.compHom_compHom]

/-- A morphism, viewed as a rational map, is defined everywhere. -/
@[simp]
lemma Hom.domain_toRationalMap (f : X ⟶ Y) : f.toRationalMap.domain = ⊤ :=
  top_unique f.toPartialMap.le_domain_toRationalMap

/-- Morphisms from a reduced scheme to a separated scheme are determined by the rational maps
they induce. -/
lemma Hom.toRationalMap_injective [IsReduced X] [Y.IsSeparated] :
    Function.Injective (Hom.toRationalMap : (X ⟶ Y) → X.RationalMap Y) := by
  intro f g h
  obtain ⟨W, hW, _, _, e⟩ := PartialMap.toRationalMap_eq_iff.mp h
  have := Opens.isDominant_ι hW
  refine ext_of_isDominant W.ι ?_
  simpa using e

/-- Morphisms from a reduced scheme to a separated scheme are equal if and only if the rational
maps they induce are equal. -/
lemma Hom.toRationalMap_inj [IsReduced X] [Y.IsSeparated] {f g : X ⟶ Y} :
    f.toRationalMap = g.toRationalMap ↔ f = g :=
  toRationalMap_injective.eq_iff

/-- The morphism extending a rational map from a reduced scheme to a separated scheme that is
defined everywhere. It is the representative of `f` on its domain of definition. -/
noncomputable def RationalMap.toHom [IsReduced X] [Y.IsSeparated] (f : X ⤏ Y)
    (hf : f.domain = ⊤) : X ⟶ Y :=
  X.topIso.inv ≫ X.homOfLE (show ⊤ ≤ f.toPartialMap.domain from hf.ge) ≫ f.toPartialMap.hom

@[simp]
lemma RationalMap.toRationalMap_toHom [IsReduced X] [Y.IsSeparated] (f : X ⤏ Y)
    (hf : f.domain = ⊤) : (f.toHom hf).toRationalMap = f := by
  conv_rhs => rw [← f.toRationalMap_toPartialMap]
  refine PartialMap.toRationalMap_eq_iff.mpr ⟨⊤, dense_univ, le_rfl, hf.ge, ?_⟩
  simp [PartialMap.restrict, Hom.toPartialMap, RationalMap.toHom]

/-- A rational map from a reduced scheme to a separated scheme is induced by a morphism if and
only if it is defined everywhere. -/
lemma RationalMap.exists_hom_toRationalMap_eq_iff [IsReduced X] [Y.IsSeparated] (f : X ⤏ Y) :
    (∃ g : X ⟶ Y, g.toRationalMap = f) ↔ f.domain = ⊤ :=
  ⟨fun ⟨g, hg⟩ ↦ hg ▸ g.domain_toRationalMap, fun hf ↦ ⟨f.toHom hf, f.toRationalMap_toHom hf⟩⟩

@[simp]
lemma Hom.toHom_toRationalMap [IsReduced X] [Y.IsSeparated] (f : X ⟶ Y) :
    f.toRationalMap.toHom f.domain_toRationalMap = f :=
  toRationalMap_injective (by simp)

section eval

variable {T : Scheme.{u}}

/-- The value of a rational map `f : X ⤏ Y` from a reduced scheme to a separated scheme at a
morphism `x : T ⟶ X` whose image lies in the domain of definition of `f`: the factorisation of
`x` through `f.domain`, followed by the representative of `f` on its domain. -/
noncomputable def RationalMap.eval [IsReduced X] [Y.IsSeparated] (f : X ⤏ Y) (x : T ⟶ X)
    (hx : Set.range x ⊆ f.domain) : T ⟶ Y :=
  IsOpenImmersion.lift f.toPartialMap.domain.ι x (by rwa [Opens.range_ι]) ≫ f.toPartialMap.hom

lemma RationalMap.eval_congr [IsReduced X] [Y.IsSeparated] {f f' : X ⤏ Y} (e : f = f')
    (x : T ⟶ X) (hx : Set.range x ⊆ f.domain) (hx' : Set.range x ⊆ f'.domain) :
    f.eval x hx = f'.eval x hx' := by
  subst e; rfl

/-- A rational map can be evaluated using any of its representatives. -/
lemma PartialMap.eval_toRationalMap [IsReduced X] [Y.IsSeparated] (f : X.PartialMap Y)
    (x : T ⟶ X) (hx : Set.range x ⊆ f.domain)
    (hx' : Set.range x ⊆ f.toRationalMap.domain) :
    f.toRationalMap.eval x hx' =
      IsOpenImmersion.lift f.domain.ι x (by rwa [Opens.range_ι]) ≫ f.hom := by
  have h : X.homOfLE (V := f.toRationalMap.toPartialMap.domain) f.le_domain_toRationalMap ≫
      f.toRationalMap.toPartialMap.hom = f.hom :=
    f.toPartialMap_toRationalMap_restrict
  rw [← h, RationalMap.eval, ← Category.assoc]
  congr 1
  refine (IsOpenImmersion.lift_uniq _ _ _ _ ?_).symm
  exact (Category.assoc _ _ _).trans
    ((congrArg _ (X.homOfLE_ι _)).trans (IsOpenImmersion.lift_fac _ _ _))

/-- Evaluation of a morphism, viewed as a rational map, is composition. -/
@[simp]
lemma Hom.eval_toRationalMap [IsReduced X] [Y.IsSeparated] (f : X ⟶ Y) (x : T ⟶ X)
    (hx : Set.range x ⊆ f.toRationalMap.domain) :
    f.toRationalMap.eval x hx = x ≫ f := by
  rw [f.toPartialMap.eval_toRationalMap x (by simp) hx, Hom.toPartialMap_hom, ← Category.assoc]
  congr 1
  exact IsOpenImmersion.lift_fac _ _ _

/-- The domain of definition of a rational map grows under composition with a morphism. -/
lemma RationalMap.domain_le_domain_compHom [IsReduced X] [Y.IsSeparated] (f : X ⤏ Y)
    (g : Y ⟶ Z) : f.domain ≤ (f.compHom g).domain := by
  conv_rhs => rw [← f.toRationalMap_toPartialMap, ← compHom_toRationalMap]
  exact (f.toPartialMap.compHom g).le_domain_toRationalMap

/-- Evaluating `f ≫ g` at `x` is evaluating `f` at `x` and then applying `g`. -/
lemma RationalMap.eval_compHom [IsReduced X] [Y.IsSeparated] [Z.IsSeparated] (f : X ⤏ Y)
    (g : Y ⟶ Z) (x : T ⟶ X) (hx : Set.range x ⊆ f.domain) :
    (f.compHom g).eval x (hx.trans (SetLike.coe_subset_coe.mpr (f.domain_le_domain_compHom g))) =
      f.eval x hx ≫ g := by
  have e : (f.toPartialMap.compHom g).toRationalMap = f.compHom g := by
    rw [compHom_toRationalMap, toRationalMap_toPartialMap]
  rw [← eval_congr e x (hx.trans (SetLike.coe_subset_coe.mpr
      (f.toPartialMap.compHom g).le_domain_toRationalMap)),
    PartialMap.eval_toRationalMap _ x (by exact hx), PartialMap.compHom_hom, eval]
  exact (Category.assoc _ _ _).symm

end eval

end AlgebraicGeometry.Scheme
