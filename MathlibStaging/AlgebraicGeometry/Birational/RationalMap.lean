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

end AlgebraicGeometry.Scheme
