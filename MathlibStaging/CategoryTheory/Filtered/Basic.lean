/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.CategoryTheory.Filtered.Basic

/-!
-/

@[expose] public section

universe v u

namespace CategoryTheory

variable {I : Type u} [Category.{v} I]

/-- A property of the morphisms `k ⟶ i` holds *eventually* if it holds for all `m ≫ g` with
`m : k ⟶ j`, for some `g : j ⟶ i`. -/
abbrev EventuallyAt (i : I) (P : ∀ ⦃k : I⦄, (k ⟶ i) → Prop) : Prop :=
  ∃ (j : I) (g : j ⟶ i), ∀ (k : I) (m : k ⟶ j), P (m ≫ g)

namespace EventuallyAt

variable {i : I} {P Q : ∀ ⦃k : I⦄, (k ⟶ i) → Prop}

lemma exists_of (h : EventuallyAt i P) : ∃ (j : I) (g : j ⟶ i), P g := by
  obtain ⟨j, g, hg⟩ := h
  exact ⟨j, g, Category.id_comp g ▸ hg j (𝟙 j)⟩

/-- In a cofiltered category, two properties that hold eventually hold eventually together. -/
lemma and [IsCofiltered I] (hP : EventuallyAt i P) (hQ : EventuallyAt i Q) :
    EventuallyAt i fun _ g ↦ P g ∧ Q g := by
  obtain ⟨j₁, g₁, h₁⟩ := hP
  obtain ⟨j₂, g₂, h₂⟩ := hQ
  obtain ⟨j₀, m₁, m₂, -⟩ := IsCofilteredOrEmpty.cone_objs j₁ j₂
  obtain ⟨j, n, hn⟩ := IsCofilteredOrEmpty.cone_maps (m₁ ≫ g₁) (m₂ ≫ g₂)
  refine ⟨j, n ≫ m₁ ≫ g₁, fun k m ↦ ⟨?_, ?_⟩⟩
  · simpa using h₁ k (m ≫ n ≫ m₁)
  · rw [hn]
    simpa using h₂ k (m ≫ n ≫ m₂)

end EventuallyAt

end CategoryTheory
