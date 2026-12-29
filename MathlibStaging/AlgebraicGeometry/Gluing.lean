/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.AlgebraicGeometry.Gluing

/-!
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme

-- Pushouts of two open immersions.

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : X ⟶ Z) [IsOpenImmersion f] [IsOpenImmersion g]

instance {i j : WalkingSpan} (φ : i ⟶ j) : IsOpenImmersion ((span f g).map φ) := by
  rcases φ with (_ | (_ | _))
  · exact inferInstanceAs (IsOpenImmersion (𝟙 _))
  · exact inferInstanceAs (IsOpenImmersion f)
  · exact inferInstanceAs (IsOpenImmersion g)

/-- Two points of `Y` and `Z` with the same image in the pushout of two open immersions
`Y ← X → Z` come from a point of `X`. -/
lemma exists_eq_of_pushout_inl_eq_inr {y : Y} {z : Z} (h : pushout.inl f g y = pushout.inr f g z) :
    ∃ x, f x = y ∧ g x = z := by
  obtain ⟨k, fi, fj, x, rfl, rfl⟩ := (IsLocallyDirected.ι_eq_ι_iff (span f g)).mp h
  rcases k with (_ | (_ | _))
  · cases fi
    cases fj
    exact ⟨x, rfl, rfl⟩
  · cases fj
  · cases fi

/-- Every point of the pushout of two open immersions comes from one of the two schemes. -/
lemma pushout_inl_or_inr (p : ↑(pushout f g)) :
    (∃ y, pushout.inl f g y = p) ∨ ∃ z, pushout.inr f g z = p := by
  obtain ⟨i, x, rfl⟩ := IsLocallyDirected.ι_jointly_surjective (span f g) p
  rcases i with (_ | (_ | _))
  · exact .inl ⟨f x, by rw [← Scheme.Hom.comp_apply, ← colimit.w (span f g) (.init .left)]; rfl⟩
  · exact .inl ⟨x, rfl⟩
  · exact .inr ⟨x, rfl⟩

lemma range_pushout_inl_inter_range_pushout_inr :
    Set.range (pushout.inl f g) ∩ Set.range (pushout.inr f g) =
      Set.range (f ≫ pushout.inl f g) := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨⟨y, rfl⟩, ⟨z, hz⟩⟩
    obtain ⟨x, rfl, -⟩ := exists_eq_of_pushout_inl_eq_inr f g hz.symm
    exact ⟨x, rfl⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨⟨f x, rfl⟩, ⟨g x, by rw [← Scheme.Hom.comp_apply, ← pushout.condition]⟩⟩

/-- The open cover of the pushout of two open immersions by the two schemes. -/
@[simps! I₀] noncomputable
def pushoutOpenCover : (pushout f g).OpenCover :=
  Cover.mkOfCovers WalkingPair (fun | .left => Y | .right => Z)
    (fun | .left => pushout.inl f g | .right => pushout.inr f g)
    (fun p ↦ (pushout_inl_or_inr f g p).elim (fun ⟨y, h⟩ ↦ ⟨.left, y, h⟩)
      fun ⟨z, h⟩ ↦ ⟨.right, z, h⟩)
    (by rintro (_ | _) <;> dsimp <;> infer_instance)

@[simp]
lemma pushoutOpenCover_X_left : (pushoutOpenCover f g).X .left = Y := rfl

@[simp]
lemma pushoutOpenCover_X_right : (pushoutOpenCover f g).X .right = Z := rfl

@[simp]
lemma pushoutOpenCover_f_left : (pushoutOpenCover f g).f .left = pushout.inl f g := rfl

@[simp]
lemma pushoutOpenCover_f_right : (pushoutOpenCover f g).f .right = pushout.inr f g := rfl

end AlgebraicGeometry.Scheme
