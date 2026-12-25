/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-!
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

namespace CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {G H : C} [GrpObj G]

section ofMono

variable (f : H ⟶ G) [Mono f] (one : 𝟙_ C ⟶ H) (mul : H ⊗ H ⟶ H) (inv : H ⟶ H)
  (one_f : one ≫ f = η) (mul_f : mul ≫ f = (f ⊗ₘ f) ≫ μ) (inv_f : inv ≫ f = f ≫ ι)

omit [Mono f] in
include mul_f in
private lemma ofMono_mul : mul ≫ f = fst H H ≫ f * snd H H ≫ f := by
  rw [mul_f, Hom.mul_def]
  congr 1
  ext <;> simp

private lemma comp_eta_eq_one {X : C} (p : X ⟶ 𝟙_ C) : p ≫ η[G] = 1 := by
  rw [Hom.one_def, toUnit_unique p (toUnit X)]

/-- A group object structure on `H` transported along a monomorphism `f : H ⟶ G` into a group
object `G`, given a unit, a multiplication and an inverse on `H` that are compatible with those
of `G` under `f`. -/
abbrev GrpObj.ofMono : GrpObj H where
  one := one
  mul := mul
  inv := inv
  one_mul := by
    rw [← cancel_mono f]
    simp [ofMono_mul f mul mul_f, comp_mul, one_f, comp_eta_eq_one, leftUnitor_hom]
  mul_one := by
    rw [← cancel_mono f]
    simp [ofMono_mul f mul mul_f, comp_mul, one_f, comp_eta_eq_one, rightUnitor_hom]
  mul_assoc := by
    rw [← cancel_mono f]
    simp [ofMono_mul f mul mul_f, comp_mul, _root_.mul_assoc]
  left_inv := by
    rw [← cancel_mono f]
    simp [ofMono_mul f mul mul_f, comp_mul, one_f, inv_f, comp_eta_eq_one, ← Hom.inv_def]
  right_inv := by
    rw [← cancel_mono f]
    simp [ofMono_mul f mul mul_f, comp_mul, one_f, inv_f, comp_eta_eq_one, ← Hom.inv_def]

lemma GrpObj.isMonHom_ofMono :
    letI := GrpObj.ofMono f one mul inv one_f mul_f inv_f
    IsMonHom f :=
  letI := GrpObj.ofMono f one mul inv one_f mul_f inv_f
  { one_hom := one_f
    mul_hom := mul_f }

end ofMono

end CategoryTheory
