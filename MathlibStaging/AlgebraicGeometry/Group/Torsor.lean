/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import MathlibStaging.AlgebraicGeometry.Group.Cocycle

/-!
# Torsors and their difference cocycles

Let `A` be a group scheme over a field `K`. A *torsor* under `A` (`AlgebraicGeometry.Over.IsTorsor`)
is a nonempty scheme `P` over `K` with an action `A ⊗ P ⟶ P` (mathlib's `CategoryTheory.ModObj`)
such that `(a, p) ↦ (a • p, p)` is an isomorphism `A ⊗ P ≅ P ⊗ P`. Over a field this is the usual
notion: `P ⟶ Spec K` is faithfully flat, so `P` becomes isomorphic to `A` after the base change to
any field over which `P` has a point.

The inverse of `(a, p) ↦ (a • p, p)` gives the *difference* `p - q : A` of two points of `P`
(`AlgebraicGeometry.Over.torsorDiv`), and the differences `(x, y) ↦ β x - β y` of a morphism
`β : X ⟶ P` form a cocycle `X ⊗ X ⟶ A` (`AlgebraicGeometry.Over.torsorDiffHom`). For the action of
`A` on itself, this is `AlgebraicGeometry.Over.diffHom`.

## Main results

* `AlgebraicGeometry.Over.torsorDiv_smul`, `AlgebraicGeometry.Over.eq_torsorDiv_iff`: `p - q` is
  the unique `a` with `a • q = p`.
* `AlgebraicGeometry.Over.torsorDiv_mul_torsorDiv`: `(p - q) + (q - r) = p - r`.
* `AlgebraicGeometry.Over.isCocycle_torsorDiffHom`: the differences of a morphism to a torsor
  form a cocycle.
* `AlgebraicGeometry.Over.IsTorsor.regular`, `AlgebraicGeometry.Over.torsorDiffHom_regular`: a
  group scheme is a torsor under itself, and the differences are `diffHom`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace AlgebraicGeometry.Over

universe u

variable {K : Type u} [Field K]

/-- A *torsor* under a group scheme `A` over `K`: a nonempty scheme `P` over `K` with an action of
`A` such that `(a, p) ↦ (a • p, p)` is an isomorphism `A ⊗ P ≅ P ⊗ P`. -/
class IsTorsor (A P : Over (Spec (.of K))) [GrpObj A] [ModObj A P] : Prop where
  isIso_leftSMul : IsIso (ModObj.leftSMul A P)
  nonempty : Nonempty P.left

attribute [instance] IsTorsor.isIso_leftSMul

variable {A P : Over (Spec (.of K))} [GrpObj A] [ModObj A P] [IsTorsor A P]

/-- The difference `p - q`, an `A`-valued point, of two points `p` and `q` of a torsor `P` under
`A`: the unique `a` with `a • q = p`. -/
noncomputable def torsorDiv {T : Over (Spec (.of K))} (p q : T ⟶ P) : T ⟶ A :=
  lift p q ≫ inv (ModObj.leftSMul A P) ≫ fst A P

variable {T : Over (Spec (.of K))}

lemma lift_torsorDiv (p q : T ⟶ P) :
    lift (torsorDiv (A := A) p q) q = lift p q ≫ inv (ModObj.leftSMul A P) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [lift_fst, torsorDiv, Category.assoc]
  · rw [lift_snd, Category.assoc, (IsIso.inv_comp_eq _).mpr ModObj.leftSMul_snd.symm, lift_snd]

@[simp]
lemma torsorDiv_smul (p q : T ⟶ P) : torsorDiv (A := A) p q • q = p := by
  rw [← ModObj.lift_leftSMul_eq_lift_iff _ q p, lift_torsorDiv, Category.assoc, IsIso.inv_hom_id,
    Category.comp_id]

lemma eq_torsorDiv_iff (p q : T ⟶ P) (a : T ⟶ A) : a = torsorDiv p q ↔ a • q = p := by
  refine ⟨fun h ↦ h ▸ torsorDiv_smul p q, fun h ↦ ?_⟩
  have : lift a q = lift p q ≫ inv (ModObj.leftSMul A P) := by
    rw [IsIso.eq_comp_inv, ModObj.lift_leftSMul_eq_lift_iff, h]
  rw [torsorDiv, ← Category.assoc, ← this, lift_fst]

@[reassoc]
lemma comp_torsorDiv {T' : Over (Spec (.of K))} (g : T' ⟶ T) (p q : T ⟶ P) :
    g ≫ torsorDiv (A := A) p q = torsorDiv (g ≫ p) (g ≫ q) := by
  rw [torsorDiv, torsorDiv, comp_lift_assoc]

@[simp]
lemma torsorDiv_self (p : T ⟶ P) : torsorDiv (A := A) p p = 1 :=
  ((eq_torsorDiv_iff p p 1).mpr (one_smul _ p)).symm

/-- `(p - q) + (q - r) = p - r`, written multiplicatively. -/
lemma torsorDiv_mul_torsorDiv (p q r : T ⟶ P) :
    torsorDiv (A := A) p q * torsorDiv q r = torsorDiv p r := by
  rw [eq_torsorDiv_iff, mul_smul, torsorDiv_smul, torsorDiv_smul]

variable {X : Over (Spec (.of K))} (A)

/-- The differences `(x, y) ↦ β x - β y : X ⊗ X ⟶ A` of a morphism `β : X ⟶ P` to a torsor
under `A`. -/
noncomputable def torsorDiffHom (β : X ⟶ P) : X ⊗ X ⟶ A :=
  torsorDiv (fst X X ≫ β) (snd X X ≫ β)

variable {A}

@[reassoc (attr := simp)]
lemma lift_torsorDiffHom (β : X ⟶ P) (x y : T ⟶ X) :
    lift x y ≫ torsorDiffHom A β = torsorDiv (x ≫ β) (y ≫ β) := by
  rw [torsorDiffHom, comp_torsorDiv, lift_fst_assoc, lift_snd_assoc]

/-- The differences of a morphism to a torsor form a cocycle. -/
lemma isCocycle_torsorDiffHom (β : X ⟶ P) : IsCocycle (torsorDiffHom A β) := by
  intro T x y z
  simp only [lift_torsorDiffHom, torsorDiv_mul_torsorDiv]

section regular

attribute [local instance] ModObj.regular

variable (A) in
/-- A group scheme with a point is a torsor under itself. -/
lemma IsTorsor.regular [Nonempty A.left] : IsTorsor A A where
  isIso_leftSMul := by
    rw [ModObj.isIso_leftSMul_iff]
    intro Z x y
    refine ⟨y * x⁻¹, ?_, fun m hm ↦ ?_⟩
    · simp only [Hom.smul_def, ModObj.smul_eq_mul, ← Hom.mul_def, inv_mul_cancel_right]
    · simp only [Hom.smul_def, ModObj.smul_eq_mul, ← Hom.mul_def] at hm
      rw [← hm, mul_inv_cancel_right]
  nonempty := ‹_›

/-- For the action of `A` on itself, the difference of two points is `p q⁻¹`. -/
lemma torsorDiv_regular [Nonempty A.left] (p q : T ⟶ A) :
    haveI := IsTorsor.regular A
    torsorDiv (A := A) p q = p * q⁻¹ := by
  have := IsTorsor.regular A
  refine ((eq_torsorDiv_iff p q _).mpr ?_).symm
  rw [Hom.smul_def, ModObj.smul_eq_mul, ← Hom.mul_def, inv_mul_cancel_right]

/-- For the action of `A` on itself, the differences of a morphism are `diffHom`. -/
lemma torsorDiffHom_regular [Nonempty A.left] (g : X ⟶ A) :
    haveI := IsTorsor.regular A
    torsorDiffHom A g = diffHom g := by
  have := IsTorsor.regular A
  rw [torsorDiffHom, torsorDiv_regular, diffHom]

end regular

end AlgebraicGeometry.Over
