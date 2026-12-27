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
* `AlgebraicGeometry.Over.IsEquivariant`: morphisms of torsors equivariant along a homomorphism.
* `AlgebraicGeometry.Over.exists_fst_comp_eq`: descent of morphisms along the fpqc covering
  `P ⊗ X ⟶ P`, for `X` nonempty and quasi-compact over `K`.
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

/-- `(a • p) - q = a (p - q)`, written multiplicatively. -/
lemma torsorDiv_smul_left (a : T ⟶ A) (p q : T ⟶ P) :
    torsorDiv (a • p) q = a * torsorDiv p q := by
  rw [eq_comm, eq_torsorDiv_iff, mul_smul, torsorDiv_smul]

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

section equivariant

variable {B Q : Over (Spec (.of K))} [GrpObj B] [ModObj B Q] [IsTorsor B Q]

/-- A morphism `u : P ⟶ Q` of torsors is *equivariant* along a homomorphism `φ : A ⟶ B` if
`u (a • p) = φ a • u p` on all points. -/
def IsEquivariant (φ : A ⟶ B) (u : P ⟶ Q) : Prop :=
  ∀ ⦃T : Over (Spec (.of K))⦄ (a : T ⟶ A) (p : T ⟶ P), (a • p) ≫ u = (a ≫ φ) • (p ≫ u)

variable {φ : A ⟶ B} {u : P ⟶ Q}

/-- An equivariant morphism of torsors maps differences to their images. -/
lemma IsEquivariant.torsorDiv_comp (hu : IsEquivariant φ u) (p q : T ⟶ P) :
    torsorDiv (A := B) (p ≫ u) (q ≫ u) = torsorDiv p q ≫ φ := by
  rw [eq_comm, eq_torsorDiv_iff, ← hu, torsorDiv_smul]

lemma IsEquivariant.torsorDiffHom_comp (hu : IsEquivariant φ u) (β : X ⟶ P) :
    torsorDiffHom B (β ≫ u) = torsorDiffHom A β ≫ φ := by
  rw [torsorDiffHom, torsorDiffHom, ← Category.assoc, ← Category.assoc, hu.torsorDiv_comp]

omit [IsTorsor B Q] in
/-- An equivariant morphism of torsors is determined by its homomorphism and one value:
`u p = φ (p - q) • u q`. -/
lemma IsEquivariant.comp_eq (hu : IsEquivariant φ u) (p q : T ⟶ P) :
    p ≫ u = (torsorDiv p q ≫ φ) • (q ≫ u) := by
  rw [← hu, torsorDiv_smul]

end equivariant

section descent

variable {P X : Over (Spec (.of K))} [Nonempty X.left] [QuasiCompact X.hom]

/-- Over a field, the projection `P ⊗ X ⟶ P` is an epimorphism for nonempty, quasi-compact `X`:
it is the base change of the fpqc covering `X ⟶ Spec K`. -/
instance epi_fst_left : Epi (fst P X).left :=
  inferInstanceAs (Epi (Limits.pullback.fst P.hom X.hom))

instance epi_fst : Epi (fst P X) :=
  Over.epi_of_epi_left _

/-- **Descent of morphisms along `P ⊗ X ⟶ P`.** A morphism `u : P ⊗ X ⟶ T` that does not depend on
the second factor, on all points, factors through the projection to `P`. The projection is the
base change of the fpqc covering `X ⟶ Spec K`, hence an effective epimorphism of schemes. -/
lemma exists_fst_comp_eq {T : Over (Spec (.of K))} (u : P ⊗ X ⟶ T)
    (hu : ∀ ⦃Z : Over (Spec (.of K))⦄ (p : Z ⟶ P) (x y : Z ⟶ X), lift p x ≫ u = lift p y ≫ u) :
    ∃ v : P ⟶ T, fst P X ≫ v = u := by
  have : EffectiveEpi (fst P X).left :=
    inferInstanceAs (EffectiveEpi (Limits.pullback.fst P.hom X.hom))
  let v₀ := EffectiveEpi.desc (fst P X).left u.left fun {Z} g₁ g₂ h ↦ by
    let Z' : Over (Spec (.of K)) := Over.mk (g₁ ≫ (P ⊗ X).hom)
    have h₂ : g₂ ≫ (P ⊗ X).hom = g₁ ≫ (P ⊗ X).hom := by
      rw [← Over.w (fst P X), reassoc_of% h]
    let w₁ : Z' ⟶ P ⊗ X := Over.homMk g₁ rfl
    let w₂ : Z' ⟶ P ⊗ X := Over.homMk g₂ h₂
    have e : w₁ ≫ fst P X = w₂ ≫ fst P X := Over.OverMorphism.ext (by simpa [w₁, w₂] using h)
    have := hu (w₁ ≫ fst P X) (w₁ ≫ snd P X) (w₂ ≫ snd P X)
    rw [lift_comp_fst_snd, e, lift_comp_fst_snd] at this
    exact congrArg (·.left) this
  have hv₀ : (fst P X).left ≫ v₀ = u.left := EffectiveEpi.fac _ _ _
  refine ⟨Over.homMk v₀ ((cancel_epi (fst P X).left).mp ?_), Over.OverMorphism.ext hv₀⟩
  rw [reassoc_of% hv₀, Over.w u, ← Over.w (fst P X)]

end descent

section regular

/-- A monoid object over a field has a point, namely its unit. -/
instance (A : Over (Spec (.of K))) [MonObj A] : Nonempty A.left :=
  ⟨(η[A]).left (Classical.arbitrary _)⟩

attribute [local instance] ModObj.regular

variable (A) in
/-- A group scheme with a point is a torsor under itself. -/
lemma IsTorsor.regular : IsTorsor A A where
  isIso_leftSMul := by
    rw [ModObj.isIso_leftSMul_iff]
    intro Z x y
    refine ⟨y * x⁻¹, ?_, fun m hm ↦ ?_⟩
    · simp only [Hom.smul_def, ModObj.smul_eq_mul, ← Hom.mul_def, inv_mul_cancel_right]
    · simp only [Hom.smul_def, ModObj.smul_eq_mul, ← Hom.mul_def] at hm
      rw [← hm, mul_inv_cancel_right]
  nonempty := inferInstance

/-- For the action of `A` on itself, the difference of two points is `p q⁻¹`. -/
lemma torsorDiv_regular (p q : T ⟶ A) :
    haveI := IsTorsor.regular A
    torsorDiv (A := A) p q = p * q⁻¹ := by
  have := IsTorsor.regular A
  refine ((eq_torsorDiv_iff p q _).mpr ?_).symm
  rw [Hom.smul_def, ModObj.smul_eq_mul, ← Hom.mul_def, inv_mul_cancel_right]

/-- For the action of `A` on itself, the differences of a morphism are `diffHom`. -/
lemma torsorDiffHom_regular (g : X ⟶ A) :
    haveI := IsTorsor.regular A
    torsorDiffHom A g = diffHom g := by
  have := IsTorsor.regular A
  rw [torsorDiffHom, torsorDiv_regular, diffHom]

end regular

end AlgebraicGeometry.Over
