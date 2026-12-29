/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.Group.Twist
public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-!
# Examples: twists of group schemes by Galois cocycles

Usage examples (tests) for `MathlibStaging.AlgebraicGeometry.Group.Twist`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  AlgebraicGeometry.Over

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  {A : Over (Spec (.of K))} [GrpObj A]

/-- The trivial cocycle. -/
example : IsGaloisCocycle (fun _ : Gal(L/K) ↦ (1 : specOver K L ⟶ A)) := fun g h ↦ by
  rw [MonObj.comp_one, _root_.one_mul]

/-- A coboundary `σ ↦ a⁻¹ (σ • a)` is a cocycle. -/
example (a : specOver K L ⟶ A) :
    IsGaloisCocycle (fun σ : Gal(L/K) ↦ a⁻¹ * (galoisAct K σ ≫ a)) := fun g h ↦ by
  simp only [comp_mul, GrpObj.comp_inv, galoisAct_mul, Category.assoc, _root_.mul_assoc,
    mul_inv_cancel_left]

variable [Smooth A.hom] [GeometricallyIrreducible A.hom] {c : Gal(L/K) → (specOver K L ⟶ A)}
  (hc : IsGaloisCocycle c)

/-- The twist of a smooth, geometrically irreducible group scheme by a Galois cocycle is a torsor
under it. -/
example : IsTorsor A (twist hc) := inferInstance

/-- The twist has a point with values in `L`, and its base change to `L` is `A_L`. -/
example : Nonempty ((Over.pullback (specOver K L).hom).obj (twist hc) ≅
    (Over.pullback (specOver K L).hom).obj A) ∧ Nonempty (specOver K L ⟶ twist hc) :=
  ⟨⟨twistPullbackIso hc⟩, ⟨twistPoint hc⟩⟩

/-- The twist of a smooth group scheme is smooth: smoothness descends along `Spec L ⟶ Spec K`. -/
example : Smooth (twist hc).hom :=
  have : Smooth (snd A (specOver K L)).left :=
    MorphismProperty.pullback_snd (P := smooth) _ _ ‹Smooth A.hom›
  (twistAction hc).descentToSpec_of_descendsAlong K @Smooth this

/-- Two points of the twist differ by a unique point of `A`. -/
example {T : Over (Spec (.of K))} (p q : T ⟶ twist hc) : ∃! a : T ⟶ A, a • q = p :=
  ⟨torsorDiv p q, torsorDiv_smul p q, fun a ha ↦ (eq_torsorDiv_iff p q a).mpr ha⟩
