/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.Frobenius

/-!
# Examples: the absolute Frobenius

Usage examples (tests) for `MathlibStaging.AlgebraicGeometry.Frobenius`.
-/

open CategoryTheory AlgebraicGeometry

universe u

variable (p : ℕ) [Fact p.Prime]

/-- The absolute Frobenius is the identity on points and the `p`-th power on sections. -/
example (X : Scheme.{u}) (hp : (p : Γ(X, ⊤)) = 0) (U : X.Opens) (f : Γ(X, U)) (x : X) :
    (X.frobenius p hp).app U f = f ^ p ∧ X.frobenius p hp x = x :=
  ⟨X.frobenius_app p hp U f, X.frobenius_apply p hp x⟩

/-- The absolute Frobenius is natural. -/
example {X Y : Scheme.{u}} (f : X ⟶ Y) (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0) :
    f ≫ Y.frobenius p hY = X.frobenius p hX ≫ f :=
  f.comp_frobenius p hX hY

/-- The absolute Frobenius of an affine scheme is `Spec` of the Frobenius. -/
example (R : CommRingCat.{u}) [CharP R p] (hp : (p : Γ(Spec R, ⊤)) = 0) :
    (Spec R).frobenius p hp = Spec.map (CommRingCat.ofHom (frobenius R p)) :=
  Scheme.frobenius_Spec p R hp
