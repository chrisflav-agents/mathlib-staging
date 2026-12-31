/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.FrobeniusQuotient

/-!
# Examples: the Frobenius quotient

Usage examples (tests) for `MathlibStaging.AlgebraicGeometry.FrobeniusQuotient`.
-/

open CategoryTheory AlgebraicGeometry

universe u

variable {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (X : Over (Spec (.of k)))
  [IsIntegral X.left] [CharP X.left.functionField p]

/-- A morphism whose pulled back functions are killed by all derivations factors through the
Frobenius quotient. -/
example {Y : Over (Spec (.of k))} (g : X ⟶ Y)
    (hg : ∀ (V : Y.left.Opens) (s : Γ(Y.left, V)),
      g.left.app V s ∈ HeightOneQuotient.subring (Over.frobeniusField X) (g.left ⁻¹ᵁ V)) :
    Over.toFrobeniusQuotient X p ≫ Over.frobeniusQuotientLift X p g hg = g :=
  Over.toFrobeniusQuotient_frobeniusQuotientLift X p g hg

/-- The Frobenius of `X` factors through the Frobenius quotient, over the Frobenius of `k`. -/
example : (Over.toFrobeniusQuotient X p).left ≫ Over.fromFrobeniusQuotient X p =
      X.left.frobenius p (Over.natCast_appTop_eq_zero X p) ∧
    Over.fromFrobeniusQuotient X p ≫ X.hom =
      (Over.frobeniusQuotient X p).hom ≫ Spec.map (CommRingCat.ofHom (frobenius k p)) :=
  ⟨Over.toFrobeniusQuotient_fromFrobeniusQuotient X p, Over.fromFrobeniusQuotient_hom X p⟩

/-- Under Serre's condition, the Frobenius quotient is the Frobenius twist. -/
example [PerfectField k] [LocallyOfFiniteType X.hom] (hX : Over.IsPowClosed X p) :
    IsIso (Over.fromFrobeniusQuotient X p) :=
  Over.isIso_fromFrobeniusQuotient X p hX

/-- The Frobenius factors through every height one quotient, over the Frobenius of the base. -/
example {Z : Scheme.{u}} [IsIntegral Z] [CharP Z.functionField p] (E : Subfield Z.functionField)
    (hE : ∀ x : Z.functionField, x ^ p ∈ E) (hp : (p : Γ(Z, ⊤)) = 0) {S : Scheme.{u}}
    (hS : (p : Γ(S, ⊤)) = 0) (r : Z ⟶ S) (r' : heightOneQuotient E hE ⟶ S)
    (h : toHeightOneQuotient E hE ≫ r' = r) :
    HeightOneQuotient.frobeniusLift E hE hp ≫ r = r' ≫ S.frobenius p hS :=
  HeightOneQuotient.frobeniusLift_comp E hE hp hS r r' h
