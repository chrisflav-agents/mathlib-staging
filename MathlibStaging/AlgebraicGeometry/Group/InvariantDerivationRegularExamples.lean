/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.Group.InvariantDerivationRegular

/-!
# Examples: invariant derivations are regular

Usage examples (tests) for `MathlibStaging.AlgebraicGeometry.Group.InvariantDerivationRegular`.
-/

open CategoryTheory AlgebraicGeometry InvariantDerivation InvariantDifferential

universe u

attribute [local instance] Over.stalkAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] {G : Over (Spec (.of k))} [GrpObj G]
  [IsAbelianVariety G]

/-- An invariant derivation maps functions regular at a point to functions regular there. -/
example {D} (hD : D ∈ InvariantDerivation.invariant G) (x : G.left)
    (f : G.left.presheaf.stalk x) :
    Over.toGenericStalk G x (restrictStalk hD x f) = D (Over.toGenericStalk G x f) :=
  toGenericStalk_restrictStalk hD x f

/-- The values of the invariant differentials at a point form a basis of the differentials
there. -/
example (x : G.left) (ξ : G.hom.KaehlerStalk x) :
    ∑ i, Over.kaehlerStalkPairing (restrictStalk (dualBasis G i).property x) ξ •
      valueAt x (invariantBasisElem G i) = ξ :=
  sum_kaehlerStalkPairing_restrictStalk_smul_valueAt x ξ

/-- The pairing of a restricted invariant derivation with the value of an invariant differential
is constant. -/
example {D} (hD : D ∈ InvariantDerivation.invariant G) (x : G.left)
    (ω : InvariantDifferential.invariant G) :
    Over.kaehlerStalkPairing (restrictStalk hD x) (valueAt x ω) =
      algebraMap k _ (pairing G ⟨D, hD⟩ ω) :=
  kaehlerStalkPairing_restrictStalk_valueAt hD x ω
