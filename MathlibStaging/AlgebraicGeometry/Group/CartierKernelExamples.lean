/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.Group.CartierKernel

/-!
# Examples: the kernel of the pullback of invariant differentials

Usage examples (tests) for `MathlibStaging.AlgebraicGeometry.Group.CartierKernel` and for
Hochschild's formula in `MathlibStaging.RingTheory.Derivation.Hochschild`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry InvariantDerivation

variable {k : Type u} [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {A X : Over (Spec (.of k))} [GrpObj A] [IsAbelianVariety A] [IsIntegral X.left] (γ : X ⟶ A)
  (hγ : γ.left (genericPoint X.left) = genericPoint A.left)

include hγ in
/-- For a dominant `γ : X ⟶ A`, the orthogonal `n` of the kernel of `γ^*` is a restricted Lie
subalgebra of the Lie algebra of `A`: it is stable under the bracket and the `p`-map. -/
example (D E : invariant A) (hD : D ∈ pullbackOrthogonal γ) (hE : E ∈ pullbackOrthogonal γ) :
    ⁅D, E⁆ ∈ pullbackOrthogonal γ ∧ pMap A p D ∈ pullbackOrthogonal γ :=
  ⟨(pullbackOrthogonal γ).lie_mem hD hE, pMap_mem_pullbackOrthogonal γ p hγ hD⟩

/-- `γ^*` is injective on invariant differentials if and only if `n` is the whole Lie algebra. -/
example : Function.Injective (InvariantDifferential.pullbackAt γ (genericPoint X.left)) ↔
    pullbackOrthogonal γ = ⊤ :=
  (pullbackOrthogonal_eq_top_iff γ).symm

/-- Hochschild's formula for one derivation of a ring of characteristic `p`. -/
example {R : Type*} [CommRing R] [CharP R p] (D : Derivation ℤ R R) (a : R) :
    (a • D).iterateExpChar p = a ^ p • D.iterateExpChar p + (⇑(a • D))^[p - 1] a • D :=
  D.iterateExpChar_smul_self p a

/-- The `p`-curvature of `D + s` on the trivial line bundle. -/
example {R : Type*} [CommRing R] [CharP R p] (D : Derivation ℤ R R) (s : R) :
    (fun f ↦ D f + s * f)^[p] 1 = s ^ p + (⇑D)^[p - 1] s :=
  D.iterate_add_mul_one s p
