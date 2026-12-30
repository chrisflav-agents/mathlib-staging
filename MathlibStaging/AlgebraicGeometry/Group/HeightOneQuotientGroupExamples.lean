/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.Group.HeightOneQuotientGroup

/-!
# Examples: the group structure on the height one quotient of an abelian variety

Usage examples (tests) for `MathlibStaging.AlgebraicGeometry.Group.HeightOneQuotientGroup` and
the general lemmas it uses from `MathlibStaging.RingTheory.Flat.Equalizer` and
`MathlibStaging.RingTheory.Localization.BaseChange`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory MonObj AlgebraicGeometry InvariantDerivation Module
  TensorProduct

attribute [local instance] Over.stalkAlgebra charP_functionField_tensor

variable {k : Type u} [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {A : Over (Spec (.of k))} [GrpObj A] [IsAbelianVariety A] (n : Submodule k (invariant A))

/-- **The height one quotient `A / n` is an abelian variety**, and `A ⟶ A / n` is a
homomorphism. -/
example : IsAbelianVariety (heightOneQuotient A n p) ∧ IsMonHom (toHeightOneQuotient n p) :=
  ⟨inferInstance, inferInstance⟩

/-- The multiplication of `A / n` is descended from that of `A`. -/
example : (toHeightOneQuotient n p ⊗ₘ toHeightOneQuotient n p) ≫ μ[heightOneQuotient A n p] =
    μ[A] ≫ toHeightOneQuotient n p :=
  tensorHom_mul n p

/-- `A / n ×ₖ A / n` is the height one quotient of `A ×ₖ A` by the constants of `n ⊕ n`. -/
example : AlgebraicGeometry.heightOneQuotient (prodConstantsField A n).toSubfield
      (pow_mem_prodConstantsField n p) ≅
    (heightOneQuotient A n p ⊗ heightOneQuotient A n p).left :=
  prodHeightOneQuotientIso n p

/-- **The kernel of the tangent map of `A ⟶ A / n` is `n`.** -/
example (hn : ∀ D ∈ n, pMap A p D ∈ n) (D : invariant A) :
    (∀ ω : InvariantDifferential.invariant (heightOneQuotient A n p),
      Over.kaehlerStalkPairing D.val
        (InvariantDifferential.pullbackAt (toHeightOneQuotient n p) (genericPoint A.left) ω) =
          0) ↔ D ∈ n :=
  pairing_pullbackAt_toHeightOneQuotient_eq_zero_iff n p hn D

/-- The invariant derivations in `n` pair trivially with the pullbacks of the invariant
differentials of `A / n`, even if `n` is not restricted. -/
example {D : invariant A} (hD : D ∈ n)
    (ω : InvariantDifferential.invariant (heightOneQuotient A n p)) :
    Over.kaehlerStalkPairing D.val
      (InvariantDifferential.pullbackAt (toHeightOneQuotient n p) (genericPoint A.left) ω) = 0 :=
  pairing_pullbackAt_toHeightOneQuotient_eq_zero n p hD ω

/-- Invariant derivations anticommute with the inverse of `A`. -/
example {D : Derivation k (A.left.presheaf.stalk (genericPoint A.left))
    (A.left.presheaf.stalk (genericPoint A.left))} (hD : D ∈ invariant A)
    (f : A.left.presheaf.stalk (genericPoint A.left)) :
    D (invMap A f) = -invMap A (D f) :=
  derivation_invMap hD f

/-- Kernels of finitely many linear maps commute with tensor products over a field. -/
example {R K S : Type*} [AddCommGroup R] [Module k R] [AddCommGroup K] [Module k K]
    [AddCommGroup S] [Module k S] {J : Type*} [Finite J] (f : J → R →ₗ[k] K)
    (z : R ⊗[k] S) (hz : ∀ j, (f j).rTensor S z = 0) :
    z ∈ LinearMap.range ((⨅ j, LinearMap.ker (f j)).subtype.rTensor S) :=
  LinearMap.mem_range_rTensor_iInf_ker f z hz

/-- Let `K` be the fraction field of a domain `R` over `k`. A ring homomorphism out of
`K ⊗[k] S` is injective if it is injective on `R ⊗[k] S`. -/
example {R K S : Type*} [CommRing R] [IsDomain R] [Algebra k R] [Field K] [Algebra k K]
    [Algebra R K] [IsScalarTower k R K] [IsFractionRing R K] [CommRing S] [Algebra k S]
    {T : Type*} [CommRing T] [Algebra k T] (θ : K ⊗[k] S →ₐ[k] T)
    (hθ : Function.Injective fun z : R ⊗[k] S ↦
      θ (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k R K) (AlgHom.id k S) z)) :
    Function.Injective θ :=
  IsFractionRing.injective_of_injective_comp_tensorProductMap (R := R) θ.toRingHom hθ
