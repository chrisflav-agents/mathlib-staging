/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.RingTheory.Smooth.Field
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
-/

@[expose] public section

open KaehlerDifferential IntermediateField

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- Let `y` be algebraically independent over `k` in `L`, with `L` separable algebraic over
`k(y)`. Then the differentials `d yᵢ` form a basis of `Ω[L⁄k]`: it is the base change of
`Ω[k(y)⁄k]` since `L / k(y)` is formally étale, and `Ω[k(y)⁄k]` is the localization of the free
module `Ω[k[y]⁄k]`. -/
theorem AlgebraicIndependent.exists_basis_kaehlerDifferential {ι : Type*} {y : ι → L}
    (hy : AlgebraicIndependent k y) [Algebra.IsSeparable (adjoin k (Set.range y)) L] :
    ∃ b : Module.Basis ι L Ω[L⁄k], ∀ i, b i = D k L (y i) := by
  let E := adjoin k (Set.range y)
  let φ : MvPolynomial ι k →ₐ[k] E :=
    MvPolynomial.aeval fun i ↦ (⟨y i, subset_adjoin _ _ ⟨i, rfl⟩⟩ : E)
  have hφ (p : MvPolynomial ι k) : (φ p : L) = MvPolynomial.aeval y p := by
    have : E.val.comp φ = MvPolynomial.aeval y := MvPolynomial.algHom_ext fun i ↦ by simp [φ]
    exact DFunLike.congr_fun this p
  let : Algebra (MvPolynomial ι k) E := φ.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial ι k) E := .of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  have : FaithfulSMul (MvPolynomial ι k) E := by
    refine (faithfulSMul_iff_algebraMap_injective _ _).mpr fun p q h ↦ ?_
    refine algebraicIndependent_iff_injective_aeval.mp hy ?_
    rw [← hφ, ← hφ]
    exact congrArg Subtype.val h
  have : IsFractionRing (MvPolynomial ι k) E := by
    refine .of_field _ _ fun z ↦ ?_
    obtain ⟨r, hr, s, hs, e⟩ := mem_adjoin_iff_div.mp z.prop
    rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
    obtain ⟨p, rfl⟩ := hr
    obtain ⟨q, rfl⟩ := hs
    refine ⟨p, q, Subtype.ext ?_⟩
    simp only [IntermediateField.coe_div, RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_ofClass,
      RingHom.coe_ofClass, hφ, e]
  have : Algebra.FormallyEtale (MvPolynomial ι k) E :=
    .of_isLocalization (nonZeroDivisors (MvPolynomial ι k))
  have : Algebra.FormallyEtale E L := .of_isSeparable E L
  refine ⟨((((mvPolynomialBasis k ι).baseChange E).map
    (tensorKaehlerEquivOfFormallyEtale k _ E)).baseChange L).map
      (tensorKaehlerEquivOfFormallyEtale k E L), fun i ↦ ?_⟩
  simp only [Module.Basis.map_apply, Module.Basis.baseChange_apply, mvPolynomialBasis_apply,
    tensorKaehlerEquivOfFormallyEtale_apply, mapBaseChange_tmul, one_smul, map_D]
  congr 1
  exact (hφ (MvPolynomial.X i)).trans (MvPolynomial.aeval_X y i)

/-- Let `y` be algebraically independent over `k` in `L`, with `L` separable algebraic over
`k(y)`. Then `Ω[L⁄k]` has a basis indexed by `y`. -/
theorem AlgebraicIndependent.nonempty_basis_kaehlerDifferential {ι : Type*} {y : ι → L}
    (hy : AlgebraicIndependent k y) [Algebra.IsSeparable (adjoin k (Set.range y)) L] :
    Nonempty (Module.Basis ι L Ω[L⁄k]) :=
  ⟨hy.exists_basis_kaehlerDifferential.choose⟩

/-- For a finitely generated extension `L` of a perfect field `k` (e.g. of characteristic zero),
`Ω[L⁄k]` has dimension the transcendence degree of `L / k`. -/
theorem KaehlerDifferential.finrank_eq_trdeg [PerfectField k] [Algebra.EssFiniteType k L] :
    Module.finrank L Ω[L⁄k] = (Algebra.trdeg k L).toNat := by
  obtain ⟨s, hs, _⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k L
  have : Algebra.IsSeparable (adjoin k (Set.range ((↑) : s → L))) L := by
    convert! ‹Algebra.IsSeparable (adjoin k (s : Set L)) L› <;> simp
  obtain ⟨b⟩ := hs.1.nonempty_basis_kaehlerDifferential
  rw [Module.finrank_eq_card_basis b, ← hs.cardinalMk_eq_trdeg, Cardinal.mk_toNat_eq_card]
