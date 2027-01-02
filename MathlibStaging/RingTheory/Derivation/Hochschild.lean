/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Derivation.MapCoeffs
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Hochschild's formula for the `p`-th power of a derivation

In prime characteristic `p`, the `p`-th power of a derivation is a derivation
(`Derivation.iterateExpChar`). We compute the `p`-th power of a linear combination of pairwise
commuting derivations: if `Δ = ∑ᵢ cᵢ Dᵢ`, then `Δ^p = ∑ᵢ cᵢ^p Dᵢ^p + ∑ᵢ Δ^{p-1}(cᵢ) Dᵢ`
(Hochschild, *Simple algebras with purely inseparable splitting fields of exponent 1*, Lemma 1,
for one derivation). We prove it in a relative form, where `Δ` is a derivation of a second ring
`B` related to the `Dᵢ` along a ring homomorphism `φ : A → B` by `Δ ∘ φ = ∑ᵢ cᵢ φ ∘ Dᵢ`.

## Main results

* `Derivation.iterate_add_mul_one`: for a derivation `D` and an element `s` of a commutative ring of
  characteristic `p`, the operator `T = D + s` satisfies `T^p 1 = s^p + D^{p-1} s`. This is the
  `p`-curvature of the connection `D + s` on the trivial line bundle.
* `Derivation.iterate_apply_ringHom_eq`: the relative form of Hochschild's formula.
* `Derivation.iterateExpChar_sum_smul`, `Derivation.iterateExpChar_smul_self`: Hochschild's formula.

## Implementation notes

The rank one identity `T^p 1 = s^p + D^{p-1} s` is proved by a test-ring argument: on `A[X]` with
the derivation `D' = D + s ∂/∂X`, which satisfies `D' X = s`, the iterates `D'^m` act on
polynomials with integer coefficients as differential operators `∑ₗ Pₘ,ₗ ∂^l`, with
`∑ₗ Pₘ,ₗ = T^m 1` (`Derivation.twistedSymbol`). Since `D'^p` is a derivation, evaluating it on
`X^j` for `2 ≤ j < p` shows `j! Pₚ,ⱼ = 0`.

The general case reduces to the rank one identity: the iterates `Δ^m ∘ φ` are the operators
`∑_α Pₘ,α φ ∘ D^α` whose symbols `Pₘ ∈ B[ξ₁, …, ξₙ]` are the iterates of `D + s` on `1`, for the
coefficientwise derivation `D` of `B[ξ]` (`Derivation.mvPolynomialMapCoeffs`) and
`s = ∑ᵢ cᵢ ξᵢ`.
-/

@[expose] public section

namespace Derivation

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

section twisted

open Polynomial

variable (D : Derivation R A A)

/-- The derivation `D` of `A` acting on the coefficients of polynomials. -/
noncomputable def polynomialMapCoeffs : Derivation R A[X] A[X] :=
  PolynomialModule.equivPolynomialSelf.compDer D.mapCoeffs

@[simp]
lemma coeff_polynomialMapCoeffs (f : A[X]) (n : ℕ) :
    (D.polynomialMapCoeffs f).coeff n = D (f.coeff n) :=
  rfl

@[simp]
lemma polynomialMapCoeffs_monomial (n : ℕ) (a : A) :
    D.polynomialMapCoeffs (monomial n a) = monomial n (D a) := by
  ext m
  by_cases h : n = m
  · subst h; simp
  · simp [coeff_monomial, h]

@[simp]
lemma polynomialMapCoeffs_C (a : A) : D.polynomialMapCoeffs (C a) = C (D a) := by
  simpa only [monomial_zero_left] using D.polynomialMapCoeffs_monomial 0 a

lemma eval_one_polynomialMapCoeffs (f : A[X]) :
    (D.polynomialMapCoeffs f).eval 1 = D (f.eval 1) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, eval_add, eval_add, hf, hg, map_add]
  | monomial n a => simp

/-- The symbols of the iterates of the twisted operator `D + s` (see `iterate_add_mul_one`). -/
noncomputable def twistedSymbol (s : A) : ℕ → A[X]
  | 0 => 1
  | m + 1 => D.polynomialMapCoeffs (twistedSymbol s m) + C s * (X * twistedSymbol s m)

variable (s : A)

lemma twistedSymbol_succ (m : ℕ) : D.twistedSymbol s (m + 1) =
    D.polynomialMapCoeffs (D.twistedSymbol s m) + C s * (X * D.twistedSymbol s m) :=
  rfl

lemma coeff_twistedSymbol_succ_zero (m : ℕ) : (D.twistedSymbol s (m + 1)).coeff 0 = 0 := by
  induction m with
  | zero => simp [twistedSymbol]
  | succ m ih => simp [twistedSymbol_succ _ _ (m + 1), ih]

lemma coeff_twistedSymbol_of_lt (m : ℕ) :
    (∀ n, m < n → (D.twistedSymbol s m).coeff n = 0) ∧ (D.twistedSymbol s m).coeff m = s ^ m := by
  induction m with
  | zero => exact ⟨fun n hn ↦ by simp [twistedSymbol, coeff_one, hn.ne'], by simp [twistedSymbol]⟩
  | succ m ih =>
    refine ⟨fun n hn ↦ ?_, ?_⟩
    · obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      simp [twistedSymbol_succ, ih.1 (n + 1) (by omega), ih.1 n (by omega)]
    · simp [twistedSymbol_succ, ih.1 (m + 1) (by omega), ih.2, pow_succ']

lemma eval_one_twistedSymbol (m : ℕ) :
    (D.twistedSymbol s m).eval 1 = (fun f ↦ D f + s * f)^[m] 1 := by
  induction m with
  | zero => simp [twistedSymbol]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ← ih, twistedSymbol_succ, eval_add,
      eval_one_polynomialMapCoeffs]
    simp

/-- The differential operator `∑ₗ Qₗ ∂^l` on `A[X]` with symbol `Q`. -/
noncomputable def symbolApply (Q g : A[X]) : A[X] :=
  Q.coeff.sum fun l a ↦ C a * derivative^[l] g

lemma symbolApply_add (Q Q' g : A[X]) :
    symbolApply (Q + Q') g = symbolApply Q g + symbolApply Q' g :=
  Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [C_add, add_mul])

@[simp]
lemma symbolApply_monomial (n : ℕ) (a : A) (g : A[X]) :
    symbolApply (monomial n a) g = C a * derivative^[n] g :=
  Finsupp.sum_single_index (by simp)

lemma coeff_symbolApply_X_pow_zero (Q : A[X]) (j : ℕ) :
    (symbolApply Q (X ^ j)).coeff 0 = Q.coeff j * j.factorial := by
  rw [symbolApply, Finsupp.sum, finsetSum_coeff, Finset.sum_eq_single j]
  · simp [iterate_derivative_X_pow_eq_C_mul, Nat.descFactorial_self]
  · intro l _ hl
    rw [iterate_derivative_X_pow_eq_C_mul, ← mul_assoc, ← C_mul, coeff_C_mul, coeff_X_pow]
    rcases Nat.lt_or_gt_of_ne hl with hl | hl
    · simp [show 0 ≠ j - l by omega]
    · rw [(Nat.descFactorial_eq_zero_iff_lt).mpr hl]; simp
  · intro h
    simp [notMem_support_iff.mp h]

section test

/-- The derivation `D + s ∂/∂X` of `A[X]`, which extends `D` and maps `X` to `s`. -/
noncomputable def twistedTest : Derivation R A[X] A[X] :=
  D.polynomialMapCoeffs + C s • (derivative' : Derivation A A[X] A[X]).restrictScalars R

lemma twistedTest_apply (f : A[X]) :
    D.twistedTest s f = D.polynomialMapCoeffs f + C s * derivative f :=
  rfl

lemma iterate_twistedTest_C (m : ℕ) (a : A) : (⇑(D.twistedTest s))^[m] (C a) = C ((⇑D)^[m] a) := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, twistedTest_apply, derivative_C, mul_zero,
      add_zero, polynomialMapCoeffs_C, ih, Function.iterate_succ_apply]

lemma twistedTest_symbolApply {g : A[X]} (hg : ∀ l, D.polynomialMapCoeffs (derivative^[l] g) = 0)
    (Q : A[X]) : D.twistedTest s (symbolApply Q g) =
      symbolApply (D.polynomialMapCoeffs Q + C s * (X * Q)) g := by
  induction Q using Polynomial.induction_on' with
  | add Q Q' hQ hQ' =>
    rw [symbolApply_add, map_add, hQ, hQ', map_add, mul_add, mul_add]
    simp only [symbolApply_add]
    abel
  | monomial n a =>
    rw [symbolApply_monomial, polynomialMapCoeffs_monomial, X_mul_monomial, C_mul_monomial,
      symbolApply_add, symbolApply_monomial, symbolApply_monomial, leibniz, smul_eq_mul,
      smul_eq_mul, twistedTest_apply, hg, zero_add, twistedTest_apply, polynomialMapCoeffs_C,
      derivative_C, mul_zero, add_zero, Function.iterate_succ_apply', C_mul]
    ring

lemma iterate_twistedTest {g : A[X]} (hg : ∀ l, D.polynomialMapCoeffs (derivative^[l] g) = 0)
    (m : ℕ) : (⇑(D.twistedTest s))^[m] g = symbolApply (D.twistedSymbol s m) g := by
  induction m with
  | zero =>
    rw [Function.iterate_zero_apply, twistedSymbol, ← C_1, symbolApply,
      ← monomial_zero_left, coeff_monomial, Finsupp.sum_single_index (by simp)]
    simp
  | succ m ih => rw [Function.iterate_succ_apply', ih, twistedTest_symbolApply _ _ hg,
      twistedSymbol_succ]

lemma polynomialMapCoeffs_iterate_derivative_X_pow (j l : ℕ) :
    D.polynomialMapCoeffs (derivative^[l] (X ^ j : A[X])) = 0 := by
  rw [iterate_derivative_X_pow_eq_C_mul, C_mul_X_pow_eq_monomial, polynomialMapCoeffs_monomial,
    map_natCast, monomial_zero_right]

end test

/-- **The `p`-curvature of a rank one connection.** For a derivation `D` and an element `s` of a
commutative ring of prime characteristic `p`, the operator `T = D + s` satisfies
`T^p 1 = s^p + D^{p-1} s`. -/
theorem iterate_add_mul_one (p : ℕ) [hp : Fact p.Prime] [CharP A p] :
    (fun f ↦ D f + s * f)^[p] 1 = s ^ p + (⇑D)^[p - 1] s := by
  have : ExpChar A[X] p := ExpChar.prime hp.out
  set P := D.twistedSymbol s p
  have hP : ∀ j, ((⇑(D.twistedTest s))^[p] (X ^ j)).coeff 0 = P.coeff j * j.factorial :=
    fun j ↦ by rw [iterate_twistedTest _ _ (D.polynomialMapCoeffs_iterate_derivative_X_pow j),
      coeff_symbolApply_X_pow_zero]
  have hmid (j : ℕ) (hj₂ : 2 ≤ j) (hjp : j < p) : P.coeff j = 0 := by
    have h := hP j
    rw [← Derivation.iterateExpChar_apply, leibniz_pow, Derivation.iterateExpChar_apply,
      smul_eq_mul, nsmul_eq_mul, mul_left_comm, coeff_X_pow_mul'] at h
    simp only [show ¬j - 1 ≤ 0 by omega, ite_false] at h
    have hu : IsUnit (j.factorial : A) := by
      have hcop : Nat.Coprime j.factorial p := Nat.Coprime.symm <|
        (Nat.Prime.coprime_iff_not_dvd hp.out).mpr fun h ↦ by
          rw [Nat.Prime.dvd_factorial hp.out] at h; omega
      simpa using (ZMod.unitOfCoprime _ hcop).isUnit.map (ZMod.castHom (dvd_refl p) A)
    exact (hu.mul_left_eq_zero).mp h.symm
  have h₁ : P.coeff 1 = (⇑D)^[p - 1] s := by
    have h := hP 1
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.out.one_le).symm⟩
    have hX : D.polynomialMapCoeffs X = 0 := by
      rw [← monomial_one_one_eq_X, polynomialMapCoeffs_monomial, map_one_eq_zero,
        monomial_zero_right]
    rw [pow_one, hq, Function.iterate_succ_apply, twistedTest_apply, derivative_X, mul_one, hX,
      zero_add, iterate_twistedTest_C, coeff_C_zero, Nat.factorial_one, Nat.cast_one,
      mul_one] at h
    rw [← h, hq, Nat.add_sub_cancel]
  obtain ⟨hlt, hp'⟩ := D.coeff_twistedSymbol_of_lt s p
  have h₀ : P.coeff 0 = 0 := by
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.out.one_le).symm⟩
    simp only [P, hq]
    exact D.coeff_twistedSymbol_succ_zero s q
  have hdeg : P.degree < ↑(p + 1) := (degree_lt_iff_coeff_zero P (p + 1)).mpr hlt
  have := D.eval_one_twistedSymbol s p
  rw [eval_eq_sum_range' hdeg, Finset.sum_eq_add 1 p hp.out.one_lt.ne] at this
  · rw [← this]
    rw [one_pow, one_pow, mul_one, mul_one, h₁, show P.coeff p = s ^ p from hp', add_comm]
  · intro c hc ⟨hc₁, hcp⟩
    rw [Finset.mem_range] at hc
    rcases Nat.lt_or_ge c 2 with hc₂ | hc₂
    · rw [show c = 0 by omega, h₀, zero_mul]
    · rw [hmid c hc₂ (by omega), zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr (by have := hp.out.one_lt; omega)) h
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

end twisted

section mvPolynomial

variable (D : Derivation R A A) {σ : Type*}

/-- The `R`-linear map applying `D` to the coefficients of multivariate polynomials. -/
noncomputable def mvPolynomialMapCoeffsLinearMap : MvPolynomial σ A →ₗ[R] MvPolynomial σ A where
  toFun f := .ofCoeff (Finsupp.mapRange D D.map_zero f.coeff)
  map_add' f g := by ext m; simp
  map_smul' r f := by ext m; simp

lemma coeff_mvPolynomialMapCoeffsLinearMap (f : MvPolynomial σ A) (m : σ →₀ ℕ) :
    (D.mvPolynomialMapCoeffsLinearMap f).coeff m = D (f.coeff m) :=
  rfl

lemma mvPolynomialMapCoeffsLinearMap_monomial (m : σ →₀ ℕ) (a : A) :
    D.mvPolynomialMapCoeffsLinearMap (MvPolynomial.monomial m a) =
      MvPolynomial.monomial m (D a) := by
  classical
  refine MvPolynomial.ext _ _ fun n ↦ ?_
  rw [coeff_mvPolynomialMapCoeffsLinearMap, MvPolynomial.coeff_monomial,
    MvPolynomial.coeff_monomial]
  split_ifs <;> simp

/-- The derivation `D` of `A` acting on the coefficients of multivariate polynomials. -/
noncomputable def mvPolynomialMapCoeffs : Derivation R (MvPolynomial σ A) (MvPolynomial σ A) where
  toLinearMap := D.mvPolynomialMapCoeffsLinearMap
  map_one_eq_zero' := by
    rw [← MvPolynomial.C_1, ← MvPolynomial.monomial_zero', mvPolynomialMapCoeffsLinearMap_monomial,
      map_one_eq_zero, MvPolynomial.monomial_zero]
  leibniz' f g := by
    induction f using MvPolynomial.induction_on' with
    | add f f' hf hf' => simp only [add_mul, map_add, hf, hf', add_smul, smul_add]; abel
    | monomial m a =>
      induction g using MvPolynomial.induction_on' with
      | add g g' hg hg' => simp only [mul_add, map_add, hg, hg', add_smul, smul_add]; abel
      | monomial n b =>
        simp only [MvPolynomial.monomial_mul_monomial, mvPolynomialMapCoeffsLinearMap_monomial,
          smul_eq_mul, leibniz, map_add, add_comm n m]

@[simp]
lemma coeff_mvPolynomialMapCoeffs (f : MvPolynomial σ A) (m : σ →₀ ℕ) :
    (D.mvPolynomialMapCoeffs f).coeff m = D (f.coeff m) :=
  rfl

@[simp]
lemma mvPolynomialMapCoeffs_monomial (m : σ →₀ ℕ) (a : A) :
    D.mvPolynomialMapCoeffs (MvPolynomial.monomial m a) = MvPolynomial.monomial m (D a) :=
  D.mvPolynomialMapCoeffsLinearMap_monomial m a

end mvPolynomial

section relative

open MvPolynomial

variable {ι : Type*} {D : ι → Derivation R A A}

lemma pairwise_commute_range (hD : ∀ i j, ⁅D i, D j⁆ = 0) :
    (Set.range fun i ↦ (D i : Module.End R A)).Pairwise Commute := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ -
  rw [commute_iff_lie_eq, ← commutator_coe_linear_map, hD i j, coe_zero_linearMap]

open scoped IsMulCommutative in
/-- The composite `D^α = ∏ᵢ Dᵢ^{αᵢ}` of powers of pairwise commuting derivations. -/
noncomputable def mvIterate (D : ι → Derivation R A A) (hD : ∀ i j, ⁅D i, D j⁆ = 0)
    (α : ι →₀ ℕ) : Module.End R A :=
  haveI := Algebra.isMulCommutative_adjoin R (pairwise_commute_range hD)
  (aeval (R := R) (S₁ := Algebra.adjoin R (Set.range fun i ↦ (D i : Module.End R A)))
    (fun i ↦ ⟨D i, Algebra.subset_adjoin ⟨i, rfl⟩⟩) (monomial α 1) :)

variable (hD : ∀ i j, ⁅D i, D j⁆ = 0)

open scoped IsMulCommutative in
lemma mvIterate_zero : mvIterate D hD 0 = 1 := by
  have := Algebra.isMulCommutative_adjoin R (pairwise_commute_range hD)
  rw [mvIterate, monomial_zero', C_1, map_one, OneMemClass.coe_one]

open scoped IsMulCommutative in
lemma mvIterate_single_add (i : ι) (α : ι →₀ ℕ) :
    mvIterate D hD (Finsupp.single i 1 + α) = D i * mvIterate D hD α := by
  have := Algebra.isMulCommutative_adjoin R (pairwise_commute_range hD)
  rw [mvIterate, monomial_single_add, pow_one, map_mul, aeval_X, MulMemClass.coe_mul]
  rfl

open scoped IsMulCommutative in
lemma mvIterate_single (i : ι) (n : ℕ) :
    mvIterate D hD (Finsupp.single i n) = (D i : Module.End R A) ^ n := by
  have := Algebra.isMulCommutative_adjoin R (pairwise_commute_range hD)
  rw [mvIterate, ← X_pow_eq_monomial, map_pow, aeval_X, SubmonoidClass.coe_pow]

variable {B : Type*} [CommRing B] (φ : A →+* B)

/-- The value at `a` of the operator `∑_α P_α φ ∘ D^α` with symbol `P`. -/
noncomputable def symbolApplyAt (a : A) : MvPolynomial ι B →ₗ[B] B :=
  (basisMonomials ι B).constr B fun α ↦ φ (mvIterate D hD α a)

lemma symbolApplyAt_monomial (a : A) (α : ι →₀ ℕ) (b : B) :
    symbolApplyAt hD φ a (monomial α b) = b * φ (mvIterate D hD α a) := by
  have : monomial α b = b • basisMonomials ι B α := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [this, LinearMap.map_smul, symbolApplyAt, Module.Basis.constr_basis, smul_eq_mul]

lemma symbolApplyAt_one (a : A) : symbolApplyAt hD φ a 1 = φ a := by
  rw [← C_1, ← monomial_zero', symbolApplyAt_monomial, mvIterate_zero, one_mul,
    one_apply_eq_self]

variable [Algebra R B] [Fintype ι] {Δ : Derivation R B B} {c : ι → B}
  (hΔ : ∀ a, Δ (φ a) = ∑ i, c i * φ (D i a))

include hΔ in
lemma apply_symbolApplyAt (a : A) (P : MvPolynomial ι B) :
    Δ (symbolApplyAt hD φ a P) =
      symbolApplyAt hD φ a (Δ.mvPolynomialMapCoeffs P + (∑ i, C (c i) * X i) * P) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add, map_add, hP, hQ, map_add, mul_add]
    simp only [map_add]
    abel
  | monomial α b =>
    rw [symbolApplyAt_monomial, leibniz, smul_eq_mul, smul_eq_mul, hΔ, Finset.mul_sum,
      Finset.sum_mul, map_add, map_sum, mvPolynomialMapCoeffs_monomial, symbolApplyAt_monomial,
      add_comm]
    congr 1
    · exact mul_comm _ _
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc, ← pow_one (X i), ← monomial_single_add, C_mul_monomial,
      symbolApplyAt_monomial, mvIterate_single_add, mul_apply_eq_comp, coeFn_coe]
    ring

include hΔ in
lemma iterate_apply_eq_symbolApplyAt (a : A) (m : ℕ) :
    (⇑Δ)^[m] (φ a) = symbolApplyAt hD φ a
      ((fun P ↦ Δ.mvPolynomialMapCoeffs P + (∑ i, C (c i) * X i) * P)^[m] 1) := by
  induction m with
  | zero => rw [Function.iterate_zero_apply, Function.iterate_zero_apply, symbolApplyAt_one]
  | succ m ih => rw [Function.iterate_succ_apply', ih, apply_symbolApplyAt hD φ hΔ,
      Function.iterate_succ_apply']

lemma iterate_mvPolynomialMapCoeffs_sum (m : ℕ) :
    (⇑Δ.mvPolynomialMapCoeffs)^[m] (∑ i, C (c i) * X i) = ∑ i, C ((⇑Δ)^[m] (c i)) * X i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    simp only [C_mul_X_eq_monomial, mvPolynomialMapCoeffs_monomial,
      Function.iterate_succ_apply']

include hD hΔ in
/-- **Hochschild's formula, relative version.** Let `D₁, …, Dₙ` be pairwise commuting derivations
of `A`, let `φ : A → B` be a ring homomorphism into a ring of prime characteristic `p`, and let `Δ`
be a derivation of `B` with `Δ ∘ φ = ∑ᵢ cᵢ φ ∘ Dᵢ`. Then
`Δ^p ∘ φ = ∑ᵢ cᵢ^p φ ∘ Dᵢ^p + ∑ᵢ Δ^{p-1}(cᵢ) φ ∘ Dᵢ`. -/
theorem iterate_apply_ringHom_eq (p : ℕ) [Fact p.Prime] [CharP B p] (a : A) :
    (⇑Δ)^[p] (φ a) =
      ∑ i, c i ^ p * φ ((⇑(D i))^[p] a) + ∑ i, (⇑Δ)^[p - 1] (c i) * φ (D i a) := by
  rw [iterate_apply_eq_symbolApplyAt hD φ hΔ, iterate_add_mul_one,
    iterate_mvPolynomialMapCoeffs_sum, sum_pow_char, map_add, map_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, ← map_pow, C_mul_X_pow_eq_monomial, symbolApplyAt_monomial, mvIterate_single,
      pow_apply_eq_iterate, coeFn_coe]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [C_mul_X_eq_monomial, symbolApplyAt_monomial, mvIterate_single, pow_one, coeFn_coe]

omit [Fintype ι] in
include hD in
/-- **Hochschild's formula.** For pairwise commuting derivations `Dᵢ` of a commutative ring of prime
characteristic `p` and `Δ = ∑ᵢ cᵢ Dᵢ`, `Δ^p = ∑ᵢ cᵢ^p Dᵢ^p + ∑ᵢ Δ^{p-1}(cᵢ) Dᵢ`. -/
theorem iterateExpChar_sum_smul [Fintype ι] (p : ℕ) [Fact p.Prime] [CharP A p] (c : ι → A) :
    (∑ i, c i • D i).iterateExpChar p = ∑ i, c i ^ p • (D i).iterateExpChar p +
      ∑ i, (⇑(∑ i, c i • D i))^[p - 1] (c i) • D i := by
  ext a
  have := iterate_apply_ringHom_eq hD (RingHom.id A) (Δ := ∑ i, c i • D i) (c := c)
    (fun a ↦ by simp [smul_eq_mul]) p a
  simpa [iterateExpChar_apply, smul_eq_mul] using this

/-- **Hochschild's formula for one derivation.** In prime characteristic `p`,
`(a D)^p = a^p D^p + (a D)^{p-1}(a) D`. -/
theorem iterateExpChar_smul_self (D : Derivation R A A) (p : ℕ) [Fact p.Prime] [CharP A p]
    (a : A) : (a • D).iterateExpChar p = a ^ p • D.iterateExpChar p +
      (⇑(a • D))^[p - 1] a • D := by
  simpa using iterateExpChar_sum_smul (D := fun _ : Unit ↦ D) (fun _ _ ↦ by simp) p fun _ ↦ a

end relative

end Derivation
