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

/-!
# Hochschild's formula for the `p`-th power of a derivation

In characteristic `p`, the `p`-th power of a derivation is a derivation
(`Derivation.iterateExpChar`). We compute the `p`-th power of a linear combination of commuting
derivations.

## Main results

* `Derivation.iterate_add_mul_one`: for a derivation `D` and an element `s` of a commutative ring of
  characteristic `p`, the operator `T = D + s` satisfies `T^p 1 = s^p + D^{p-1} s`. This is the
  `p`-curvature of the connection `D + s` on the trivial line bundle.

## Implementation notes

The identity `T^p 1 = s^p + D^{p-1} s` is proved by a test-ring argument: on `A[X]` with the
derivation `D' = D + s ∂/∂X`, which satisfies `D' X = s`, the iterates `D'^m` are differential
operators `∑ₗ Pₘ,ₗ ∂^l` in `∂ = ∂/∂X` on polynomials with integer coefficients, with
`∑ₗ Pₘ,ₗ = T^m 1`. Since `D'^p` is a derivation, evaluating it on `X^j` for `2 ≤ j < p` shows
`j! Pₚ,ⱼ = 0`.
-/

@[expose] public section

open Polynomial

namespace Derivation

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (D : Derivation R A A)

section twisted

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
  Q.sum fun l a ↦ C a * derivative^[l] g

lemma symbolApply_add (Q Q' g : A[X]) :
    symbolApply (Q + Q') g = symbolApply Q g + symbolApply Q' g :=
  sum_add_index _ _ _ (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [C_add, add_mul])

@[simp]
lemma symbolApply_monomial (n : ℕ) (a : A) (g : A[X]) :
    symbolApply (monomial n a) g = C a * derivative^[n] g :=
  sum_monomial_index _ _ (by simp)

lemma coeff_symbolApply_X_pow_zero (Q : A[X]) (j : ℕ) :
    (symbolApply Q (X ^ j)).coeff 0 = Q.coeff j * j.factorial := by
  rw [symbolApply, coeff_sum, Polynomial.sum_def, Finset.sum_eq_single j]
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
    rw [Function.iterate_zero_apply, twistedSymbol, ← C_1, symbolApply, sum_C_index (by simp)]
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
  have hdeg : P.natDegree < p + 1 :=
    Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr hlt)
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

end Derivation
