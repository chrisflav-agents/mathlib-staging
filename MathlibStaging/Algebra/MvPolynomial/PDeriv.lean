/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Derivative

/-!
-/

@[expose] public section

open Polynomial

namespace MvPolynomial

/-- **Chain rule.** The derivative of `F(g₁, …, gₙ)` for polynomials `gᵢ` is
`∑ (∂ᵢF)(g) gᵢ'`. -/
theorem derivative_aeval {σ R T : Type*} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype σ] (g : σ → T[X]) (F : MvPolynomial σ R) :
    derivative (aeval g F) = ∑ i, aeval g (pderiv i F) * derivative (g i) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i h =>
    simp only [map_mul, aeval_X, derivative_mul, h, pderiv_mul, pderiv_X, Pi.single_apply,
      map_add, add_mul, Finset.sum_add_distrib, Finset.sum_mul, apply_ite (aeval g), map_zero,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    congr 1
    exact Finset.sum_congr rfl fun l _ ↦ by ring

end MvPolynomial
