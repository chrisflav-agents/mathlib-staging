/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.Nat.Choose.Dvd

/-!
-/

@[expose] public section

open Finset

/-- In a module over a ring of exponential characteristic `p`, the binomial sum along the
antidiagonal of `p` only has its two extreme terms. -/
lemma ExpChar.sum_antidiagonal_choose_nsmul {A M : Type*} [Semiring A] [AddCommMonoid M]
    [Module A M] (p : ℕ) [ExpChar A p] (f : ℕ → ℕ → M) :
    ∑ ij ∈ antidiagonal p, p.choose ij.1 • f ij.1 ij.2 = f 0 p + f p 0 := by
  rcases ‹ExpChar A p› with _ | ⟨hp⟩
  · simp [Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.one_le).symm⟩
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Finset.sum_range_succ',
    Finset.sum_eq_zero, zero_add]
  · simp
  intro i hi
  have hi : i + 1 < q + 1 := by simpa using hi
  rw [← Nat.cast_smul_eq_nsmul A, (CharP.cast_eq_zero_iff A (q + 1) _).mpr
    (Nat.Prime.dvd_choose_self hp (Nat.succ_ne_zero i) hi), zero_smul]

namespace Derivation

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (D : Derivation R A A)

/-- **The Leibniz rule for iterated derivations.** -/
lemma iterate_map_mul (n : ℕ) (a b : A) :
    (⇑D)^[n] (a * b) =
      ∑ ij ∈ antidiagonal n, n.choose ij.1 • ((⇑D)^[ij.1] a * (⇑D)^[ij.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_antidiagonal_choose_succ_nsmul
      (fun i j ↦ (⇑D)^[i] a * (⇑D)^[j] b), Function.iterate_succ_apply', ih, map_sum, add_comm]
    simp only [map_nsmul, leibniz, smul_eq_mul, Function.iterate_succ_apply', smul_add,
      Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    rw [Nat.choose_symm_of_eq_add (mem_antidiagonal.mp hij).symm, mul_comm]

lemma iterate_smul (c : R) (n : ℕ) (a : A) : (⇑(c • D))^[n] a = c ^ n • (⇑D)^[n] a := by
  induction n generalizing a with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', smul_apply,
      map_smul, smul_smul, pow_succ']

variable (p : ℕ) [ExpChar A p]

/-- In exponential characteristic `p`, the `p`-th iterate `D^p` of a derivation `D` is a
derivation. -/
noncomputable def iterateExpChar : Derivation R A A where
  toLinearMap := (D : Module.End R A) ^ p
  map_one_eq_zero' := by
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel (expChar_pos A p)).symm⟩
    rw [pow_apply_eq_iterate, hq, Function.iterate_succ_apply, coeFn_coe, map_one_eq_zero,
      iterate_map_zero]
  leibniz' a b := by
    rw [pow_apply_eq_iterate, pow_apply_eq_iterate, pow_apply_eq_iterate, coeFn_coe,
      iterate_map_mul,
      ExpChar.sum_antidiagonal_choose_nsmul (A := A) p (fun i j ↦ (⇑D)^[i] a * (⇑D)^[j] b)]
    simp [smul_eq_mul, mul_comm]

lemma iterateExpChar_apply (a : A) : D.iterateExpChar p a = (⇑D)^[p] a :=
  pow_apply_eq_iterate (D : Module.End R A) p a

lemma iterateExpChar_smul (c : R) : (c • D).iterateExpChar p = c ^ p • D.iterateExpChar p := by
  ext a
  rw [iterateExpChar_apply, iterate_smul, smul_apply, iterateExpChar_apply]

/-- **The `p`-th power is additive on commuting derivations.** -/
lemma iterateExpChar_add {D E : Derivation R A A} (h : ⁅D, E⁆ = 0) :
    (D + E).iterateExpChar p = D.iterateExpChar p + E.iterateExpChar p := by
  have hc : Commute (D : Module.End R A) (E : Module.End R A) := by
    rw [commute_iff_lie_eq, ← commutator_coe_linear_map, h, coe_zero_linearMap]
  have key (a : A) : (((D + E : Derivation R A A) : Module.End R A) ^ p) a =
      ((D : Module.End R A) ^ p) a + ((E : Module.End R A) ^ p) a := by
    rw [coe_add_linearMap, hc.add_pow', LinearMap.sum_apply]
    simp only [LinearMap.smul_apply]
    rw [ExpChar.sum_antidiagonal_choose_nsmul (A := A) p
      (fun i j ↦ ((D : Module.End R A) ^ i * (E : Module.End R A) ^ j) a)]
    simp [add_comm]
  ext a
  exact key a

end Derivation
