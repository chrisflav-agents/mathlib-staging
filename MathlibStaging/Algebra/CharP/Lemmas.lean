/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Data.Nat.Choose.Sum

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
