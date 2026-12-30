/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.FieldTheory.Separable

/-!
-/

@[expose] public section

open Polynomial

/-- A simple root of a polynomial is separable. -/
theorem IsSeparable.of_aeval_derivative_ne_zero {F K : Type*} [Field F] [Field K] [Algebra F K]
    {x : K} {p : F[X]} (hp : aeval x p = 0) (hp' : aeval x (derivative p) ≠ 0) :
    IsSeparable F x := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp'
  have hx : _root_.IsIntegral F x := IsAlgebraic.isIntegral ⟨p, hp0, hp⟩
  obtain ⟨q, rfl⟩ := minpoly.dvd F x hp
  rw [derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero] at hp'
  exact (separable_iff_derivative_ne_zero (minpoly.irreducible hx)).mpr fun h ↦
    hp' (by rw [h, map_zero, zero_mul])
