/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
-/

@[expose] public section

/-- A homogeneous polynomial of positive degree, evaluated at elements of an ideal, lies in the
ideal. -/
lemma MvPolynomial.IsHomogeneous.aeval_mem_ideal {σ R A : Type*} [CommRing R]
    [CommRing A] [Algebra R A] {Q : MvPolynomial σ R} {e : ℕ} (hQ : Q.IsHomogeneous e)
    (he : e ≠ 0) {y : σ → A} {I : Ideal A} (hy : ∀ i, y i ∈ I) : MvPolynomial.aeval y Q ∈ I := by
  classical
  have hQ' : Q ∈ Ideal.span (MvPolynomial.X '' Set.univ : Set (MvPolynomial σ R)) := by
    refine MvPolynomial.mem_ideal_span_X_image.mpr fun m hm ↦ ?_
    by_contra! h
    have hm0 : m = 0 := Finsupp.ext fun i ↦ h i trivial
    have := hQ (MvPolynomial.mem_support_iff.mp hm)
    rw [hm0] at this
    simp only [map_zero] at this
    exact he this.symm
  have := Ideal.mem_map_of_mem (MvPolynomial.aeval y : MvPolynomial σ R →ₐ[R] A).toRingHom hQ'
  rw [Ideal.map_span, ← Set.image_comp] at this
  refine Ideal.span_le.mpr ?_ this
  rintro _ ⟨i, -, rfl⟩
  simpa using hy i
