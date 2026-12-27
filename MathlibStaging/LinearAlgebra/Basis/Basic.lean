/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.LinearAlgebra.Basis.Basic

/-!
-/

@[expose] public section

/-- A semilinear self-map fixing a basis and a vector fixes the coordinates of the vector. -/
lemma Module.Basis.map_repr_eq_of_semilinear {R M I : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Finite I] (e : Module.Basis I R M) {σ : R →+* R} (T : M →ₛₗ[σ] M)
    (he : ∀ i, T (e i) = e i) {v : M} (hv : T v = v) (i : I) : σ (e.repr v i) = e.repr v i := by
  have := Fintype.ofFinite I
  have h : T v = ∑ j, σ (e.repr v j) • e j := by
    conv_lhs => rw [← e.sum_repr v]
    simp only [map_sum, LinearMap.map_smulₛₗ, he]
  have := congrArg (fun w ↦ e.repr w i) (h.symm.trans hv)
  simpa only [e.repr_sum_self] using this
