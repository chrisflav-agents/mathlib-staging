/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
-/

@[expose] public section

open TensorProduct

variable {k R K S : Type*} [Field k] [AddCommGroup R] [Module k R] [AddCommGroup K] [Module k K]
  [AddCommGroup S] [Module k S]

namespace LinearMap

/-- Over a field, the kernel of a finite family of linear maps commutes with `- ⊗ S`. -/
lemma mem_range_rTensor_iInf_ker {J : Type*} [Finite J] (f : J → R →ₗ[k] K) (z : R ⊗[k] S)
    (hz : ∀ j, (f j).rTensor S z = 0) :
    z ∈ LinearMap.range ((⨅ j, LinearMap.ker (f j)).subtype.rTensor S) := by
  cases nonempty_fintype J
  classical
  let ψ := LinearMap.pi f
  have hex := Module.Flat.rTensor_exact S (LinearMap.exact_subtype_ker_map ψ)
  rw [LinearMap.ker_pi] at hex
  refine (hex z).mp ?_
  have key (w : R ⊗[k] S) (j : J) :
      TensorProduct.piLeft k S (fun _ : J ↦ K) (ψ.rTensor S w) j = (f j).rTensor S w := by
    induction w using TensorProduct.inductionOn with
    | tmul r s => simp [ψ]
    | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]
  apply (TensorProduct.piLeft k S (fun _ : J ↦ K)).injective
  ext j
  rw [map_zero, Pi.zero_apply, key, hz j]

/-- Over a field, the kernel of a finite family of linear maps commutes with `S ⊗ -`. -/
lemma mem_range_lTensor_iInf_ker {J : Type*} [Finite J] (f : J → R →ₗ[k] K) (z : S ⊗[k] R)
    (hz : ∀ j, (f j).lTensor S z = 0) :
    z ∈ LinearMap.range ((⨅ j, LinearMap.ker (f j)).subtype.lTensor S) := by
  cases nonempty_fintype J
  classical
  let ψ := LinearMap.pi f
  have hex := Module.Flat.lTensor_exact S (LinearMap.exact_subtype_ker_map ψ)
  rw [LinearMap.ker_pi] at hex
  refine (hex z).mp ?_
  have key (w : S ⊗[k] R) (j : J) :
      TensorProduct.piRight k k S (fun _ : J ↦ K) (ψ.lTensor S w) j = (f j).lTensor S w := by
    induction w using TensorProduct.inductionOn with
    | tmul r s => simp [ψ]
    | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]
  apply (TensorProduct.piRight k k S (fun _ : J ↦ K)).injective
  ext j
  rw [map_zero, Pi.zero_apply, key, hz j]

end LinearMap
