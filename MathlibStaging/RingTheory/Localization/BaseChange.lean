/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
-/

@[expose] public section

open TensorProduct

/-- If `K` is the fraction field of a domain `A` over a field `k` and `A ⊗[k] L` is a domain,
then so is `K ⊗[k] L`: every element of `K ⊗[k] L` is `(a ⊗ 1)⁻¹ t` for some `t ∈ A ⊗[k] L`. -/
theorem isDomain_tensorProduct_of_isFractionRing {k A K L : Type*} [Field k] [CommRing A]
    [IsDomain A] [Field K] [Field L] [Algebra k A] [Algebra k K] [Algebra k L] [Algebra A K]
    [IsScalarTower k A K] [IsFractionRing A K] [IsDomain (A ⊗[k] L)] : IsDomain (K ⊗[k] L) := by
  let ι : A ⊗[k] L →ₐ[k] K ⊗[k] L :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A K) (AlgHom.id k L)
  have hι : Function.Injective ι :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := L)
      (IsScalarTower.toAlgHom k A K).toLinearMap (IsFractionRing.injective A K)
  have hunit (a : A) (ha : a ≠ 0) : IsUnit (algebraMap A K a ⊗ₜ[k] (1 : L)) :=
    (IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr ha)).map
      (Algebra.TensorProduct.includeLeft (R := k) (S := k) (B := L))
  have hden (z : K ⊗[k] L) : ∃ a : A, a ≠ 0 ∧ ∃ t, ι t = (algebraMap A K a ⊗ₜ[k] 1) * z := by
    induction z using TensorProduct.inductionOn with
    | tmul c l =>
      obtain ⟨⟨x, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors A) c
      refine ⟨s, nonZeroDivisors.ne_zero s.property, x ⊗ₜ l, ?_⟩
      simp only [ι, Algebra.TensorProduct.map_tmul, IsScalarTower.coe_toAlgHom', AlgHom.coe_id,
        id_eq, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [mul_comm, hs]
    | add z w hz hw =>
      obtain ⟨a, ha, t, ht⟩ := hz
      obtain ⟨b, hb, t', ht'⟩ := hw
      refine ⟨a * b, mul_ne_zero ha hb, (b ⊗ₜ 1) * t + (a ⊗ₜ 1) * t', ?_⟩
      simp only [map_add, map_mul, ht, ht', ι, Algebra.TensorProduct.map_tmul,
        IsScalarTower.coe_toAlgHom', AlgHom.coe_id, id_eq, map_mul]
      rw [show (algebraMap A K a * algebraMap A K b) ⊗ₜ[k] (1 : L) =
          (algebraMap A K a ⊗ₜ[k] 1) * (algebraMap A K b ⊗ₜ[k] 1) by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]]
      ring
  have : Nontrivial (K ⊗[k] L) := by
    refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
    exact zero_ne_one (hι (by rw [map_zero, map_one, h]))
  have : NoZeroDivisors (K ⊗[k] L) := by
    refine ⟨fun {z w} hzw ↦ ?_⟩
    obtain ⟨a, ha, t, ht⟩ := hden z
    obtain ⟨b, hb, t', ht'⟩ := hden w
    have : ι (t * t') = 0 := by
      rw [map_mul, ht, ht', mul_mul_mul_comm, hzw, mul_zero]
    rcases mul_eq_zero.mp (hι (this.trans (map_zero ι).symm)) with h | h
    · left
      rw [h, map_zero, eq_comm, (hunit a ha).mul_right_eq_zero] at ht
      exact ht
    · right
      rw [h, map_zero, eq_comm, (hunit b hb).mul_right_eq_zero] at ht'
      exact ht'
  exact NoZeroDivisors.to_isDomain _
