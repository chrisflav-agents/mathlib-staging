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

namespace IsFractionRing

/-- Let `K` be the fraction field of a domain `R`. Every element of `K ⊗[k] S` becomes an element
of `R ⊗[k] S` after multiplication by a nonzero element of `R`. -/
lemma exists_mul_tmul_one_eq_map {k R K S : Type*} [Field k] [CommRing R] [Algebra k R]
    [Field K] [Algebra k K] [Algebra R K] [IsScalarTower k R K] [IsFractionRing R K] [CommRing S]
    [Algebra k S] (w : K ⊗[k] S) :
    ∃ d ∈ nonZeroDivisors R, ∃ z : R ⊗[k] S, (algebraMap R K d ⊗ₜ[k] (1 : S)) * w =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom k R K) (AlgHom.id k S) z := by
  induction w using TensorProduct.inductionOn with
  | tmul a s =>
    obtain ⟨⟨r, d⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) a
    refine ⟨d, d.property, r ⊗ₜ s, ?_⟩
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, IsLocalization.mul_mk'_eq_mk'_of_mul,
      IsLocalization.mk'_mul_cancel_left]
    rfl
  | add a b ha hb =>
    obtain ⟨d₁, hd₁, z₁, h₁⟩ := ha
    obtain ⟨d₂, hd₂, z₂, h₂⟩ := hb
    refine ⟨d₁ * d₂, mul_mem hd₁ hd₂, (d₂ ⊗ₜ 1) * z₁ + (d₁ ⊗ₜ 1) * z₂, ?_⟩
    have hmap (d : R) : Algebra.TensorProduct.map (IsScalarTower.toAlgHom k R K) (AlgHom.id k S)
        (d ⊗ₜ 1) = algebraMap R K d ⊗ₜ[k] (1 : S) := rfl
    simp only [map_add, map_mul, hmap]
    rw [← h₁, ← h₂,
      show (algebraMap R K d₁ * algebraMap R K d₂) ⊗ₜ[k] (1 : S) =
        (algebraMap R K d₁ ⊗ₜ 1) * (algebraMap R K d₂ ⊗ₜ 1) by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]]
    ring

/-- Let `K` be the fraction field of a domain `R`. A ring homomorphism out of `K ⊗[k] S` is
injective if it is injective on `R ⊗[k] S`. -/
lemma injective_of_injective_comp_tensorProductMap {k R K S T : Type*} [Field k] [CommRing R]
    [IsDomain R] [Algebra k R] [Field K] [Algebra k K] [Algebra R K] [IsScalarTower k R K]
    [IsFractionRing R K]
    [CommRing S] [Algebra k S] [Semiring T] (θ : K ⊗[k] S →+* T)
    (hθ : Function.Injective fun z : R ⊗[k] S ↦
      θ (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k R K) (AlgHom.id k S) z)) :
    Function.Injective θ := by
  refine (injective_iff_map_eq_zero θ).mpr fun w hw ↦ ?_
  obtain ⟨d, hd, z, hz⟩ := exists_mul_tmul_one_eq_map (k := k) (R := R) (S := S) w
  have hunit : IsUnit (algebraMap R K d ⊗ₜ[k] (1 : S)) := by
    have hd' : algebraMap R K d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd
    refine IsUnit.of_mul_eq_one ((algebraMap R K d)⁻¹ ⊗ₜ 1) ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_inv_cancel₀ hd', one_mul]
    rfl
  have : z = 0 := hθ (by
    simp only [map_zero]
    rw [← hz, map_mul, hw, mul_zero])
  rw [this, map_zero] at hz
  exact (hunit.mul_right_eq_zero).mp hz

end IsFractionRing
