/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import MathlibStaging.RingTheory.KrullDimension.Integral
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import MathlibStaging.RingTheory.IntegralClosure.Algebra.Basic

/-!
# Krull dimension of finitely generated algebras over a field

## Main results

* `Algebra.FiniteType.ringKrullDim_eq_of_injective_of_isIntegral`: if `k[X₁, …, Xₛ] → A` is
  injective and integral, then `dim A = s`. By Noether normalisation such a map exists for every
  nontrivial finitely generated `k`-algebra `A`.
* `Algebra.FiniteType.finiteRingKrullDim`: finitely generated algebras over a field have finite
  Krull dimension.
* `Algebra.FiniteType.ringKrullDim_eq_trdeg`: the Krull dimension of a finitely generated domain
  over a field is its transcendence degree.
* `Algebra.FiniteType.ringKrullDim_tensorProduct`: `dim (A ⊗[k] B) = dim A + dim B` for nontrivial
  finitely generated algebras over a field.
-/

@[expose] public section

open MvPolynomial TensorProduct

namespace Algebra.FiniteType

universe u v w

section

variable {k : Type u} {A : Type v} [Field k] [CommRing A] [Algebra k A]

/-- If `g : k[X₁, …, Xₛ] → A` is injective and integral, then `A` has Krull dimension `s`. -/
lemma ringKrullDim_eq_of_injective_of_isIntegral {s : ℕ} (g : MvPolynomial (Fin s) k →ₐ[k] A)
    (hinj : Function.Injective g) (hint : g.IsIntegral) : ringKrullDim A = s := by
  algebraize [g.toRingHom]
  have : FaithfulSMul (MvPolynomial (Fin s) k) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  rw [ringKrullDim_eq_of_isIntegral (MvPolynomial (Fin s) k) A,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
  simp

variable (k A) [Algebra.FiniteType k A]

include k in
/-- A nontrivial finitely generated algebra over a field has finite Krull dimension. -/
theorem finiteRingKrullDim [Nontrivial A] : FiniteRingKrullDim A := by
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  rw [finiteRingKrullDim_iff_ne_bot_and_top, ringKrullDim_eq_of_injective_of_isIntegral g hinj hint]
  exact ⟨WithBot.coe_ne_bot, fun h ↦ ENat.natCast_ne_top s (WithBot.coe_injective h)⟩

variable {B : Type w} [CommRing B] [Algebra k B] [Algebra.FiniteType k B]

/-- The Krull dimension of the tensor product of two nontrivial finitely generated algebras over a
field is the sum of their Krull dimensions. -/
theorem ringKrullDim_tensorProduct [Nontrivial A] [Nontrivial B] :
    ringKrullDim (A ⊗[k] B) = ringKrullDim A + ringKrullDim B := by
  obtain ⟨s, g, hg, hg'⟩ := exists_integral_inj_algHom_of_fg k A
  obtain ⟨t, h, hh, hh'⟩ := exists_integral_inj_algHom_of_fg k B
  let e : MvPolynomial (Fin (s + t)) k ≃ₐ[k] MvPolynomial (Fin s) k ⊗[k] MvPolynomial (Fin t) k :=
    (MvPolynomial.renameEquiv k finSumFinEquiv.symm).trans
      (MvPolynomial.tensorEquivSum k (Fin s) (Fin t) k).symm
  let G : MvPolynomial (Fin (s + t)) k →ₐ[k] A ⊗[k] B :=
    (Algebra.TensorProduct.map g h).comp e.toAlgHom
  have hG : Function.Injective G :=
    (TensorProduct.map_injective_of_flat_flat g.toLinearMap h.toLinearMap hg hh).comp
      e.injective
  have hG' : (G : MvPolynomial (Fin (s + t)) k →+* A ⊗[k] B).IsIntegral :=
    RingHom.IsIntegral.trans _ _ (RingHom.isIntegral_of_surjective _ e.surjective)
      (Algebra.TensorProduct.isIntegral_map g h hg' hh')
  rw [ringKrullDim_eq_of_injective_of_isIntegral G hG hG',
    ringKrullDim_eq_of_injective_of_isIntegral g hg hg',
    ringKrullDim_eq_of_injective_of_isIntegral h hh hh']
  norm_cast

end

section trdeg

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]

/-- If `g : k[X₁, …, Xₛ] → A` is injective and integral and `A` is a domain, then `A` has
transcendence degree `s` over `k`. -/
lemma trdeg_eq_of_injective_of_isIntegral [IsDomain A] {s : ℕ}
    (g : MvPolynomial (Fin s) k →ₐ[k] A) (hinj : Function.Injective g) (hint : g.IsIntegral) :
    Algebra.trdeg k A = s := by
  algebraize [g.toRingHom]
  have : FaithfulSMul (MvPolynomial (Fin s) k) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : IsScalarTower k (MvPolynomial (Fin s) k) A :=
    .of_algebraMap_eq fun x ↦ (g.commutes x).symm
  rw [← trdeg_add_eq k (MvPolynomial (Fin s) k) (A := A),
    trdeg_eq_zero (R := MvPolynomial (Fin s) k),
    MvPolynomial.trdeg_of_isDomain]
  simp

variable (k A) [Algebra.FiniteType k A]

/-- The Krull dimension of a domain that is finitely generated over a field is its transcendence
degree. -/
theorem ringKrullDim_eq_trdeg [IsDomain A] :
    ringKrullDim A = (Algebra.trdeg k A).toENat := by
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  rw [ringKrullDim_eq_of_injective_of_isIntegral g hinj hint,
    trdeg_eq_of_injective_of_isIntegral g hinj hint]
  simp

end trdeg

end Algebra.FiniteType
