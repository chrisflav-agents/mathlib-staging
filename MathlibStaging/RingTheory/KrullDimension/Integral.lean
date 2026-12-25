/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.HasGoingUp
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# Krull dimension of integral extensions

## Main results

* `ringKrullDim_le_of_isIntegral`: if `S` is integral over `R`, then `dim S ≤ dim R`
  (incomparability).
* `ringKrullDim_le_of_hasGoingUp`: if `R → S` is injective and satisfies going up, then
  `dim R ≤ dim S`.
* `ringKrullDim_eq_of_isIntegral`: if `S` is integral over `R` and `R → S` is injective, then
  `dim S = dim R`.
-/

@[expose] public section

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]

/-- The Krull dimension of an integral extension is at most the Krull dimension of the base. -/
theorem ringKrullDim_le_of_isIntegral [Algebra.IsIntegral R S] : ringKrullDim S ≤ ringKrullDim R :=
  Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
    fun _ _ h ↦ Ideal.IsIntegral.under_lt_under (R := R) h

/-- If `R → S` is injective and satisfies going up, then `dim R ≤ dim S`. -/
theorem ringKrullDim_le_of_hasGoingUp [Algebra.HasGoingUp R S] [FaithfulSMul R S] :
    ringKrullDim R ≤ ringKrullDim S := by
  refine iSup_le fun l ↦ ?_
  obtain ⟨q, hq, hql⟩ := Ideal.exists_minimalPrimes_le (J := l.head.asIdeal) bot_le
  obtain ⟨Q, hQ, hQq⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes_of_injective
    (FaithfulSMul.algebraMap_injective R S) q hq
  have : Q.LiesOver q := ⟨hQq.symm⟩
  have := hq.1.1
  obtain ⟨P, -, hP, hPl⟩ := Ideal.exists_ideal_ge_liesOver_of_le (R := R) Q hql
  obtain ⟨L, hL, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
  exact hL ▸ Order.LTSeries.length_le_krullDim L

/-- The Krull dimension of an integral extension `R ⊆ S` equals the Krull dimension of `R`. -/
theorem ringKrullDim_eq_of_isIntegral [Algebra.IsIntegral R S] [FaithfulSMul R S] :
    ringKrullDim S = ringKrullDim R :=
  le_antisymm (ringKrullDim_le_of_isIntegral R S) (ringKrullDim_le_of_hasGoingUp R S)
