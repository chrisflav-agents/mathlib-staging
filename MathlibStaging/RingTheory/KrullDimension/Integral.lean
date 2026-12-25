/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# Krull dimension of integral extensions

## Main results

* `ringKrullDim_le_of_isIntegral`: if `S` is integral over `R`, then `dim S ≤ dim R`
  (incomparability).
* `ringKrullDim_eq_of_isIntegral`: if moreover `R → S` is injective, then `dim S = dim R`
  (lying over and going up).
-/

@[expose] public section

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]

/-- The Krull dimension of an integral extension is at most the Krull dimension of the base. -/
theorem ringKrullDim_le_of_isIntegral : ringKrullDim S ≤ ringKrullDim R :=
  Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
    fun _ _ h ↦ Ideal.IsIntegral.under_lt_under (R := R) h

/-- Every chain of primes of `R` lifts to a chain of primes of an integral extension `S` of `R`
with the same length, if `R → S` is injective. -/
lemma LTSeries.exists_comap_last_eq_of_isIntegral [FaithfulSMul R S]
    (p : LTSeries (PrimeSpectrum R)) :
    ∃ q : LTSeries (PrimeSpectrum S), q.length = p.length ∧
      PrimeSpectrum.comap (algebraMap R S) q.last = p.last := by
  induction p using RelSeries.inductionOn' with
  | singleton x =>
    obtain ⟨Q, -, hQ, hQx⟩ := Ideal.exists_ideal_over_prime_of_isIntegral x.asIdeal (⊥ : Ideal S)
      (by simp [Ideal.under, ← RingHom.ker_eq_comap_bot,
        (RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective R S)])
    exact ⟨RelSeries.singleton _ ⟨Q, hQ⟩, rfl, PrimeSpectrum.ext hQx⟩
  | snoc p x hx ih =>
    obtain ⟨q, hlen, hlast⟩ := ih
    obtain ⟨Q, hQ, hQp, hQx⟩ := Ideal.exists_ideal_over_prime_of_isIntegral x.asIdeal
      q.last.asIdeal ((congrArg PrimeSpectrum.asIdeal hlast).trans_le (show p.last < x from hx).le)
    have hlt : q.last < ⟨Q, hQp⟩ := by
      refine lt_of_le_of_ne hQ fun h ↦ (show p.last < x from hx).ne ?_
      rw [← hlast]
      exact PrimeSpectrum.ext
        ((congrArg (fun P : PrimeSpectrum S ↦ Ideal.under R P.asIdeal) h).trans hQx)
    exact ⟨q.snoc _ hlt, by simp [hlen], by simpa using PrimeSpectrum.ext hQx⟩

/-- The Krull dimension of an integral extension `R ⊆ S` equals the Krull dimension of `R`. -/
theorem ringKrullDim_eq_of_isIntegral [FaithfulSMul R S] : ringKrullDim S = ringKrullDim R := by
  refine le_antisymm (ringKrullDim_le_of_isIntegral R S) (iSup_le fun p ↦ ?_)
  obtain ⟨q, hq, -⟩ := LTSeries.exists_comap_last_eq_of_isIntegral R S p
  exact hq ▸ Order.LTSeries.length_le_krullDim q
