/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Basic opens containing finitely many points

By prime avoidance, a finite set of points of `Spec R` contained in an open `U` is contained in a
basic open contained in `U`.
-/

@[expose] public section

namespace PrimeSpectrum

variable {R : Type*} [CommRing R]

/-- **Prime avoidance, geometric form.** A finite set `s` of points of `Spec R` contained in an
open `U` lies in a basic open `D(f) ≤ U`. -/
theorem exists_subset_basicOpen_le {s : Set (PrimeSpectrum R)} (hs : s.Finite)
    {U : TopologicalSpace.Opens (PrimeSpectrum R)} (hsU : s ⊆ U) :
    ∃ f : R, s ⊆ basicOpen f ∧ basicOpen f ≤ U := by
  obtain rfl | ⟨q, -⟩ := s.eq_empty_or_nonempty
  · exact ⟨0, Set.empty_subset _, by simp [basicOpen_zero]⟩
  have hI : ¬ ((vanishingIdeal (U : Set (PrimeSpectrum R))ᶜ : Set R) ⊆
      ⋃ p ∈ s, (p.asIdeal : Set R)) := by
    rw [Ideal.subset_union_prime_finite hs q q fun p _ _ _ ↦ p.isPrime]
    rintro ⟨p, hp, hIp⟩
    have h : p ∈ zeroLocus (vanishingIdeal (U : Set (PrimeSpectrum R))ᶜ : Set R) := hIp
    rw [zeroLocus_vanishingIdeal_eq_closure, U.isOpen.isClosed_compl.closure_eq] at h
    exact h (hsU hp)
  obtain ⟨f, hfI, hf⟩ := Set.not_subset.1 hI
  refine ⟨f, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · simp only [Set.mem_iUnion, SetLike.mem_coe, not_exists] at hf
    exact hf p hp
  · by_contra h
    exact hp ((mem_vanishingIdeal _ f).1 hfI p h)

end PrimeSpectrum
