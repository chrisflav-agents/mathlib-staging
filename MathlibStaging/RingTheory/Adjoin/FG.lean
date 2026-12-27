/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.RingTheory.Adjoin.FG

/-!
-/

@[expose] public section

variable {k S : Type*} [CommSemiring k] [CommSemiring S] [Algebra k S]

/-- Every element of `k[s]` lies in `k[t]` for a finite subset `t ⊆ s`. -/
lemma Algebra.exists_finset_subset_of_mem_adjoin {s : Set S} {x : S}
    (hx : x ∈ Algebra.adjoin k s) : ∃ t : Finset S, ↑t ⊆ s ∧ x ∈ Algebra.adjoin k (t : Set S) := by
  classical
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact ⟨{x}, by simpa using hx, Algebra.subset_adjoin (by simp)⟩
  | algebraMap r => exact ⟨∅, by simp, Subalgebra.algebraMap_mem _ r⟩
  | add x y _ _ hx hy =>
    obtain ⟨t, ht, hxt⟩ := hx
    obtain ⟨t', ht', hyt⟩ := hy
    refine ⟨t ∪ t', by simpa using ⟨ht, ht'⟩, add_mem ?_ ?_⟩
    · exact Algebra.adjoin_mono (by simp) hxt
    · exact Algebra.adjoin_mono (by simp) hyt
  | mul x y _ _ hx hy =>
    obtain ⟨t, ht, hxt⟩ := hx
    obtain ⟨t', ht', hyt⟩ := hy
    refine ⟨t ∪ t', by simpa using ⟨ht, ht'⟩, mul_mem ?_ ?_⟩
    · exact Algebra.adjoin_mono (by simp) hxt
    · exact Algebra.adjoin_mono (by simp) hyt
