/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.Topology.Irreducible

/-!
# Irreducible sets: preimages in subspaces
-/

@[expose] public section

open Set Topology

variable {X : Type*} [TopologicalSpace X]

/-- The preimage of an irreducible subset `V ⊆ Z` in the subspace `Z` is irreducible. -/
lemma IsIrreducible.preimage_val {Z V : Set X} (hV : IsIrreducible V) (hVZ : V ⊆ Z) :
    IsIrreducible ((↑) ⁻¹' V : Set Z) := by
  refine ⟨?_, fun u v hu hv ⟨x, hxV, hxu⟩ ⟨y, hyV, hyv⟩ ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hV.nonempty
    exact ⟨⟨x, hVZ hx⟩, hx⟩
  obtain ⟨u', hu', rfl⟩ := isOpen_induced_iff.mp hu
  obtain ⟨v', hv', rfl⟩ := isOpen_induced_iff.mp hv
  obtain ⟨z, hzV, hzu, hzv⟩ := hV.isPreirreducible u' v' hu' hv' ⟨x, hxV, hxu⟩ ⟨y, hyV, hyv⟩
  exact ⟨⟨z, hVZ hzV⟩, hzV, hzu, hzv⟩
