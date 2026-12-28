/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.RingTheory.Spectrum.Prime.Topology
public import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Basic opens of affine opens containing finitely many points

A finite set of points of an affine open `U`, contained in an open `V ≤ U`, lies in a basic open
`X.basicOpen f ≤ V` of `U` (prime avoidance).
-/

@[expose] public section

namespace AlgebraicGeometry

universe u

variable {X : Scheme.{u}} {U : X.Opens}

/-- **Prime avoidance in an affine open.** A finite set `s` of points contained in an open `V`
of an affine open `U` lies in a basic open `X.basicOpen f ≤ V` of `U`. -/
theorem IsAffineOpen.exists_subset_basicOpen_le (hU : IsAffineOpen U) {s : Set X}
    (hs : s.Finite) {V : X.Opens} (hsV : s ⊆ V) (hVU : V ≤ U) :
    ∃ f : Γ(X, U), s ⊆ X.basicOpen f ∧ X.basicOpen f ≤ V := by
  obtain ⟨f, hf, hfV⟩ := PrimeSpectrum.exists_subset_basicOpen_le
    (hs.preimage hU.fromSpec.isOpenEmbedding.injective.injOn)
    (U := hU.fromSpec ⁻¹ᵁ V) fun y hy ↦ hsV hy
  refine ⟨f, fun x hx ↦ ?_, ?_⟩
  · obtain ⟨y, rfl⟩ : x ∈ Set.range hU.fromSpec := by
      rw [hU.range_fromSpec]
      exact hVU (hsV hx)
    rw [← hU.fromSpec_image_basicOpen]
    exact ⟨y, hf hx, rfl⟩
  · rw [← hU.fromSpec_image_basicOpen]
    rintro _ ⟨y, hy, rfl⟩
    exact hfV hy

end AlgebraicGeometry
