/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic

/-!
-/

@[expose] public section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme

universe u

variable {X Y : Scheme.{u}}

open IdealSheafData

/-- The kernel of a morphism from a reduced scheme is a radical ideal sheaf. -/
lemma Hom.radical_ker [IsReduced X] (f : X ⟶ Y) : f.ker.radical = f.ker := by
  refine le_antisymm (le_ofIdeals_iff.mpr fun U s hs ↦ ?_) f.ker.le_radical
  rw [radical_ideal] at hs
  obtain ⟨n, hn⟩ := hs
  have := f.ideal_ker_le U hn
  rw [RingHom.mem_ker, map_pow] at this
  exact RingHom.mem_ker.mpr (IsReduced.eq_zero _ ⟨n, this⟩)

/-- The kernel of a quasi-compact morphism from a reduced scheme is the vanishing ideal of the
closure of its range. -/
lemma Hom.ker_eq_vanishingIdeal [IsReduced X] (f : X ⟶ Y) [QuasiCompact f] :
    f.ker = vanishingIdeal (.closure (Set.range f)) := by
  rw [← f.radical_ker, ← vanishingIdeal_support]
  congr 1
  exact SetLike.coe_injective f.support_ker

end AlgebraicGeometry.Scheme
