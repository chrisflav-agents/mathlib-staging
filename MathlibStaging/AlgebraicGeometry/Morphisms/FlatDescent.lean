/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty

namespace AlgebraicGeometry

universe u

/-- A morphism is separated if and only if its diagonal is universally closed: the diagonal is
always an immersion, and an immersion with closed range is a closed immersion. -/
lemma isSeparated_eq_diagonal_universallyClosed :
    isSeparated = MorphismProperty.diagonal universallyClosed := by
  ext X Y f
  refine ⟨fun _ ↦ (inferInstance : UniversallyClosed (pullback.diagonal f)), fun h ↦ ?_⟩
  have : UniversallyClosed (pullback.diagonal f) := h
  exact ⟨IsClosedImmersion.of_isPreimmersion _ (pullback.diagonal f).isClosedMap.isClosed_range⟩

/-- **Separatedness satisfies fpqc descent.** -/
instance descendsAlong_isSeparated_surjective_inf_flat_inf_quasicompact :
    DescendsAlong isSeparated (surjective ⊓ flat ⊓ quasiCompact) := by
  rw [isSeparated_eq_diagonal_universallyClosed]
  infer_instance

end AlgebraicGeometry
