/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import MathlibStaging.Topology.Irreducible
public import Mathlib.Topology.Sets.Closeds

/-!
# Irreducible closed subsets of an irreducible closed subset
-/

@[expose] public section

open Set Topology

variable {X : Type*} [TopologicalSpace X]

namespace TopologicalSpace.IrreducibleCloseds

/-- The irreducible closed subsets of an irreducible closed subset `Z` of `X` are the irreducible
closed subsets of `X` contained in `Z`. -/
def orderIsoIic (Z : IrreducibleCloseds X) : IrreducibleCloseds Z ≃o Set.Iic Z where
  toFun W := ⟨⟨(↑) '' (W : Set Z), W.isIrreducible.image _ continuous_subtypeVal.continuousOn,
    Z.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ W.isClosed⟩,
    fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.property⟩
  invFun V := ⟨(↑) ⁻¹' (V.val : Set X), V.val.isIrreducible.preimage_val V.property,
    V.val.isClosed.preimage continuous_subtypeVal⟩
  left_inv W := IrreducibleCloseds.ext (preimage_image_eq _ Subtype.val_injective)
  right_inv V := Subtype.ext <| IrreducibleCloseds.ext <|
    image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact V.property)
  map_rel_iff' := image_subset_image_iff Subtype.val_injective

end TopologicalSpace.IrreducibleCloseds
