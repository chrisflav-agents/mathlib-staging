/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.Topology.KrullDimension
public import Mathlib.Order.OrderIsoNat

/-!
-/

@[expose] public section

open Set Order TopologicalSpace Topology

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

/-- The Krull dimension of an irreducible closed subset `Z` of `X` is the height of `Z` in the
poset of irreducible closed subsets of `X`. -/
lemma topologicalKrullDim_eq_height (Z : IrreducibleCloseds X) :
    topologicalKrullDim Z = height Z := by
  rw [height_eq_krullDim_Iic, topologicalKrullDim, krullDim_eq_of_orderIso (orderIsoIic Z)]

/-- An irreducible closed subset `Z` of an irreducible closed subset `Z'` of finite dimension
with `dim Z' ≤ dim Z` is equal to `Z'`. -/
lemma eq_of_le_of_topologicalKrullDim_le {Z Z' : IrreducibleCloseds X} (h : Z ≤ Z')
    (hdim : topologicalKrullDim Z' ≤ topologicalKrullDim Z) (hfin : topologicalKrullDim Z ≠ ⊤) :
    Z = Z' := by
  simp only [topologicalKrullDim_eq_height] at hdim hfin
  rw [WithBot.coe_le_coe] at hdim
  refine h.eq_of_not_lt fun hlt ↦ (height_strictMono hlt ?_).not_ge hdim
  exact lt_top_iff_ne_top.mpr fun h ↦ hfin (by rw [h]; rfl)

/-- If `X` has finite Krull dimension, then every ascending chain of irreducible closed subsets of
`X` stabilises. -/
lemma wellFoundedGT_of_topologicalKrullDim_ne_top (h : topologicalKrullDim X ≠ ⊤) :
    WellFoundedGT (IrreducibleCloseds X) := by
  cases isEmpty_or_nonempty (IrreducibleCloseds X)
  · exact Finite.to_wellFoundedGT
  have : FiniteDimensionalOrder (IrreducibleCloseds X) := by
    rw [← not_infiniteDimensionalOrder_iff, ← krullDim_eq_top_iff]
    exact h
  exact FiniteDimensionalOrder.wellFoundedGT _

end TopologicalSpace.IrreducibleCloseds

/-- In an irreducible space of finite dimension, an irreducible closed subset of the same dimension
is everything. -/
lemma IsIrreducible.eq_univ_of_topologicalKrullDim_le [IrreducibleSpace X] {Z : Set X}
    (hZ : IsIrreducible Z) (hZ' : IsClosed Z) (hdim : topologicalKrullDim X ≤ topologicalKrullDim Z)
    (hfin : topologicalKrullDim Z ≠ ⊤) : Z = univ := by
  have hX : topologicalKrullDim (univ : Set X) = topologicalKrullDim X :=
    (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq
  have := IrreducibleCloseds.eq_of_le_of_topologicalKrullDim_le (Z := ⟨Z, hZ, hZ'⟩)
    (Z' := ⟨univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩) (subset_univ Z)
    (hX.trans_le hdim) hfin
  exact congrArg (fun W : IrreducibleCloseds X ↦ (W : Set X)) this

/-- The Krull dimension of a space is the supremum of the Krull dimensions of the members of an
open cover. -/
lemma topologicalKrullDim_eq_iSup_of_iSup_eq_top {ι : Type*} (U : ι → Opens X)
    (hU : iSup U = ⊤) : topologicalKrullDim X = ⨆ i, topologicalKrullDim (U i) := by
  refine le_antisymm (iSup_le fun p ↦ ?_) (iSup_le fun i ↦ topologicalKrullDim_subspace_le X _)
  obtain ⟨x, hx⟩ := p.head.isIrreducible.nonempty
  obtain ⟨i, hi⟩ : ∃ i, x ∈ U i := Opens.mem_iSup.mp (hU ▸ trivial : x ∈ iSup U)
  let e := IrreducibleCloseds.orderIsoOfIsOpenEmbedding _ (U i).isOpenEmbedding'
  have hp (j : Fin (p.length + 1)) : ((↑) ⁻¹' (p j : Set X) : Set (U i)).Nonempty :=
    ⟨⟨x, hi⟩, p.monotone (Fin.zero_le j) hx⟩
  let q : LTSeries (IrreducibleCloseds (U i)) :=
    { length := p.length
      toFun j := e.symm ⟨p j, hp j⟩
      step j := e.symm.strictMono (Subtype.mk_lt_mk.mpr (p.step j)) }
  exact (LTSeries.length_le_krullDim q).trans (le_iSup (fun i ↦ topologicalKrullDim (U i)) i)
