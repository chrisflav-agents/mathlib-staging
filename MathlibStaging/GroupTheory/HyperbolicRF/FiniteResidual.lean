/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.GroupTheory.SpecificGroups.VirtuallyCyclic
public import Mathlib.GroupTheory.Finiteness

/-!
# The finite residual of a group

The *finite residual* `Group.finiteResidual G` of a group `G` is the intersection of all finite
index subgroups of `G`. It is a normal subgroup, it is trivial if and only if `G` is residually
finite, and every homomorphism maps it into the finite residual of the target.

We also record some elementary facts used in the Kapovich–Wise reduction for hyperbolic groups
(see `MathlibStaging.GroupTheory.HyperbolicRF.KapovichWise`):

* a residually finite group that is not virtually cyclic has a proper subgroup of finite index
  (`Group.exists_finiteIndex_ne_top_of_residuallyFinite`);
* a group with a residually finite subgroup of finite index is residually finite
  (`Group.residuallyFinite_of_finiteIndex`), so virtually cyclic groups are residually finite
  (`IsVirtuallyCyclic.residuallyFinite`);
* virtually cyclic groups are finitely generated (`IsVirtuallyCyclic.isMulFG`).

## Main definitions

* `Group.finiteResidual G`: the intersection of all finite index subgroups of `G`.
-/

@[expose] public section

namespace Group

variable (G : Type*) [Group G] {G' : Type*} [Group G']

/-- The *finite residual* of a group: the intersection of all its finite index normal subgroups.
By `Group.mem_finiteResidual_iff` it is also the intersection of all finite index subgroups. -/
def finiteResidual : Subgroup G :=
  ⨅ H : FiniteIndexNormalSubgroup G, H.toSubgroup

variable {G}

theorem mem_finiteResidual_iff {g : G} :
    g ∈ finiteResidual G ↔ ∀ (H : Subgroup G) [H.FiniteIndex], g ∈ H := by
  simp only [finiteResidual, Subgroup.mem_iInf, FiniteIndexNormalSubgroup.mem_toSubgroup_iff]
  exact ⟨fun hg H _ ↦ H.normalCore_le (hg (.ofSubgroup H.normalCore)), fun hg H ↦ hg H.toSubgroup⟩

theorem finiteResidual_le (H : Subgroup G) [H.FiniteIndex] : finiteResidual G ≤ H :=
  fun _ hg ↦ mem_finiteResidual_iff.mp hg H

instance finiteResidual_normal : (finiteResidual G).Normal where
  conj_mem g hg x := by
    rw [mem_finiteResidual_iff] at hg ⊢
    intro H _
    have : (H.comap (MulAut.conj x).toMonoidHom).FiniteIndex := inferInstance
    have := hg (H.comap (MulAut.conj x).toMonoidHom)
    simpa using this

theorem residuallyFinite_iff_finiteResidual_eq_bot :
    ResiduallyFinite G ↔ finiteResidual G = ⊥ :=
  residuallyFinite_def

theorem finiteResidual_eq_bot [ResiduallyFinite G] : finiteResidual G = ⊥ :=
  residuallyFinite_iff_finiteResidual_eq_bot.mp ‹_›

/-- A homomorphism maps the finite residual into the finite residual of the target. -/
theorem map_finiteResidual_le (f : G →* G') : (finiteResidual G).map f ≤ finiteResidual G' := by
  rintro _ ⟨g, hg, rfl⟩
  rw [SetLike.mem_coe, mem_finiteResidual_iff] at hg
  rw [mem_finiteResidual_iff]
  intro H _
  exact hg (H.comap f)

theorem map_mem_finiteResidual (f : G →* G') {g : G} (hg : g ∈ finiteResidual G) :
    f g ∈ finiteResidual G' :=
  map_finiteResidual_le f ⟨g, hg, rfl⟩

/-- A group with an injective homomorphism to a residually finite group is residually finite. -/
theorem residuallyFinite_of_injective [ResiduallyFinite G'] (f : G →* G')
    (hf : Function.Injective f) : ResiduallyFinite G := by
  rw [residuallyFinite_iff_finiteResidual_eq_bot, eq_bot_iff]
  intro g hg
  have := map_mem_finiteResidual f hg
  rw [finiteResidual_eq_bot, Subgroup.mem_bot, ← map_one f] at this
  exact hf this

/-- If a surjective homomorphism maps the finite residual onto the target, then the target has
no proper subgroup of finite index. -/
theorem eq_top_of_map_finiteResidual_eq_top {f : G →* G'} (hf : (finiteResidual G).map f = ⊤)
    (H : Subgroup G') [H.FiniteIndex] : H = ⊤ := by
  rw [eq_top_iff, ← hf, Subgroup.map_le_iff_le_comap]
  exact finiteResidual_le _

/-- An infinite residually finite group has a proper subgroup of finite index. -/
theorem exists_finiteIndex_ne_top_of_infinite [ResiduallyFinite G] [Infinite G] :
    ∃ H : Subgroup G, H.FiniteIndex ∧ H ≠ ⊤ := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨H, hH, hgH⟩ := residuallyFinite_iff_exists_finiteIndex.mp ‹_› g hg
  exact ⟨H, hH, fun h ↦ hgH (h ▸ Subgroup.mem_top g)⟩

/-- A residually finite group that is not virtually cyclic has a proper subgroup of finite
index. -/
theorem exists_finiteIndex_ne_top_of_residuallyFinite [ResiduallyFinite G]
    (hG : ¬ IsVirtuallyCyclic G) : ∃ H : Subgroup G, H.FiniteIndex ∧ H ≠ ⊤ := by
  have : Infinite G := by
    rw [← not_finite_iff_infinite]
    intro h
    exact hG inferInstance
  exact exists_finiteIndex_ne_top_of_infinite

/-- A group with a residually finite subgroup of finite index is residually finite. -/
theorem residuallyFinite_of_finiteIndex (H : Subgroup G) [H.FiniteIndex] [ResiduallyFinite H] :
    ResiduallyFinite G := by
  rw [residuallyFinite_iff_exists_finiteIndex]
  intro g hg
  by_cases hgH : g ∈ H
  · obtain ⟨K, hK, hgK⟩ :=
      residuallyFinite_iff_exists_finiteIndex.mp ‹ResiduallyFinite H› ⟨g, hgH⟩
        (by simpa [Subgroup.mk_eq_one] using hg)
    refine ⟨K.map H.subtype, ?_, ?_⟩
    · have : (K.map H.subtype).index = K.index * H.index := Subgroup.index_map_subtype K
      exact ⟨by rw [this]; exact mul_ne_zero hK.index_ne_zero Subgroup.FiniteIndex.index_ne_zero⟩
    · rintro ⟨k, hk, hkg⟩
      exact hgK (by rwa [show k = ⟨g, hgH⟩ from Subtype.ext hkg] at hk)
  · exact ⟨H, inferInstance, hgH⟩

end Group

open Group

/-- The additive group of integers is residually finite: `n ≠ 0` survives in `ZMod (2 * |n|)`. -/
theorem Int.residuallyFinite_multiplicative : ResiduallyFinite (Multiplicative ℤ) := by
  refine residuallyFinite_of_forall_exists_finite_monoidHom.{0} fun g hg ↦ ?_
  set n : ℤ := g.toAdd
  have hn : n ≠ 0 := by simpa [n] using hg
  have hpos : 0 < (2 * n.natAbs) := by have := Int.natAbs_pos.mpr hn; omega
  have : NeZero (2 * n.natAbs) := ⟨hpos.ne'⟩
  refine ⟨Multiplicative (ZMod (2 * n.natAbs)), inferInstance, inferInstance,
    (Int.castAddHom (ZMod (2 * n.natAbs))).toMultiplicative, ?_⟩
  intro h
  have h' : ((n : ℤ) : ZMod (2 * n.natAbs)) = 0 := by
    simpa [n] using congrArg Multiplicative.toAdd h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
  have := Int.natAbs_le_of_dvd_ne_zero h' hn
  rw [Int.natAbs_natCast] at this
  omega

/-- Cyclic groups are residually finite. -/
theorem IsCyclic.residuallyFinite (G : Type*) [Group G] [h : IsCyclic G] : ResiduallyFinite G := by
  let e := zmodCyclicMulEquiv h
  suffices ResiduallyFinite (Multiplicative (ZMod (Nat.card G))) from
    residuallyFinite_of_injective e.symm.toMonoidHom e.symm.injective
  rcases Nat.card G with _ | n
  · exact Int.residuallyFinite_multiplicative
  · infer_instance

/-- Virtually cyclic groups are residually finite. -/
theorem IsVirtuallyCyclic.residuallyFinite (G : Type*) [Group G] [IsVirtuallyCyclic G] :
    ResiduallyFinite G := by
  obtain ⟨H, hH, hfi, -⟩ := IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex_and_normal (G := G)
  have := IsCyclic.residuallyFinite H
  exact residuallyFinite_of_finiteIndex H

/-- A group with a finitely generated subgroup of finite index is finitely generated. -/
theorem IsMulFG.of_finiteIndex {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex]
    [IsMulFG H] : IsMulFG G := by
  obtain ⟨S, hS⟩ := exists_finite_of_isMulFG (G := H)
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  rw [isMulFG_iff_finite]
  refine ⟨H.subtype '' S ∪ Set.range (fun q : G ⧸ H ↦ q.out), (hS.1.image _).union
    (Set.finite_range _), eq_top_iff.mpr fun g _ ↦ ?_⟩
  set q : G ⧸ H := (g : G ⧸ H)
  have hq : q.out⁻¹ * g ∈ H := by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g
    rw [hh, mul_inv_rev, inv_mul_cancel_right]
    exact inv_mem h.property
  have hmem : ((⟨_, hq⟩ : H) : G) ∈
      Subgroup.closure (H.subtype '' S ∪ Set.range fun q : G ⧸ H ↦ q.out) := by
    have : (⟨_, hq⟩ : H) ∈ Subgroup.closure S := hS.2 ▸ Subgroup.mem_top _
    have := Subgroup.mem_map_of_mem H.subtype this
    rw [Subgroup.map_closure] at this
    exact Subgroup.closure_mono Set.subset_union_left this
  have hout : q.out ∈ Subgroup.closure (H.subtype '' S ∪ Set.range fun q : G ⧸ H ↦ q.out) :=
    Subgroup.subset_closure (Set.mem_union_right _ ⟨q, rfl⟩)
  simpa using mul_mem hout hmem

/-- Virtually cyclic groups are finitely generated. -/
instance IsVirtuallyCyclic.isMulFG (G : Type*) [Group G] [IsVirtuallyCyclic G] : IsMulFG G := by
  obtain ⟨H, hH, hfi, -⟩ := IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex_and_normal (G := G)
  have : IsMulFG H := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := H)
    rw [isMulFG_iff]
    refine ⟨{g}, eq_top_iff.mpr fun x _ ↦ ?_⟩
    obtain ⟨n, rfl⟩ := hg x
    simpa using zpow_mem (Subgroup.subset_closure (Set.mem_singleton_self g)) n
  exact IsMulFG.of_finiteIndex H
