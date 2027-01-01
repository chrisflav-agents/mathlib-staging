/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.GroupTheory.HyperbolicRF.FiniteResidual
public import MathlibStaging.GroupTheory.HyperbolicRF.Hyperbolic
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# The Kapovich–Wise reduction

Gromov's question asks whether every hyperbolic group is residually finite
(`Group.HyperbolicRF`). Kapovich and Wise (*The equivalence of some residual properties of
word-hyperbolic groups*, J. Algebra 223 (2000)) showed that this is equivalent to: every
non-elementary (i.e. not virtually cyclic) hyperbolic group has a proper subgroup of finite index
(`Group.NonelementaryHasProperFiniteIndex`).

We prove this equivalence (`Group.hyperbolicRF_iff`) from two cited theorems, which enter as
explicit hypotheses:

* `Group.FreeProductIntHyperbolic`: the free product `G ∗ ℤ` of a hyperbolic group `G` with `ℤ`
  is hyperbolic (a special case of the fact that free products of hyperbolic groups are
  hyperbolic; Gromov 1987, see e.g. Ghys–de la Harpe, *Sur les groupes hyperboliques d'après
  Mikhael Gromov*, or Bridson–Haefliger III.Γ).
* `Group.OlshanskiiNormalQuotient`: for a hyperbolic group `G` and a normal subgroup `N` that is
  not virtually cyclic, there is a homomorphism `φ` from `G` onto a hyperbolic group that is not
  virtually cyclic with `φ(N) = ⊤`. This is a consequence of Olshanskii's theorem
  (*On residualing homomorphisms and G-subgroups of hyperbolic groups*, IJAC 3 (1993), Theorem 2;
  in the form stated by Caprace, arXiv:1709.05949, §5): for non-elementary `G` and `H` with
  `E_G(G) = E_G(H) = 1` such a quotient with `φ(H) = ⊤` exists. See
  `blueprint/residual-finiteness.md` for the derivation of the normal-subgroup form (pass to
  `G / E_G(G)`, and use that `E_G(N)` is a finite normal subgroup when `N` is normal).

The proof: if `G` is hyperbolic and `1 ≠ k` lies in the finite residual of `G`, then the finite
residual `R` of `G' = G ∗ ℤ` contains the conjugates `tⁿ k t⁻ⁿ` of `k` by the generator `t` of
`ℤ`. These have disjoint supports in the wreath product `(ℤ → G) ⋊ ℤ`
(`Group.wreathHom_conj`), so `R` is not finitely generated, hence not virtually cyclic
(`Group.not_isVirtuallyCyclic_finiteResidual_coprod`; this replaces the case distinction of
Kapovich–Wise between finite and infinite finite residual). Olshanskii's theorem gives a
non-elementary hyperbolic quotient `Q` of `G'` onto which `R` maps, and `Q` has no proper finite
index subgroup.

We also prove two further reformulations:

* `Group.nonelementaryHasProperFiniteIndex_iff_quotients`: given Olshanskii's common quotient
  theorem (`Group.OlshanskiiCommonQuotient`), it suffices to find proper finite index subgroups in
  the non-elementary hyperbolic quotients of one fixed non-elementary hyperbolic group.
* `Group.nonelementaryHasProperFiniteIndex_of_linear`: given Mal'cev's theorem
  (`Group.MalcevTheorem`), it suffices to find one nontrivial finite-dimensional linear
  representation of every non-elementary hyperbolic group.
-/

public section

universe u

namespace Group

open Monoid (Coprod)

/-! ### The statements -/

/-- Gromov's question: every hyperbolic group is residually finite. -/
def HyperbolicRF : Prop :=
  ∀ (G : Type u) [Group G], IsHyperbolic G → ResiduallyFinite G

/-- Every non-elementary (i.e. not virtually cyclic) hyperbolic group has a proper subgroup of
finite index. -/
def NonelementaryHasProperFiniteIndex : Prop :=
  ∀ (G : Type u) [Group G], IsHyperbolic G → ¬ IsVirtuallyCyclic G →
    ∃ H : Subgroup G, H.FiniteIndex ∧ H ≠ ⊤

/-- Cited hypothesis: the free product of a hyperbolic group with `ℤ` is hyperbolic. -/
def FreeProductIntHyperbolic : Prop :=
  ∀ (G : Type u) [Group G], IsHyperbolic G → IsHyperbolic (Coprod G (Multiplicative ℤ))

/-- Cited hypothesis (Olshanskii 1993, Theorem 2, normal-subgroup form): a normal subgroup of a
hyperbolic group that is not virtually cyclic maps onto some non-elementary hyperbolic quotient.
-/
def OlshanskiiNormalQuotient : Prop :=
  ∀ (G : Type u) [Group G], IsHyperbolic G → ∀ N : Subgroup G, N.Normal →
    ¬ IsVirtuallyCyclic N → ∃ (Q : Type u) (_ : Group Q) (φ : G →* Q),
      IsHyperbolic Q ∧ ¬ IsVirtuallyCyclic Q ∧ N.map φ = ⊤

/-- Cited hypothesis (Olshanskii 1993; Caprace, arXiv:1709.05949, §5): any two non-elementary
hyperbolic groups have a common non-elementary hyperbolic quotient. -/
def OlshanskiiCommonQuotient : Prop :=
  ∀ (G₁ G₂ : Type u) [Group G₁] [Group G₂], IsHyperbolic G₁ → ¬ IsVirtuallyCyclic G₁ →
    IsHyperbolic G₂ → ¬ IsVirtuallyCyclic G₂ →
    ∃ (Q : Type u) (_ : Group Q) (φ₁ : G₁ →* Q) (φ₂ : G₂ →* Q),
      IsHyperbolic Q ∧ ¬ IsVirtuallyCyclic Q ∧
      Function.Surjective φ₁ ∧ Function.Surjective φ₂

/-- Cited hypothesis (Mal'cev 1940): finitely generated subgroups of `GL n K` over a field are
residually finite. -/
def MalcevTheorem : Prop :=
  ∀ (K : Type u) [Field K] (n : ℕ) (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)),
    IsMulFG Γ → ResiduallyFinite Γ

/-! ### The wreath product `G ≀ ℤ` and the free product `G ∗ ℤ` -/

variable {G : Type*} [Group G]

variable (G) in
/-- The action of `ℤ` on `ℤ → G` by shifting. -/
@[expose] def shift : Multiplicative ℤ →* MulAut (ℤ → G) where
  toFun m :=
    { toFun f i := f (i - m.toAdd)
      invFun f i := f (i + m.toAdd)
      left_inv f := by ext; simp
      right_inv f := by ext; simp
      map_mul' _ _ := rfl }
  map_one' := by ext; simp
  map_mul' m n := by ext f i; simp [sub_sub]

theorem shift_apply (m : Multiplicative ℤ) (f : ℤ → G) (i : ℤ) :
    shift G m f i = f (i - m.toAdd) := rfl

variable (G) in
/-- The (unrestricted) wreath product `(ℤ → G) ⋊ ℤ`. -/
abbrev Wreath := (ℤ → G) ⋊[shift G] Multiplicative ℤ

variable (G) in
/-- The homomorphism `G ∗ ℤ → (ℤ → G) ⋊ ℤ` sending `g` to `g` in position `0` and the generator
of `ℤ` to the shift. -/
noncomputable def wreathHom : Coprod G (Multiplicative ℤ) →* Wreath G :=
  Coprod.lift (SemidirectProduct.inl.comp (MonoidHom.mulSingle (fun _ : ℤ ↦ G) 0))
    SemidirectProduct.inr

/-- The conjugate `tⁿ g t⁻ⁿ` in `G ∗ ℤ`, where `t` generates `ℤ`. -/
noncomputable def conjByGen (n : ℤ) (g : G) : Coprod G (Multiplicative ℤ) :=
  Coprod.inr (Multiplicative.ofAdd n) * Coprod.inl g * (Coprod.inr (Multiplicative.ofAdd n))⁻¹

theorem wreathHom_conj (n : ℤ) (g : G) :
    wreathHom G (conjByGen n g) = SemidirectProduct.inl (Pi.mulSingle n g) := by
  simp only [conjByGen, wreathHom, map_mul, Coprod.lift_apply_inl,
    Coprod.lift_apply_inr, MonoidHom.coe_comp, Function.comp_apply, MonoidHom.mulSingle_apply,
    ← map_inv, ← SemidirectProduct.inl_aut]
  congr 1
  ext i
  simp only [shift_apply, toAdd_ofAdd, Pi.mulSingle_apply, sub_eq_zero]

/-- The elements of the wreath product with trivial `ℤ`-component that are supported in
`(-∞, N]`. -/
def supportLE (N : ℤ) : Subgroup (Wreath G) where
  carrier := {w | w.right = 1 ∧ ∀ i, N < i → w.left i = 1}
  mul_mem' {a b} ha hb := by
    refine ⟨by simp [ha.1, hb.1], fun i hi ↦ ?_⟩
    simp [SemidirectProduct.mul_left, ha.1, ha.2 i hi, hb.2 i hi]
  one_mem' := ⟨rfl, fun _ _ ↦ rfl⟩
  inv_mem' {a} ha := by
    refine ⟨by simp [ha.1], fun i hi ↦ ?_⟩
    simp [SemidirectProduct.inv_left, ha.1, ha.2 i hi]

theorem supportLE_mono {M N : ℤ} (h : M ≤ N) : supportLE (G := G) M ≤ supportLE N :=
  fun _ hw ↦ ⟨hw.1, fun i hi ↦ hw.2 i (lt_of_le_of_lt h hi)⟩

theorem inl_mulSingle_mem_supportLE {n N : ℤ} (h : n ≤ N) (g : G) :
    (SemidirectProduct.inl (Pi.mulSingle n g) : Wreath G) ∈ supportLE N :=
  ⟨rfl, fun i hi ↦ by simp [show i ≠ n by omega]⟩

/-- The subgroup of the wreath product generated by the elements `g` in position `n ≥ 0` is not
finitely generated (for `g ≠ 1`). -/
theorem not_isMulFG_closure_mulSingle {g : G} (hg : g ≠ 1) :
    ¬ IsMulFG (Subgroup.closure
      (Set.range fun n : ℕ ↦ (SemidirectProduct.inl (Pi.mulSingle (n : ℤ) g) : Wreath G))) := by
  intro h
  set K := Subgroup.closure
    (Set.range fun n : ℕ ↦ (SemidirectProduct.inl (Pi.mulSingle (n : ℤ) g) : Wreath G))
  -- every element of `K` has bounded support
  have hK : ∀ w ∈ K, ∃ N : ℤ, w ∈ supportLE N := by
    intro w hw
    induction hw using Subgroup.closure_induction with
    | mem w hw =>
      obtain ⟨n, rfl⟩ := hw
      exact ⟨n, inl_mulSingle_mem_supportLE le_rfl g⟩
    | one => exact ⟨0, one_mem _⟩
    | mul a b _ _ ha hb =>
      obtain ⟨M, hM⟩ := ha
      obtain ⟨N, hN⟩ := hb
      exact ⟨max M N, mul_mem (supportLE_mono (le_max_left M N) hM)
        (supportLE_mono (le_max_right M N) hN)⟩
    | inv a _ ha =>
      obtain ⟨N, hN⟩ := ha
      exact ⟨N, inv_mem hN⟩
  have hfin : ∀ T : Finset (Wreath G), (T : Set (Wreath G)) ⊆ K →
      ∃ N : ℤ, (T : Set (Wreath G)) ⊆ (supportLE (G := G) N : Set (Wreath G)) := by
    classical
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ ↦ ⟨0, by simp⟩
    | insert a T _ ih =>
      intro hT
      rw [Finset.coe_insert, Set.insert_subset_iff] at hT
      obtain ⟨M, hM⟩ := hK a hT.1
      obtain ⟨N, hN⟩ := ih hT.2
      refine ⟨max M N, ?_⟩
      rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨supportLE_mono (le_max_left _ _) hM,
        hN.trans fun _ hw ↦ supportLE_mono (le_max_right M N) hw⟩
  obtain ⟨S, hS⟩ := (Subgroup.isMulFG_iff (H := K)).mp h
  obtain ⟨N, hN⟩ := hfin S (hS ▸ Subgroup.subset_closure)
  have hle : K ≤ supportLE N := hS ▸ (Subgroup.closure_le _).mpr hN
  have hmem := hle (Subgroup.subset_closure ⟨N.toNat + 1, rfl⟩)
  apply hg
  simpa using hmem.2 (N.toNat + 1 : ℕ) (by omega)

/-- If `1 ≠ k` lies in the finite residual of `G`, then the finite residual of `G ∗ ℤ` is not
virtually cyclic: it contains the conjugates `tⁿ k t⁻ⁿ`, which generate a subgroup that is not
finitely generated (its image in `(ℤ → G) ⋊ ℤ` is not). -/
theorem not_isVirtuallyCyclic_finiteResidual_coprod {k : G} (hk : k ≠ 1)
    (hkR : k ∈ finiteResidual G) :
    ¬ IsVirtuallyCyclic (finiteResidual (Coprod G (Multiplicative ℤ))) := by
  intro hR
  set R := finiteResidual (Coprod G (Multiplicative ℤ))
  have hx : ∀ n : ℤ, conjByGen n k ∈ R := fun n ↦
    (finiteResidual_normal).conj_mem (Coprod.inl k)
      (map_mem_finiteResidual (Coprod.inl : G →* Coprod G (Multiplicative ℤ)) hkR)
      (Coprod.inr (Multiplicative.ofAdd n))
  let ψ : R →* Wreath G := (wreathHom G).comp R.subtype
  have : IsVirtuallyCyclic ψ.range := IsVirtuallyCyclic.of_surjective ψ.rangeRestrict
    ψ.rangeRestrict_surjective
  set K := Subgroup.closure
    (Set.range fun n : ℕ ↦ (SemidirectProduct.inl (Pi.mulSingle (n : ℤ) k) : Wreath G))
  have hKle : K ≤ ψ.range := by
    rw [Subgroup.closure_le]
    rintro _ ⟨n, rfl⟩
    exact ⟨⟨_, hx n⟩, wreathHom_conj n k⟩
  have : IsVirtuallyCyclic K :=
    IsVirtuallyCyclic.of_injective (Subgroup.inclusion hKle) (Subgroup.inclusion_injective hKle)
  exact not_isMulFG_closure_mulSingle hk inferInstance

/-! ### The reductions -/

/-- The easy direction: if all hyperbolic groups are residually finite, then non-elementary
hyperbolic groups have proper subgroups of finite index. -/
theorem HyperbolicRF.nonelementaryHasProperFiniteIndex (h : HyperbolicRF.{u}) :
    NonelementaryHasProperFiniteIndex.{u} := fun G _ hG hne ↦
  have := h G hG
  exists_finiteIndex_ne_top_of_residuallyFinite hne

/-- **Kapovich–Wise.** Given that `G ∗ ℤ` is hyperbolic for hyperbolic `G` and Olshanskii's
quotient theorem, if every non-elementary hyperbolic group has a proper subgroup of finite index,
then every hyperbolic group is residually finite. -/
theorem NonelementaryHasProperFiniteIndex.hyperbolicRF (hfree : FreeProductIntHyperbolic.{u})
    (hOl : OlshanskiiNormalQuotient.{u}) (h : NonelementaryHasProperFiniteIndex.{u}) :
    HyperbolicRF.{u} := by
  intro G _ hG
  rw [residuallyFinite_iff_finiteResidual_eq_bot]
  by_contra hne
  obtain ⟨⟨k, hkR⟩, hk⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
  obtain ⟨Q, _, φ, hQ, hQne, hφ⟩ := hOl _ (hfree G hG) _ finiteResidual_normal
    (not_isVirtuallyCyclic_finiteResidual_coprod (by simpa using hk) hkR)
  obtain ⟨L, hL, hLne⟩ := h Q hQ hQne
  exact hLne (eq_top_of_map_finiteResidual_eq_top hφ L)

/-- **Kapovich–Wise equivalence**, assuming the cited theorems `FreeProductIntHyperbolic` and
`OlshanskiiNormalQuotient`: all hyperbolic groups are residually finite if and only if every
non-elementary hyperbolic group has a proper subgroup of finite index. -/
theorem hyperbolicRF_iff (hfree : FreeProductIntHyperbolic.{u})
    (hOl : OlshanskiiNormalQuotient.{u}) :
    HyperbolicRF.{u} ↔ NonelementaryHasProperFiniteIndex.{u} :=
  ⟨HyperbolicRF.nonelementaryHasProperFiniteIndex,
    NonelementaryHasProperFiniteIndex.hyperbolicRF hfree hOl⟩

/-- The comap of a proper subgroup along a surjective homomorphism is proper. -/
theorem comap_ne_top_of_surjective {G' : Type*} [Group G'] {f : G →* G'}
    (hf : Function.Surjective f) {L : Subgroup G'} (hL : L ≠ ⊤) : L.comap f ≠ ⊤ := by
  intro h
  apply hL
  rw [← Subgroup.map_comap_eq_self_of_surjective hf L, h, ← MonoidHom.range_eq_map,
    MonoidHom.range_eq_top.mpr hf]

/-- **Reduction to the quotients of one group.** Given Olshanskii's common quotient theorem, fix
any non-elementary hyperbolic group `H` (for example the triangle group `Δ(2, 3, 7)` or
`A₅ ∗ A₅`). If every non-elementary hyperbolic quotient of `H` has a proper subgroup of finite
index, then so does every non-elementary hyperbolic group. -/
theorem nonelementaryHasProperFiniteIndex_of_quotients (hOl : OlshanskiiCommonQuotient.{u})
    (H : Type u) [Group H] (hH : IsHyperbolic H) (hHne : ¬ IsVirtuallyCyclic H)
    (hquot : ∀ (Q : Type u) [Group Q] (φ : H →* Q), Function.Surjective φ → IsHyperbolic Q →
      ¬ IsVirtuallyCyclic Q → ∃ L : Subgroup Q, L.FiniteIndex ∧ L ≠ ⊤) :
    NonelementaryHasProperFiniteIndex.{u} := by
  intro G _ hG hGne
  obtain ⟨Q, _, φ₁, φ₂, hQ, hQne, hφ₁, hφ₂⟩ := hOl G H hG hGne hH hHne
  obtain ⟨L, hL, hLne⟩ := hquot Q φ₂ hφ₂ hQ hQne
  exact ⟨L.comap φ₁, inferInstance, comap_ne_top_of_surjective hφ₁ hLne⟩

theorem nonelementaryHasProperFiniteIndex_iff_quotients (hOl : OlshanskiiCommonQuotient.{u})
    (H : Type u) [Group H] (hH : IsHyperbolic H) (hHne : ¬ IsVirtuallyCyclic H) :
    NonelementaryHasProperFiniteIndex.{u} ↔
      ∀ (Q : Type u) [Group Q] (φ : H →* Q), Function.Surjective φ → IsHyperbolic Q →
        ¬ IsVirtuallyCyclic Q → ∃ L : Subgroup Q, L.FiniteIndex ∧ L ≠ ⊤ :=
  ⟨fun h Q _ _ _ hQ hQne ↦ h Q hQ hQne,
    nonelementaryHasProperFiniteIndex_of_quotients hOl H hH hHne⟩

/-- Hyperbolic groups are finitely generated. -/
theorem IsHyperbolic.isMulFG (hG : IsHyperbolic G) : IsMulFG G := by
  obtain ⟨S, hS, -⟩ := hG
  exact isMulFG_iff.mpr ⟨S, hS⟩

/-- **Reduction to linear representations.** Given Mal'cev's theorem, if every non-elementary
hyperbolic group has a nontrivial representation in some `GL n K` over a field, then every
non-elementary hyperbolic group has a proper subgroup of finite index. -/
theorem nonelementaryHasProperFiniteIndex_of_linear (hM : MalcevTheorem.{u})
    (hlin : ∀ (G : Type u) [Group G], IsHyperbolic G → ¬ IsVirtuallyCyclic G →
      ∃ (K : Type u) (_ : Field K) (n : ℕ) (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K),
        ρ ≠ 1) :
    NonelementaryHasProperFiniteIndex.{u} := by
  intro G _ hG hGne
  obtain ⟨K, _, n, ρ, hρ⟩ := hlin G hG hGne
  obtain ⟨g, hg⟩ : ∃ g, ρ g ≠ 1 := by
    by_contra! h
    exact hρ (MonoidHom.ext h)
  have := hG.isMulFG
  have hRF := hM K n ρ.range inferInstance
  obtain ⟨L, hL, hgL⟩ := residuallyFinite_iff_exists_finiteIndex.mp hRF (ρ.rangeRestrict g)
    (fun h ↦ hg (by simpa using congrArg Subtype.val h))
  refine ⟨L.comap ρ.rangeRestrict, inferInstance, fun htop ↦ hgL ?_⟩
  have : g ∈ L.comap ρ.rangeRestrict := htop ▸ Subgroup.mem_top g
  exact this

end Group
