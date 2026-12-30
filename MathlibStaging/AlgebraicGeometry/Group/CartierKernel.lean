/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.Group.InvariantDerivation
public import MathlibStaging.RingTheory.Derivation.Hochschild
public import Mathlib.FieldTheory.Perfect

/-!
# The kernel of the pullback of invariant differentials is stable under the Cartier operator

Let `A` be an abelian variety over an algebraically closed field `k` of characteristic `p`, with
invariant differentials `s_A` and invariant derivations `t_A`, and let `γ : X ⟶ A` be a dominant
morphism from an integral scheme. Let `n* ⊆ s_A` be the kernel of the pullback `γ^*` of invariant
differentials at the generic point of `X`, and `n = (n*)^⊥ ⊆ t_A` its orthogonal. Serre
(*Groupes algébriques et corps de classes*, exposé 10, proof of Théorème 3) shows that `n` is a
restricted Lie subalgebra of `t_A`, the first step towards the height one isogeny `A ⟶ B` with
kernel `n` on tangent spaces. Since `t_A` is commutative, only stability under the `p`-map
`D ↦ D^p` is to be shown.

We avoid the de Rham complex and the Cartier operator on all closed forms. On invariant
differentials the Cartier operator `C` is the transpose of the `p`-map: it is defined by
`⟨D, C ω⟩^p = ⟨D^p, ω⟩` (Serre's Lemme 4), using the perfect pairing of `t_A` and `s_A`. Then
`C` preserves `n*`, which gives stability of `n` under the `p`-map. To see that `γ^* ω = 0`
implies `γ^* C ω = 0`, test against all derivations `Δ` of `k(X)`: with `cᵢ = ⟨Δ, γ^* ωᵢ⟩` for a
basis `ωᵢ` of `s_A` with dual basis `Dᵢ`, the derivation `Δ` satisfies `Δ ∘ γ^* = ∑ᵢ cᵢ γ^* ∘ Dᵢ`,
and the relative Hochschild formula (`Derivation.iterate_apply_ringHom_eq`) for the commuting
`Dᵢ` gives `⟨Δ^p, γ^* ω⟩ = ∑ᵢ cᵢ^p ⟨Dᵢ^p, ω⟩ + Δ^{p-1} ⟨Δ, γ^* ω⟩`. Hence
`⟨Δ, γ^* C ω⟩^p = ∑ᵢ cᵢ^p ⟨Dᵢ^p, ω⟩ = 0`.

## Main results

* `AlgebraicGeometry.InvariantDerivation.cartier`: the Cartier operator on invariant
  differentials, with `InvariantDerivation.pairing_cartier_pow` (Serre's Lemme 4).
* `AlgebraicGeometry.InvariantDerivation.pullbackAt_cartier_eq_zero`: `C` preserves the kernel of
  `γ^*` for dominant `γ`.
* `AlgebraicGeometry.InvariantDerivation.pullbackOrthogonal`: the Lie subalgebra `n` of `t_A`.
* `AlgebraicGeometry.InvariantDerivation.pMap_mem_pullbackOrthogonal`: `n` is stable under the
  `p`-map.
* `AlgebraicGeometry.InvariantDerivation.pullbackOrthogonal_eq_top_iff`: `n = t_A` if and only
  if `γ^*` is injective.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GrpObj

namespace AlgebraicGeometry

universe u

variable {k : Type u} [Field k]

attribute [local instance] Over.stalkAlgebra

namespace InvariantDerivation

open InvariantDifferential

variable {A : Over (Spec (.of k))} [GrpObj A] [IsAbelianVariety A] [IsAlgClosed k]

variable (A) in
/-- The invariant derivations dual to the basis `invariantBasis A` of invariant differentials. -/
noncomputable def dualBasis (i : Fin (dim A)) : invariant A :=
  ofConstants A (Pi.single i 1)

lemma kaehlerStalkPairing_dualBasis (i j : Fin (dim A)) :
    Over.kaehlerStalkPairing (dualBasis A i).val (invariantBasis A j) =
      if j = i then 1 else 0 := by
  rw [dualBasis, kaehlerStalkPairing_ofConstants, Pi.single_apply]
  split_ifs <;> simp

/-- Every differential `ξ` of `k(A)` is `∑ᵢ ⟨Dᵢ, ξ⟩ ωᵢ`, for the basis `ωᵢ` of invariant
differentials and its dual basis `Dᵢ` of invariant derivations. -/
lemma sum_kaehlerStalkPairing_dualBasis_smul (ξ : A.hom.KaehlerStalk (genericPoint A.left)) :
    ∑ i, Over.kaehlerStalkPairing (dualBasis A i).val ξ • invariantBasis A i = ξ := by
  have : ∑ i, (Over.kaehlerStalkPairing (dualBasis A i).val).smulRight (invariantBasis A i) =
      LinearMap.id := (invariantBasis A).ext fun j ↦ by
    simp [kaehlerStalkPairing_dualBasis, ite_smul]
  simpa using LinearMap.congr_fun this ξ

section cartier

variable (p : ℕ) [Fact p.Prime] [CharP k p]

/-- The functional `D ↦ ⟨D^p, ω⟩^{1/p}` on invariant derivations, for an invariant
differential `ω`. -/
noncomputable def cartierFunctional (ω : InvariantDifferential.invariant A) :
    Module.Dual k (invariant A) where
  toFun D := (frobeniusEquiv k p).symm (pairing A (pMap A p D) ω)
  map_add' D E := by rw [map_add, map_add, LinearMap.add_apply, map_add]
  map_smul' c D := by
    rw [LinearMap.map_smulₛₗ, map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul,
      frobeniusEquiv_symm_apply_frobenius, RingHom.id_apply, smul_eq_mul]

lemma cartierFunctional_apply (ω : InvariantDifferential.invariant A) (D : invariant A) :
    cartierFunctional p ω D = (frobeniusEquiv k p).symm (pairing A (pMap A p D) ω) :=
  rfl

/-- **The Cartier operator on invariant differentials** (Serre, *Groupes algébriques et corps de
classes*, exposé 10, Lemme 4). It is the transpose of the `p`-map on invariant derivations:
`⟨D, C ω⟩^p = ⟨D^p, ω⟩` (`InvariantDerivation.pairing_cartier_pow`). It is semilinear for the
inverse of the Frobenius of `k`. -/
noncomputable def cartier : InvariantDifferential.invariant A →ₛₗ[
    (frobeniusEquiv k p).symm.toRingHom] InvariantDifferential.invariant A where
  toFun ω := (pairing A).flip.toPerfPair.symm (cartierFunctional p ω)
  map_add' ω ω' := by
    rw [← map_add]
    congr 1
    ext D
    simp [cartierFunctional_apply]
  map_smul' c ω := by
    rw [← LinearEquiv.map_smul]
    congr 1
    ext D
    simp [cartierFunctional_apply]

lemma cartier_apply (ω : InvariantDifferential.invariant A) :
    cartier p ω = (pairing A).flip.toPerfPair.symm (cartierFunctional p ω) :=
  rfl

lemma pairing_cartier (D : invariant A) (ω : InvariantDifferential.invariant A) :
    pairing A D (cartier p ω) = (frobeniusEquiv k p).symm (pairing A (pMap A p D) ω) := by
  rw [← LinearMap.flip_apply, ← LinearMap.toPerfPair_apply, cartier_apply,
    LinearEquiv.apply_symm_apply, cartierFunctional_apply]

/-- **Serre's Lemme 4.** For invariant derivations `D` and invariant differentials `ω`,
`⟨D, C ω⟩^p = ⟨D^p, ω⟩`. -/
lemma pairing_cartier_pow (D : invariant A) (ω : InvariantDifferential.invariant A) :
    pairing A D (cartier p ω) ^ p = pairing A (pMap A p D) ω := by
  rw [pairing_cartier, frobeniusEquiv_symm_pow_p]

end cartier

section kernel

variable {X : Over (Spec (.of k))} (γ : X ⟶ A) {x : X.left} (h : γ.left x ⤳ genericPoint A.left)

/-- The pairing `⟨Δ, γ^* ξ⟩` of a derivation `Δ` of `𝒪_{X,x}` with the pullback of a differential
`ξ = ∑ᵢ ⟨Dᵢ, ξ⟩ ωᵢ` of `k(A)` is `∑ᵢ ⟨Δ, γ^* ωᵢ⟩ γ^* ⟨Dᵢ, ξ⟩`. -/
lemma kaehlerStalkPairing_kaehlerStalkMap
    (Δ : Derivation k (X.left.presheaf.stalk x) (X.left.presheaf.stalk x))
    (ξ : A.hom.KaehlerStalk (genericPoint A.left)) :
    Over.kaehlerStalkPairing Δ (Over.kaehlerStalkMap γ h ξ) =
      ∑ i, Over.kaehlerStalkPairing Δ (Over.kaehlerStalkMap γ h (invariantBasis A i)) *
        (γ.left.stalkMapOfSpecializes h).hom
          (Over.kaehlerStalkPairing (dualBasis A i).val ξ) := by
  conv_lhs => rw [← sum_kaehlerStalkPairing_dualBasis_smul ξ]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.map_smulₛₗ, map_smul, smul_eq_mul, mul_comm]

/-- A derivation `Δ` of `𝒪_{X,x}` is related to the dual basis `Dᵢ` of invariant derivations along
`γ`: `Δ ∘ γ^* = ∑ᵢ ⟨Δ, γ^* ωᵢ⟩ γ^* ∘ Dᵢ`. -/
lemma apply_stalkMapOfSpecializes
    (Δ : Derivation k (X.left.presheaf.stalk x) (X.left.presheaf.stalk x))
    (f : A.left.presheaf.stalk (genericPoint A.left)) :
    Δ ((γ.left.stalkMapOfSpecializes h).hom f) =
      ∑ i, Over.kaehlerStalkPairing Δ (Over.kaehlerStalkMap γ h (invariantBasis A i)) *
        (γ.left.stalkMapOfSpecializes h).hom ((dualBasis A i).val f) := by
  rw [← Over.kaehlerStalkPairing_D,
    ← Scheme.Hom.kaehlerStalkMap_D X.hom A.hom γ.left (Over.w γ) h f,
    kaehlerStalkPairing_kaehlerStalkMap]
  simp only [Over.kaehlerStalkPairing_D]

variable (p : ℕ) [Fact p.Prime] [CharP k p]

/-- The pairing of `Δ^p` with the pullback of a differential `ξ` of `k(A)`, by Hochschild's
formula: `⟨Δ^p, γ^* ξ⟩ = ∑ᵢ cᵢ^p γ^* ⟨Dᵢ^p, ξ⟩ + ∑ᵢ Δ^{p-1}(cᵢ) γ^* ⟨Dᵢ, ξ⟩`, where
`cᵢ = ⟨Δ, γ^* ωᵢ⟩`. -/
lemma kaehlerStalkPairing_iterateExpChar_kaehlerStalkMap
    [CharP (X.left.presheaf.stalk x) p]
    (Δ : Derivation k (X.left.presheaf.stalk x) (X.left.presheaf.stalk x))
    (ξ : A.hom.KaehlerStalk (genericPoint A.left)) :
    Over.kaehlerStalkPairing (Δ.iterateExpChar p) (Over.kaehlerStalkMap γ h ξ) =
      ∑ i, Over.kaehlerStalkPairing Δ (Over.kaehlerStalkMap γ h (invariantBasis A i)) ^ p *
          (γ.left.stalkMapOfSpecializes h).hom
            (Over.kaehlerStalkPairing (pMap A p (dualBasis A i)).val ξ) +
        ∑ i, (⇑Δ)^[p - 1]
            (Over.kaehlerStalkPairing Δ (Over.kaehlerStalkMap γ h (invariantBasis A i))) *
          (γ.left.stalkMapOfSpecializes h).hom
            (Over.kaehlerStalkPairing (dualBasis A i).val ξ) := by
  set φ := (γ.left.stalkMapOfSpecializes h).hom
  set c := fun i ↦ Over.kaehlerStalkPairing Δ (Over.kaehlerStalkMap γ h (invariantBasis A i))
  let F : A.hom.KaehlerStalk (genericPoint A.left) →+ X.left.presheaf.stalk x :=
    (Over.kaehlerStalkPairing (Δ.iterateExpChar p)).toAddMonoidHom.comp
      (Over.kaehlerStalkMap γ h).toAddMonoidHom
  let G : A.hom.KaehlerStalk (genericPoint A.left) →+ X.left.presheaf.stalk x :=
    ∑ i, (AddMonoidHom.mulLeft (c i ^ p)).comp (φ.toAddMonoidHom.comp
        (Over.kaehlerStalkPairing (pMap A p (dualBasis A i)).val).toAddMonoidHom) +
      ∑ i, (AddMonoidHom.mulLeft ((⇑Δ)^[p - 1] (c i))).comp (φ.toAddMonoidHom.comp
        (Over.kaehlerStalkPairing (dualBasis A i).val).toAddMonoidHom)
  have hG (ξ) : G ξ = ∑ i, c i ^ p * φ (Over.kaehlerStalkPairing (pMap A p (dualBasis A i)).val ξ) +
      ∑ i, (⇑Δ)^[p - 1] (c i) * φ (Over.kaehlerStalkPairing (dualBasis A i).val ξ) := by
    simp [G]
  have hFG : F = G := A.hom.kaehlerStalk_ext (genericPoint A.left) φ
    (fun a ξ ↦ by
      simp only [F, AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe,
        LinearMap.map_smulₛₗ, map_smul, smul_eq_mul]
      rfl)
    (fun a ξ ↦ by
      rw [hG, hG, smul_eq_mul, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;>
        rw [map_smul, smul_eq_mul, map_mul] <;> ring)
    (fun f ↦ by
      have := Derivation.iterate_apply_ringHom_eq (D := fun i ↦ (dualBasis A i).val)
        (fun i j ↦ lie_eq_zero (dualBasis A i).property (dualBasis A j).property) φ
        (apply_stalkMapOfSpecializes γ h Δ) p f
      rw [hG]
      simp only [F, AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe,
        Scheme.Hom.kaehlerStalkMap_D, Over.kaehlerStalkPairing_D, Derivation.iterateExpChar_apply,
        pMap_apply]
      exact this)
  exact (DFunLike.congr_fun hFG ξ).trans (hG ξ)

omit [Fact p.Prime] [CharP k p] [IsAlgClosed k] in
lemma iterate_mul_algebraMap
    (Δ : Derivation k (X.left.presheaf.stalk x) (X.left.presheaf.stalk x)) (n : ℕ)
    (y : X.left.presheaf.stalk x) (a : k) :
    (⇑Δ)^[n] (y * algebraMap k _ a) = (⇑Δ)^[n] y * algebraMap k _ a := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Derivation.leibniz,
      Derivation.map_algebraMap, smul_zero, zero_add, smul_eq_mul, mul_comm, ih]

/-- **The kernel of `γ^*` is stable under the Cartier operator.** If a dominant morphism
`γ : X ⟶ A` from an integral scheme kills an invariant differential `ω` at the generic point,
it kills `C ω`. -/
theorem pullbackAt_cartier_eq_zero [IsIntegral X.left]
    (hγ : γ.left (genericPoint X.left) = genericPoint A.left)
    {ω : InvariantDifferential.invariant A}
    (hω : pullbackAt γ (genericPoint X.left) ω = 0) :
    pullbackAt γ (genericPoint X.left) (cartier p ω) = 0 := by
  have : CharP (X.left.presheaf.stalk (genericPoint X.left)) p :=
    charP_of_injective_algebraMap (algebraMap k _).injective p
  have hφ (D : invariant A) (ω' : InvariantDifferential.invariant A) :
      (γ.left.stalkMapOfSpecializes (specializes_of_eq hγ)).hom
        (Over.kaehlerStalkPairing D.val ω'.val) = algebraMap k _ (pairing A D ω') := by
    rw [← algebraMap_pairing, Over.stalkMapOfSpecializes_algebraMap]
  rw [pullbackAt_of_eq_genericPoint _ hγ] at hω ⊢
  refine (Module.forall_dual_apply_eq_zero_iff (X.left.presheaf.stalk (genericPoint X.left))
    _).mp fun l ↦ ?_
  obtain ⟨Δ, rfl⟩ := Over.kaehlerStalkPairing.surjective l
  -- `⟨Δ, γ^* ω⟩ = ∑ᵢ cᵢ ⟨Dᵢ, ω⟩ = 0`, where `cᵢ = ⟨Δ, γ^* ωᵢ⟩`
  have h₁ := kaehlerStalkPairing_kaehlerStalkMap γ (specializes_of_eq hγ) Δ ω.val
  simp only [hω, map_zero, hφ] at h₁
  -- `⟨Δ^p, γ^* ω⟩ = ∑ᵢ cᵢ^p ⟨Dᵢ^p, ω⟩ + Δ^{p-1} ⟨Δ, γ^* ω⟩ = 0`
  have h₂ := kaehlerStalkPairing_iterateExpChar_kaehlerStalkMap γ (specializes_of_eq hγ) p Δ ω.val
  simp only [hω, map_zero, hφ, ← iterate_mul_algebraMap] at h₂
  simp_rw [← Derivation.coeFn_coe (M := X.left.presheaf.stalk (genericPoint X.left)) Δ,
    ← pow_apply_eq_iterate] at h₂
  rw [← map_sum, ← h₁, map_zero, add_zero] at h₂
  -- `⟨Δ, γ^* C ω⟩^p = ∑ᵢ cᵢ^p ⟨Dᵢ, C ω⟩^p = ∑ᵢ cᵢ^p ⟨Dᵢ^p, ω⟩ = 0`
  rw [kaehlerStalkPairing_kaehlerStalkMap γ (specializes_of_eq hγ) Δ (cartier p ω).val]
  refine pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.mp ?_
  simp_rw [hφ, sum_pow_char, mul_pow, ← map_pow, pairing_cartier_pow]
  exact h₂.symm

end kernel

section orthogonal

variable {X : Over (Spec (.of k))} [IsIntegral X.left] (γ : X ⟶ A)

/-- The invariant derivations orthogonal to the kernel `n* ⊆ s_A` of the pullback `γ^*` of
invariant differentials at the generic point of `X`: Serre's restricted Lie subalgebra
`n = (n*)^⊥ ⊆ t_A`. As `t_A` is commutative, it is a Lie subalgebra; it is stable under the `p`-map
when `γ` is dominant (`InvariantDerivation.pMap_mem_pullbackOrthogonal`). -/
noncomputable def pullbackOrthogonal : LieSubalgebra k (invariant A) :=
  { (LinearMap.ker (pullbackAt γ (genericPoint X.left))).dualAnnihilator.comap (pairing A) with
    lie_mem' := fun {D E} _ _ ↦ by
      rw [trivial_lie_zero]
      exact ((LinearMap.ker (pullbackAt γ (genericPoint X.left))).dualAnnihilator.comap
        (pairing A)).zero_mem }

lemma mem_pullbackOrthogonal_iff (D : invariant A) :
    D ∈ pullbackOrthogonal γ ↔
      ∀ ω, pullbackAt γ (genericPoint X.left) ω = 0 → pairing A D ω = 0 := by
  rw [← LieSubalgebra.mem_toSubmodule]
  exact Submodule.mem_dualAnnihilator _

/-- `n = t_A` if and only if `γ^*` is injective on invariant differentials. -/
lemma pullbackOrthogonal_eq_top_iff :
    pullbackOrthogonal γ = ⊤ ↔ Function.Injective (pullbackAt γ (genericPoint X.left)) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  refine ⟨fun h ω hω ↦ (pairing A).flip.toPerfPair.injective (LinearMap.ext fun D ↦ ?_),
    fun h ↦ eq_top_iff.mpr fun D _ ↦ (mem_pullbackOrthogonal_iff γ D).mpr fun ω hω ↦ by
      rw [h ω hω, map_zero]⟩
  rw [LinearMap.toPerfPair_apply, LinearMap.flip_apply, map_zero, LinearMap.zero_apply]
  exact (mem_pullbackOrthogonal_iff γ D).mp (h ▸ LieSubalgebra.mem_top D) ω hω

variable (p : ℕ) [Fact p.Prime] [CharP k p]

/-- **The orthogonal of the kernel of `γ^*` is stable under the `p`-map** (Serre, *Groupes
algébriques et corps de classes*, exposé 10, proof of Théorème 3, using Lemme 4): for a dominant
`γ : X ⟶ A` from an integral scheme, `n = (ker γ^*)^⊥` is a restricted Lie subalgebra of `t_A`. -/
theorem pMap_mem_pullbackOrthogonal
    (hγ : γ.left (genericPoint X.left) = genericPoint A.left) {D : invariant A}
    (hD : D ∈ pullbackOrthogonal γ) : pMap A p D ∈ pullbackOrthogonal γ := by
  rw [mem_pullbackOrthogonal_iff] at hD ⊢
  intro ω hω
  rw [← pairing_cartier_pow, hD _ (pullbackAt_cartier_eq_zero γ p hγ hω),
    zero_pow (Fact.out : p.Prime).ne_zero]

end orthogonal

end InvariantDerivation

end AlgebraicGeometry
