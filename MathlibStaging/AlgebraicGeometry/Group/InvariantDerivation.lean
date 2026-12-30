/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.Group.InvariantDifferentialPullback
public import MathlibStaging.RingTheory.Derivation.Basic
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Invariant derivations of abelian varieties

Let `G` be an abelian variety over an algebraically closed field `k`, with function field `K`.
A `k`-derivation `D` of `K` is *translation-invariant* if it commutes with the action `τ_g^*` on
`K` of the translations by all `k`-points `g` of `G`. The invariant derivations form a Lie
subalgebra `t_G` of `Der_k(K)`, the Lie algebra of `G`. We show:

* `t_G` is dual to the space `s_G` of invariant differentials
  (`AlgebraicGeometry.InvariantDifferential.invariant`): the pairing `⟨D, ω⟩` of an invariant
  derivation and an invariant differential is a constant, and the resulting `k`-bilinear pairing
  is perfect. Hence `dim_k t_G = dim G`.
* `t_G` is commutative (Serre, *Groupes algébriques et corps de classes*, exposé 10, Lemme 2).
  Let `D₁` and `E₂` be the derivations of `k(G × G)` acting as `D` on the first factor and as `E`
  on the second one. They commute, and since invariant differentials are additive,
  `μ^* ω = pr₁^* ω + pr₂^* ω`, they are `μ`-related to `D` and `E`. Hence
  `μ^* ∘ ⁅D, E⁆ = ⁅D₁, E₂⁆ ∘ μ^* = 0`.
* In exponential characteristic `p`, `t_G` is stable under `D ↦ D^p`, which is a
  Frobenius-semilinear endomorphism of `t_G` (additive since `t_G` is commutative). So `t_G` is
  a commutative restricted Lie algebra.

## Main results

* `AlgebraicGeometry.InvariantDerivation.invariant`: the Lie algebra of invariant derivations.
* `AlgebraicGeometry.InvariantDerivation.pairingEquiv`: invariant derivations are dual to
  invariant differentials.
* `AlgebraicGeometry.InvariantDerivation.finrank_invariant`: `dim_k t_G = dim G`.
* `AlgebraicGeometry.InvariantDerivation.lie_eq_zero`: invariant derivations commute.
* `AlgebraicGeometry.InvariantDerivation.pMap`: the `p`-map `D ↦ D^p`.

## Implementation notes

The `k`-algebra structure on the stalks of a scheme over `k` is not an instance
(`AlgebraicGeometry.Scheme.Hom.stalkAlgebra` depends on the structure morphism). For `X` over
`Spec k` it is the local instance `AlgebraicGeometry.Over.stalkAlgebra` in this file; to use the
statements elsewhere, declare `attribute [local instance] AlgebraicGeometry.Over.stalkAlgebra`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GrpObj

namespace AlgebraicGeometry

universe u

variable {k : Type u} [Field k]

namespace Over

/-- The `k`-algebra structure on the stalks of a scheme over `k`. -/
noncomputable abbrev stalkAlgebra (X : Over (Spec (.of k))) (x : X.left) :
    Algebra k (X.left.presheaf.stalk x) :=
  X.hom.stalkAlgebra x

attribute [local instance] stalkAlgebra

variable {X Y : Over (Spec (.of k))}

/-- The `k`-derivations of `𝒪_{X,x}` are the `𝒪_{X,x}`-linear functionals on
`Ω[𝒪_{X,x}⁄k]`. -/
noncomputable def kaehlerStalkDerivationEquiv (x : X.left) :
    (X.hom.KaehlerStalk x →ₗ[X.left.presheaf.stalk x] X.left.presheaf.stalk x) ≃ₗ[
      X.left.presheaf.stalk x] Derivation k (X.left.presheaf.stalk x) (X.left.presheaf.stalk x) :=
  KaehlerDifferential.linearMapEquivDerivation k _

/-- The `𝒪_{X,x}`-linear functional on `Ω[𝒪_{X,x}⁄k]` given by a `k`-derivation of `𝒪_{X,x}`. -/
noncomputable def kaehlerStalkPairing {x : X.left} :
    Derivation k (X.left.presheaf.stalk x) (X.left.presheaf.stalk x) ≃ₗ[X.left.presheaf.stalk x]
      (X.hom.KaehlerStalk x →ₗ[X.left.presheaf.stalk x] X.left.presheaf.stalk x) :=
  (kaehlerStalkDerivationEquiv x).symm

@[simp]
lemma kaehlerStalkPairing_D {x : X.left}
    (D : Derivation k (X.left.presheaf.stalk x) (X.left.presheaf.stalk x))
    (f : X.left.presheaf.stalk x) :
    kaehlerStalkPairing D (X.hom.kaehlerStalkD x f) = D f :=
  Derivation.liftKaehlerDifferential_comp_D D f

lemma kaehlerStalkPairing_injective {x : X.left} :
    Function.Injective (kaehlerStalkPairing (X := X) (x := x)) :=
  kaehlerStalkPairing.injective

@[simp]
lemma kaehlerStalkPairing_zero {x : X.left} :
    kaehlerStalkPairing (0 : Derivation k (X.left.presheaf.stalk x) _) = 0 :=
  map_zero _

lemma kaehlerStalkPairing_add {x : X.left}
    (D E : Derivation k (X.left.presheaf.stalk x) (X.left.presheaf.stalk x)) :
    kaehlerStalkPairing (D + E) = kaehlerStalkPairing D + kaehlerStalkPairing E :=
  map_add _ D E

@[simp]
lemma stalkMapOfSpecializes_algebraMap (φ : X ⟶ Y) {x : X.left} {y : Y.left}
    (h : φ.left x ⤳ y) (c : k) :
    (φ.left.stalkMapOfSpecializes h).hom (algebraMap k _ c) = algebraMap k _ c := by
  let := (φ.left.stalkMapOfSpecializes h).hom.toAlgebra
  have := X.hom.isScalarTower_stalkMapOfSpecializes Y.hom φ.left (Over.w _) h
  exact (IsScalarTower.algebraMap_apply k (Y.left.presheaf.stalk y)
    (X.left.presheaf.stalk x) c).symm

/-- A derivation `Δ` of `𝒪_{X,x}` is related to a derivation `D` of `𝒪_{Y,y}` along a morphism
`φ` (that is, `Δ ∘ φ^* = φ^* ∘ D`) if and only if `⟨Δ, φ^* ω⟩ = φ^* ⟨D, ω⟩` for all
differentials `ω`. -/
lemma forall_derivation_stalkMap_iff (φ : X ⟶ Y) {x : X.left} {y : Y.left} (h : φ.left x ⤳ y)
    (Δ : Derivation k (X.left.presheaf.stalk x) (X.left.presheaf.stalk x))
    (D : Derivation k (Y.left.presheaf.stalk y) (Y.left.presheaf.stalk y)) :
    (∀ f, Δ ((φ.left.stalkMapOfSpecializes h).hom f) =
        (φ.left.stalkMapOfSpecializes h).hom (D f)) ↔
      ∀ ω, kaehlerStalkPairing Δ (Over.kaehlerStalkMap φ h ω) =
        (φ.left.stalkMapOfSpecializes h).hom (kaehlerStalkPairing D ω) := by
  refine ⟨fun H ω ↦ ?_, fun H f ↦ ?_⟩
  · have := Y.hom.kaehlerStalk_ext y (φ.left.stalkMapOfSpecializes h).hom
      (F := (kaehlerStalkPairing Δ).toAddMonoidHom.comp
        (Over.kaehlerStalkMap φ h).toAddMonoidHom)
      (G := (φ.left.stalkMapOfSpecializes h).hom.toAddMonoidHom.comp
        (kaehlerStalkPairing D).toAddMonoidHom)
      (fun a ω ↦ by simp) (fun a ω ↦ by simp) (fun a ↦ by
        simp [Scheme.Hom.kaehlerStalkMap_D, H])
    exact DFunLike.congr_fun this ω
  · simpa [Scheme.Hom.kaehlerStalkMap_D] using H (Y.hom.kaehlerStalkD y f)

end Over

namespace InvariantDerivation

open InvariantDifferential

attribute [local instance] Over.stalkAlgebra

variable (G : Over (Spec (.of k))) [GrpObj G] [IsAbelianVariety G]

/-- The translation-invariant `k`-derivations of the function field `K` of `G`: those commuting
with the action `τ_g^*` of the translations by all `k`-points `g` on `K`. They form a Lie
subalgebra `t_G` of the derivations. -/
noncomputable def invariant : LieSubalgebra k
    (Derivation k (G.left.presheaf.stalk (genericPoint G.left))
      (G.left.presheaf.stalk (genericPoint G.left))) where
  carrier := {D | ∀ g f, D (translationFun g f) = translationFun g (D f)}
  add_mem' {D E} hD hE g f := by simp [hD g f, hE g f]
  zero_mem' g f := by simp
  smul_mem' c D hD g f := by
    simp only [smul_apply, hD g f, Algebra.smul_def, map_mul, translationFun_algebraMap]
  lie_mem' {D E} hD hE g f := by
    simp only [Derivation.commutator_apply, hD g, hE g, map_sub]

variable {G}

lemma mem_invariant_iff (D : Derivation k (G.left.presheaf.stalk (genericPoint G.left))
      (G.left.presheaf.stalk (genericPoint G.left))) :
    D ∈ invariant G ↔ ∀ g ω, Over.kaehlerStalkPairing D (translationPullback g ω) =
      translationFun g (Over.kaehlerStalkPairing D ω) :=
  forall_congr' fun g ↦ Over.forall_derivation_stalkMap_iff (translation g) _ D D

/-- **Invariant derivations are stable under the `p`-th power.** In exponential characteristic
`p`, the `p`-th power `D^p` of a translation-invariant derivation is translation-invariant. -/
lemma iterateExpChar_mem (p : ℕ) [ExpChar (G.left.presheaf.stalk (genericPoint G.left)) p] {D}
    (hD : D ∈ invariant G) : D.iterateExpChar p ∈ invariant G := fun g f ↦ by
  rw [Derivation.iterateExpChar_apply, Derivation.iterateExpChar_apply]
  exact (Function.Commute.iterate_left (f := ⇑D) (g := translationFun g) (fun f ↦ hD g f) p f)

variable [IsAlgClosed k]

/-- **The pairing of invariant derivations and invariant differentials is constant.** -/
lemma exists_algebraMap_eq_kaehlerStalkPairing {D} (hD : D ∈ invariant G) {ω}
    (hω : ω ∈ InvariantDifferential.invariant G) :
    ∃ c : k, algebraMap k _ c = Over.kaehlerStalkPairing D ω :=
  exists_algebraMap_eq_of_forall_translationFun_eq G _ fun g ↦ by
    rw [← (mem_invariant_iff D).mp hD g ω, hω g]

section commutative

variable (G)

/-- The derivation of the function field of `G × G` with the values `v` on the basis
`basisProd G` of pullbacks of invariant differentials along the projections. -/
noncomputable def prodDerivation
    (v : Fin (dim G) ⊕ Fin (dim G) → (G ⊗ G).left.presheaf.stalk (genericPoint (G ⊗ G).left)) :
    Derivation k ((G ⊗ G).left.presheaf.stalk (genericPoint (G ⊗ G).left))
      ((G ⊗ G).left.presheaf.stalk (genericPoint (G ⊗ G).left)) :=
  Over.kaehlerStalkDerivationEquiv _
    ((basisProd G).constr ((G ⊗ G).left.presheaf.stalk (genericPoint (G ⊗ G).left)) v)

variable {G}

lemma kaehlerStalkPairing_prodDerivation
    (v : Fin (dim G) ⊕ Fin (dim G) → (G ⊗ G).left.presheaf.stalk (genericPoint (G ⊗ G).left))
    (i : Fin (dim G) ⊕ Fin (dim G)) :
    Over.kaehlerStalkPairing (prodDerivation G v) (basisProd G i) = v i := by
  rw [Over.kaehlerStalkPairing, prodDerivation, LinearEquiv.symm_apply_apply,
    Module.Basis.constr_basis]

/-- A semilinear map out of `Ω[K⁄k]` is determined by its values on `invariantBasis G`. -/
lemma semilinearMap_eq_of_invariantBasis {L : Type*} [CommRing L]
    {σ : G.left.presheaf.stalk (genericPoint G.left) →+* L}
    (F : G.hom.KaehlerStalk (genericPoint G.left) →ₛₗ[σ] L)
    (P : G.hom.KaehlerStalk (genericPoint G.left) →ₗ[G.left.presheaf.stalk (genericPoint G.left)]
      G.left.presheaf.stalk (genericPoint G.left))
    (h : ∀ i, F (invariantBasis G i) = σ (P (invariantBasis G i))) (ω) :
    F ω = σ (P ω) :=
  LinearMap.congr_fun ((invariantBasis G).ext (f₂ := σ.toSemilinearMap.comp P) h) ω

lemma prodDerivation_fst
    (v : Fin (dim G) ⊕ Fin (dim G) → (G ⊗ G).left.presheaf.stalk (genericPoint (G ⊗ G).left))
    (D : Derivation k (G.left.presheaf.stalk (genericPoint G.left))
      (G.left.presheaf.stalk (genericPoint G.left)))
    (hv : ∀ i, v (Sum.inl i) =
      ((fst G G).left.stalkMapOfSpecializes (specializes_of_eq (Over.fst_genericPoint η[G]))).hom
        (Over.kaehlerStalkPairing D (invariantBasis G i))) (f) :
    prodDerivation G v
        (((fst G G).left.stalkMapOfSpecializes
          (specializes_of_eq (Over.fst_genericPoint η[G]))).hom f) =
      ((fst G G).left.stalkMapOfSpecializes
        (specializes_of_eq (Over.fst_genericPoint η[G]))).hom (D f) := by
  refine (Over.forall_derivation_stalkMap_iff _ _ _ D).mpr (fun ω ↦ ?_) f
  refine semilinearMap_eq_of_invariantBasis
    ((Over.kaehlerStalkPairing (prodDerivation G v)).comp (Over.kaehlerStalkMap _ _)) _
    (fun i ↦ ?_) ω
  rw [LinearMap.comp_apply, ← hv, ← kaehlerStalkPairing_prodDerivation v (Sum.inl i),
    basisProd_apply]
  rfl

lemma prodDerivation_snd
    (v : Fin (dim G) ⊕ Fin (dim G) → (G ⊗ G).left.presheaf.stalk (genericPoint (G ⊗ G).left))
    (D : Derivation k (G.left.presheaf.stalk (genericPoint G.left))
      (G.left.presheaf.stalk (genericPoint G.left)))
    (hv : ∀ i, v (Sum.inr i) =
      ((snd G G).left.stalkMapOfSpecializes (specializes_of_eq (Over.snd_genericPoint η[G]))).hom
        (Over.kaehlerStalkPairing D (invariantBasis G i))) (f) :
    prodDerivation G v
        (((snd G G).left.stalkMapOfSpecializes
          (specializes_of_eq (Over.snd_genericPoint η[G]))).hom f) =
      ((snd G G).left.stalkMapOfSpecializes
        (specializes_of_eq (Over.snd_genericPoint η[G]))).hom (D f) := by
  refine (Over.forall_derivation_stalkMap_iff _ _ _ D).mpr (fun ω ↦ ?_) f
  refine semilinearMap_eq_of_invariantBasis
    ((Over.kaehlerStalkPairing (prodDerivation G v)).comp (Over.kaehlerStalkMap _ _)) _
    (fun i ↦ ?_) ω
  rw [LinearMap.comp_apply, ← hv, ← kaehlerStalkPairing_prodDerivation v (Sum.inr i),
    basisProd_apply]
  rfl

/-- The pullback of an element of `invariantBasis G` along the multiplication is the sum of its
pullbacks along the projections. -/
lemma kaehlerStalkMap_mul_invariantBasis (i : Fin (dim G)) :
    Over.kaehlerStalkMap μ[G] (specializes_of_eq (mul_genericPoint G)) (invariantBasis G i) =
      basisProd G (Sum.inl i) + basisProd G (Sum.inr i) := by
  have := pullbackAt_mul (fst G G) (snd G G) (genericPoint (G ⊗ G).left) (invariantBasisElem G i)
  rw [← MonObj.mul_eq_mul, pullbackAt_of_eq_genericPoint _ (mul_genericPoint G)] at this
  rw [basisProd_apply, basisProd_apply, familyProd_inl, familyProd_inr, ← this]
  rfl

lemma prodDerivation_mul
    (v : Fin (dim G) ⊕ Fin (dim G) → (G ⊗ G).left.presheaf.stalk (genericPoint (G ⊗ G).left))
    (D : Derivation k (G.left.presheaf.stalk (genericPoint G.left))
      (G.left.presheaf.stalk (genericPoint G.left)))
    (hv : ∀ i, v (Sum.inl i) + v (Sum.inr i) =
      (μ[G].left.stalkMapOfSpecializes (specializes_of_eq (mul_genericPoint G))).hom
        (Over.kaehlerStalkPairing D (invariantBasis G i))) (f) :
    prodDerivation G v
        ((μ[G].left.stalkMapOfSpecializes (specializes_of_eq (mul_genericPoint G))).hom f) =
      (μ[G].left.stalkMapOfSpecializes (specializes_of_eq (mul_genericPoint G))).hom (D f) := by
  refine (Over.forall_derivation_stalkMap_iff _ _ _ D).mpr (fun ω ↦ ?_) f
  refine semilinearMap_eq_of_invariantBasis
    ((Over.kaehlerStalkPairing (prodDerivation G v)).comp (Over.kaehlerStalkMap _ _)) _
    (fun i ↦ ?_) ω
  rw [LinearMap.comp_apply, ← hv, kaehlerStalkMap_mul_invariantBasis, map_add,
    kaehlerStalkPairing_prodDerivation, kaehlerStalkPairing_prodDerivation]

/-- **Invariant derivations commute** (Serre's Lemme 2). The bracket of two translation-invariant
derivations of the function field of an abelian variety vanishes.

Let `D₁` and `E₂` be the derivations of `k(G × G)` acting as `D` on the first factor and as `E` on
the second one, defined on the basis of pullbacks of invariant differentials along the
projections. They commute, since `⁅D₁, E₂⁆` kills the pullbacks of `k(G)` along both projections.
Since invariant differentials are additive, `μ^* ω = pr₁^* ω + pr₂^* ω`, the derivation `D₁` is
`μ`-related to `D` and `E₂` is `μ`-related to `E`, so `μ^* ∘ ⁅D, E⁆ = ⁅D₁, E₂⁆ ∘ μ^* = 0`. -/
theorem lie_eq_zero {D E : Derivation k (G.left.presheaf.stalk (genericPoint G.left))
      (G.left.presheaf.stalk (genericPoint G.left))}
    (hD : D ∈ invariant G) (hE : E ∈ invariant G) : ⁅D, E⁆ = 0 := by
  choose c hc using fun i ↦ exists_algebraMap_eq_kaehlerStalkPairing hD (invariantBasis_mem G i)
  choose d hd using fun i ↦ exists_algebraMap_eq_kaehlerStalkPairing hE (invariantBasis_mem G i)
  set φ₁ := ((fst G G).left.stalkMapOfSpecializes
    (specializes_of_eq (Over.fst_genericPoint η[G]))).hom
  set φ₂ := ((snd G G).left.stalkMapOfSpecializes
    (specializes_of_eq (Over.snd_genericPoint η[G]))).hom
  set m := (μ[G].left.stalkMapOfSpecializes (specializes_of_eq (mul_genericPoint G))).hom
  let D₁ := prodDerivation G (Sum.elim (fun i ↦ algebraMap k _ (c i)) 0)
  let E₂ := prodDerivation G (Sum.elim 0 (fun i ↦ algebraMap k _ (d i)))
  have hD₁fst (f) : D₁ (φ₁ f) = φ₁ (D f) := prodDerivation_fst _ D (fun i ↦ by
    rw [Sum.elim_inl, ← hc]; exact (Over.stalkMapOfSpecializes_algebraMap _ _ _).symm) f
  have hD₁snd (f) : D₁ (φ₂ f) = 0 := (prodDerivation_snd _ 0 (fun i ↦ by
    rw [Sum.elim_inr, Pi.zero_apply, Over.kaehlerStalkPairing_zero, LinearMap.zero_apply,
      map_zero]) f).trans (by rw [zero_apply, map_zero])
  have hE₂fst (f) : E₂ (φ₁ f) = 0 := (prodDerivation_fst _ 0 (fun i ↦ by
    rw [Sum.elim_inl, Pi.zero_apply, Over.kaehlerStalkPairing_zero, LinearMap.zero_apply,
      map_zero]) f).trans (by rw [zero_apply, map_zero])
  have hE₂snd (f) : E₂ (φ₂ f) = φ₂ (E f) := prodDerivation_snd _ E (fun i ↦ by
    rw [Sum.elim_inr, ← hd]; exact (Over.stalkMapOfSpecializes_algebraMap _ _ _).symm) f
  have hD₁mul (f) : D₁ (m f) = m (D f) := prodDerivation_mul _ D (fun i ↦ by
    rw [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, add_zero, ← hc]
    exact (Over.stalkMapOfSpecializes_algebraMap _ _ _).symm) f
  have hE₂mul (f) : E₂ (m f) = m (E f) := prodDerivation_mul _ E (fun i ↦ by
    rw [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_add, ← hd]
    exact (Over.stalkMapOfSpecializes_algebraMap _ _ _).symm) f
  have hcomm : ⁅D₁, E₂⁆ = 0 := by
    refine Over.kaehlerStalkPairing_injective ((basisProd G).ext fun i ↦ ?_)
    rw [Over.kaehlerStalkPairing_zero, LinearMap.zero_apply, basisProd_apply]
    rcases i with i | i
    · have := (Over.forall_derivation_stalkMap_iff (fst G G)
        (specializes_of_eq (Over.fst_genericPoint η[G])) ⁅D₁, E₂⁆ 0).mp (fun f ↦ by
          rw [Derivation.commutator_apply, hE₂fst, hD₁fst, hE₂fst, map_zero, sub_zero,
            zero_apply, map_zero]) (invariantBasis G i)
      rw [Over.kaehlerStalkPairing_zero, LinearMap.zero_apply, map_zero] at this
      exact this
    · have := (Over.forall_derivation_stalkMap_iff (snd G G)
        (specializes_of_eq (Over.snd_genericPoint η[G])) ⁅D₁, E₂⁆ 0).mp (fun f ↦ by
          rw [Derivation.commutator_apply, hE₂snd, hD₁snd, hD₁snd, map_zero, sub_zero,
            zero_apply, map_zero]) (invariantBasis G i)
      rw [Over.kaehlerStalkPairing_zero, LinearMap.zero_apply, map_zero] at this
      exact this
  ext f
  refine m.injective ?_
  have := congr($hcomm (m f))
  rw [Derivation.commutator_apply, hE₂mul, hD₁mul, hD₁mul, hE₂mul, ← map_sub,
    ← Derivation.commutator_apply] at this
  rw [this, zero_apply, zero_apply, map_zero]

instance : IsLieAbelian (invariant G) :=
  ⟨fun D E ↦ Subtype.ext (lie_eq_zero D.property E.property)⟩

end commutative

section pMap

variable (G) (p : ℕ) [ExpChar k p]

omit [IsAlgClosed k] in
lemma expChar_functionField : ExpChar (G.left.presheaf.stalk (genericPoint G.left)) p :=
  expChar_of_injective_algebraMap (algebraMap k _).injective p

/-- **The `p`-map of invariant derivations.** In exponential characteristic `p`, the `p`-th power
`D ↦ D^p` is a Frobenius-semilinear endomorphism of the invariant derivations: it is additive
since invariant derivations commute (`InvariantDerivation.lie_eq_zero`). -/
noncomputable def pMap : invariant G →ₛₗ[frobenius k p] invariant G :=
  have := expChar_functionField G p
  { toFun D := ⟨D.val.iterateExpChar p, iterateExpChar_mem p D.property⟩
    map_add' D E :=
      Subtype.ext (Derivation.iterateExpChar_add p (lie_eq_zero D.property E.property))
    map_smul' c D := Subtype.ext (Derivation.iterateExpChar_smul D.val p c) }

lemma pMap_apply (D : invariant G) (f : G.left.presheaf.stalk (genericPoint G.left)) :
    (pMap G p D).val f = (⇑D.val)^[p] f :=
  have := expChar_functionField G p
  Derivation.iterateExpChar_apply D.val p f

end pMap

section duality

omit [IsAlgClosed k] in
lemma kaehlerStalkPairing_smul (c : k)
    (D : Derivation k (G.left.presheaf.stalk (genericPoint G.left))
      (G.left.presheaf.stalk (genericPoint G.left)))
    (ω : G.hom.KaehlerStalk (genericPoint G.left)) :
    Over.kaehlerStalkPairing (c • D) ω = algebraMap k _ c * Over.kaehlerStalkPairing D ω := by
  rw [← algebraMap_smul (G.left.presheaf.stalk (genericPoint G.left)) c D,
    map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- Invariant differentials are the `k`-linear combinations of `invariantBasis G`. -/
lemma exists_eq_sum_invariantBasis {ω : G.hom.KaehlerStalk (genericPoint G.left)}
    (hω : ω ∈ InvariantDifferential.invariant G) :
    ∃ a : Fin (dim G) → k, ω = ∑ i, a i • invariantBasis G i := by
  have (i : Fin (dim G)) : ∃ a : k, algebraMap k _ a = (invariantBasis G).repr ω i :=
    exists_algebraMap_eq_of_forall_translationFun_eq G _ fun g ↦
      (invariantBasis G).map_repr_eq_of_semilinear (translationPullback g)
        (fun j ↦ invariantBasis_mem G j g) (hω g) i
  choose a ha using this
  refine ⟨a, ?_⟩
  conv_lhs => rw [← (invariantBasis G).sum_repr ω]
  simp only [← ha, Scheme.Hom.kaehlerStalk_smul_def]

/-- The value in `k` of the pairing of an invariant derivation and an invariant differential. -/
noncomputable def pairingValue (D : invariant G) (ω : InvariantDifferential.invariant G) : k :=
  (exists_algebraMap_eq_kaehlerStalkPairing D.property ω.property).choose

lemma algebraMap_pairingValue (D : invariant G) (ω : InvariantDifferential.invariant G) :
    algebraMap k _ (pairingValue D ω) = Over.kaehlerStalkPairing D.val ω.val :=
  (exists_algebraMap_eq_kaehlerStalkPairing D.property ω.property).choose_spec

variable (G) in
/-- **Duality of invariant derivations and invariant differentials.** The `k`-bilinear pairing
`⟨D, ω⟩` of invariant derivations and invariant differentials, which takes values in `k`. -/
noncomputable def pairing :
    invariant G →ₗ[k] Module.Dual k (InvariantDifferential.invariant G) :=
  LinearMap.mk₂ k pairingValue
    (fun D E ω ↦ (algebraMap k (G.left.presheaf.stalk (genericPoint G.left))).injective (by
      rw [map_add, algebraMap_pairingValue, algebraMap_pairingValue, algebraMap_pairingValue]
      exact LinearMap.congr_fun (Over.kaehlerStalkPairing_add D.val E.val) ω.val))
    (fun c D ω ↦ (algebraMap k (G.left.presheaf.stalk (genericPoint G.left))).injective (by
      rw [smul_eq_mul, map_mul, algebraMap_pairingValue, algebraMap_pairingValue]
      exact kaehlerStalkPairing_smul c D.val ω.val))
    (fun D ω ω' ↦ (algebraMap k (G.left.presheaf.stalk (genericPoint G.left))).injective (by
      simp only [map_add, algebraMap_pairingValue, Submodule.coe_add]))
    (fun c D ω ↦ (algebraMap k (G.left.presheaf.stalk (genericPoint G.left))).injective (by
      simp only [map_mul, algebraMap_pairingValue, Submodule.coe_smul, smul_eq_mul,
        Scheme.Hom.kaehlerStalk_smul_def, LinearMap.map_smul]))

lemma algebraMap_pairing (D : invariant G) (ω : InvariantDifferential.invariant G) :
    algebraMap k _ (pairing G D ω) = Over.kaehlerStalkPairing D.val ω.val := by
  rw [pairing, LinearMap.mk₂_apply]
  exact algebraMap_pairingValue D ω

lemma pairing_injective : Function.Injective (pairing G) := by
  refine (injective_iff_map_eq_zero _).mpr fun D hD ↦ Subtype.ext ?_
  refine Over.kaehlerStalkPairing_injective (((invariantBasis G).ext fun i ↦ ?_).trans
    Over.kaehlerStalkPairing_zero.symm)
  rw [LinearMap.zero_apply]
  have := algebraMap_pairing D (invariantBasisElem G i)
  rw [hD, LinearMap.zero_apply, map_zero] at this
  exact this.symm

variable (G) in
/-- The invariant derivation with the values `c i` on `invariantBasis G`. -/
noncomputable def ofConstants (c : Fin (dim G) → k) : invariant G :=
  ⟨Over.kaehlerStalkDerivationEquiv _
    ((invariantBasis G).constr (G.left.presheaf.stalk (genericPoint G.left))
      fun i ↦ algebraMap k _ (c i)), by
    rw [mem_invariant_iff]
    intro g ω
    refine semilinearMap_eq_of_invariantBasis
      ((Over.kaehlerStalkPairing _).comp (translationPullback g)) _ (fun i ↦ ?_) ω
    rw [LinearMap.comp_apply, invariantBasis_mem G i g, Over.kaehlerStalkPairing,
      LinearEquiv.symm_apply_apply, Module.Basis.constr_basis, translationFun_algebraMap]⟩

lemma kaehlerStalkPairing_ofConstants (c : Fin (dim G) → k) (i : Fin (dim G)) :
    Over.kaehlerStalkPairing (ofConstants G c).val (invariantBasis G i) = algebraMap k _ (c i) := by
  rw [ofConstants, Over.kaehlerStalkPairing, LinearEquiv.symm_apply_apply,
    Module.Basis.constr_basis]

lemma pairing_surjective : Function.Surjective (pairing G) := by
  intro φ
  refine ⟨ofConstants G fun i ↦ φ (invariantBasisElem G i), LinearMap.ext fun ω ↦ ?_⟩
  obtain ⟨a, ha⟩ := exists_eq_sum_invariantBasis ω.property
  have hω : ω = ∑ i, a i • invariantBasisElem G i :=
    Subtype.ext (by simpa [invariantBasisElem] using ha)
  refine (algebraMap k (G.left.presheaf.stalk (genericPoint G.left))).injective ?_
  rw [algebraMap_pairing, ha, hω]
  simp [Scheme.Hom.kaehlerStalk_smul_def, kaehlerStalkPairing_ofConstants]

variable (G) in
/-- **Invariant derivations are dual to invariant differentials.** -/
noncomputable def pairingEquiv :
    invariant G ≃ₗ[k] Module.Dual k (InvariantDifferential.invariant G) :=
  LinearEquiv.ofBijective (pairing G) ⟨pairing_injective, pairing_surjective⟩

instance : FiniteDimensional k (invariant G) :=
  LinearEquiv.finiteDimensional (pairingEquiv G).symm

instance : (pairing G).IsPerfPair :=
  .of_bijective _ (pairingEquiv G).bijective

/-- The invariant derivations of an abelian variety `G` form a `k`-vector space of dimension
`dim G`. -/
theorem finrank_invariant : Module.finrank k (invariant G) = dim G := by
  rw [(pairingEquiv G).finrank_eq, Subspace.dual_finrank_eq,
    ← InvariantDifferential.range_ofConstants G,
    LinearMap.finrank_range_of_inj (InvariantDifferential.ofConstants_injective G),
    Module.finrank_fin_fun]

end duality


end InvariantDerivation

end AlgebraicGeometry
