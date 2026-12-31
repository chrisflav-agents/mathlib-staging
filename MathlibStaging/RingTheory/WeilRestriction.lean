/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The Weil restriction of an algebra

Let `L` be a `K`-algebra which is free of finite rank, with basis `b`, and let `B` be an
`L`-algebra. The *Weil restriction* of `B` is a `K`-algebra `W` such that `K`-algebra maps
`W → A` correspond to `L`-algebra maps `B → A ⊗[K] L`, naturally in the `K`-algebra `A`. Here
`A ⊗[K] L` is an `L`-algebra through the right factor (`Algebra.TensorProduct.rightAlgebra`).
Geometrically, `Spec W` represents `T ↦ Hom_L(T_L, Spec B)` on affine `K`-schemes `T`.

Given generators `v : σ → B` of `B`, `W` is the quotient of the polynomial ring in the variables
`X (s, k)` (`s : σ`, `k` running through the basis) by the coefficients, in the basis `b`, of
the relations of `B` after substituting `X s ↦ ∑ₖ X (s, k) ⊗ bₖ`. For finite `σ`, `W` is of finite
type over `K`.

## Main definitions

* `Algebra.WeilRestriction b v`: the Weil restriction of `B`, presented by the generators `v`.
* `Algebra.WeilRestriction.homEquiv`: `(W →ₐ[K] A) ≃ (B →ₐ[L] A ⊗[K] L)` if `v` generates `B`.

## Main results

* `Algebra.WeilRestriction.homEquiv_comp`: naturality of `homEquiv` in `A`.
* `Algebra.WeilRestriction.finiteType`: `W` is of finite type over `K` for finitely many
  generators.
-/

@[expose] public section

open TensorProduct MvPolynomial

namespace Algebra

variable {K L : Type*} [CommRing K] [CommRing L] [Algebra K L] {ι : Type*}
  (b : Module.Basis ι K L) {B : Type*} [CommRing B] [Algebra L B] {σ : Type*} (v : σ → B)

attribute [local instance] Algebra.TensorProduct.rightAlgebra

namespace WeilRestriction

/-- The `k`-th coordinate `A ⊗[K] L → A` in the basis `b` of `L`. -/
noncomputable def coord (A : Type*) [CommRing A] [Algebra K A] (k : ι) : A ⊗[K] L →ₗ[K] A :=
  _root_.TensorProduct.rid K A ∘ₗ LinearMap.lTensor A (b.coord k)

lemma coord_tmul (A : Type*) [CommRing A] [Algebra K A] (k : ι) (a : A) (l : L) :
    coord b A k (a ⊗ₜ l) = b.coord k l • a := by
  simp [coord]

lemma coord_map (A A' : Type*) [CommRing A] [Algebra K A] [CommRing A'] [Algebra K A']
    (g : A →ₐ[K] A') (k : ι) (z : A ⊗[K] L) :
    coord b A' k (Algebra.TensorProduct.map g (AlgHom.id K L) z) = g (coord b A k z) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a l => simp [coord_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

variable [Fintype ι]

/-- Every element of `A ⊗[K] L` is `∑ₖ aₖ ⊗ bₖ`, with `aₖ` its coordinates. -/
lemma sum_coord_tmul (A : Type*) [CommRing A] [Algebra K A] (z : A ⊗[K] L) :
    ∑ k, coord b A k z ⊗ₜ b k = z := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a l =>
    simp only [coord_tmul, Module.Basis.coord_apply, smul_tmul, ← tmul_sum, Module.Basis.sum_repr]
  | add x y hx hy => simp only [map_add, add_tmul, Finset.sum_add_distrib, hx, hy]

lemma coord_sum_tmul (A : Type*) [CommRing A] [Algebra K A] (a : ι → A) (k : ι) :
    coord b A k (∑ j, a j ⊗ₜ b j) = a k := by
  classical
  simp [coord_tmul, Finsupp.single_apply]

omit [Fintype ι] in
lemma ext_coord [Finite ι] (A : Type*) [CommRing A] [Algebra K A] {z z' : A ⊗[K] L}
    (h : ∀ k, coord b A k z = coord b A k z') : z = z' := by
  have := Fintype.ofFinite ι
  rw [← sum_coord_tmul b A z, ← sum_coord_tmul b A z']
  simp only [h]

/-- The polynomial ring in the variables `X (s, k)`. -/
abbrev Poly : Type _ := MvPolynomial (σ × ι) K

/-- The substitution `X s ↦ ∑ₖ X (s, k) ⊗ bₖ`. -/
noncomputable def subst : MvPolynomial σ L →ₐ[L] Poly (K := K) (σ := σ) (ι := ι) ⊗[K] L :=
  aeval fun s ↦ ∑ k, X (s, k) ⊗ₜ b k

/-- The ideal of the coefficients of the substituted relations. -/
noncomputable def ideal : Ideal (Poly (K := K) (σ := σ) (ι := ι)) :=
  Ideal.span {p | ∃ f ∈ (aeval (R := L) v).ker, ∃ k, coord b _ k (subst b f) = p}

end WeilRestriction

variable [Fintype ι]

/-- The **Weil restriction** of the `L`-algebra `B` along the finite free `K`-algebra `L` (with
basis `b`), presented by the generators `v : σ → B`: `K`-algebra maps `W → A` are `L`-algebra maps
`B → A ⊗[K] L` (`Algebra.WeilRestriction.homEquiv`). -/
abbrev WeilRestriction : Type _ :=
  WeilRestriction.Poly (K := K) (σ := σ) (ι := ι) ⧸ WeilRestriction.ideal b v

namespace WeilRestriction

variable {b v}

variable (A : Type*) [CommRing A] [Algebra K A]

/-- The base change `A ⊗[K] L → A' ⊗[K] L` of a `K`-algebra map, as an `L`-algebra map. -/
noncomputable def mapRight {A' : Type*} [CommRing A'] [Algebra K A'] (g : A →ₐ[K] A') :
    A ⊗[K] L →ₐ[L] A' ⊗[K] L where
  __ := (Algebra.TensorProduct.map g (AlgHom.id K L)).toRingHom
  commutes' l := (Algebra.TensorProduct.map_tmul g (AlgHom.id K L) 1 l).trans (by
    rw [map_one]
    rfl)

lemma mapRight_apply {A' : Type*} [CommRing A'] [Algebra K A'] (g : A →ₐ[K] A')
    (z : A ⊗[K] L) : mapRight A g z = Algebra.TensorProduct.map g (AlgHom.id K L) z :=
  rfl

@[simp]
lemma mapRight_tmul {A' : Type*} [CommRing A'] [Algebra K A'] (g : A →ₐ[K] A') (a : A) (l : L) :
    mapRight A g (a ⊗ₜ l) = g a ⊗ₜ l :=
  rfl

variable {A}

lemma mapRight_subst (χ : Poly (K := K) (σ := σ) (ι := ι) →ₐ[K] A) :
    (mapRight _ χ).comp (subst b) = aeval fun s ↦ ∑ k, χ (X (s, k)) ⊗ₜ b k := by
  ext s
  simp [subst, map_sum]

variable (b v) in
/-- The `L`-algebra map `B → A ⊗[K] L` of a `K`-algebra map `W → A`. -/
noncomputable def toHom (hv : Function.Surjective (aeval (R := L) v))
    (χ : WeilRestriction b v →ₐ[K] A) : B →ₐ[L] A ⊗[K] L :=
  (Ideal.Quotient.liftₐ ((aeval (R := L) v).ker)
      ((mapRight _ (χ.comp (Ideal.Quotient.mkₐ K _))).comp (subst b)) (by
        intro f hf
        refine ext_coord b A fun k ↦ ?_
        rw [AlgHom.comp_apply, mapRight_apply, coord_map, map_zero, AlgHom.comp_apply,
          Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr, map_zero]
        exact Ideal.subset_span ⟨f, hf, k, rfl⟩)).comp
    (Ideal.quotientKerAlgEquivOfSurjective hv).symm.toAlgHom

lemma toHom_aeval (hv : Function.Surjective (aeval (R := L) v))
    (χ : WeilRestriction b v →ₐ[K] A) (f : MvPolynomial σ L) :
    toHom b v hv χ (aeval v f) = mapRight _ (χ.comp (Ideal.Quotient.mkₐ K _)) (subst b f) := by
  have : (Ideal.quotientKerAlgEquivOfSurjective hv).symm (aeval v f) =
      Ideal.Quotient.mk _ f := by
    rw [AlgEquiv.symm_apply_eq, Ideal.quotientKerAlgEquivOfSurjective_mk]
  rw [toHom, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, this]
  rfl

lemma toHom_apply (hv : Function.Surjective (aeval (R := L) v))
    (χ : WeilRestriction b v →ₐ[K] A) (s : σ) :
    toHom b v hv χ (v s) = ∑ k, χ (Ideal.Quotient.mk _ (X (s, k))) ⊗ₜ b k := by
  rw [← aeval_X (R := L) v s, toHom_aeval, ← AlgHom.comp_apply, mapRight_subst, aeval_X]
  rfl

variable (b v) in
/-- The `K`-algebra map `W → A` of an `L`-algebra map `B → A ⊗[K] L`. -/
noncomputable def ofHom (φ : B →ₐ[L] A ⊗[K] L) : WeilRestriction b v →ₐ[K] A :=
  Ideal.Quotient.liftₐ _ (aeval fun p ↦ coord b A p.2 (φ (v p.1))) (by
    intro p hp
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy,
      add_zero]) (fun c x _ hx ↦ by rw [smul_eq_mul, map_mul, hx, mul_zero]) hp
    rintro - ⟨f, hf, k, rfl⟩
    have : (mapRight _ (aeval fun p ↦ coord b A p.2 (φ (v p.1)))).comp (subst b) =
        φ.comp (aeval v) := by
      rw [mapRight_subst]
      ext s
      simp only [aeval_X, AlgHom.comp_apply]
      exact sum_coord_tmul b A _
    have hf' : aeval (R := L) v f = 0 := hf
    rw [← coord_map, ← mapRight_apply, ← AlgHom.comp_apply, this, AlgHom.comp_apply, hf',
      map_zero, map_zero])

lemma ofHom_mk (φ : B →ₐ[L] A ⊗[K] L) (s : σ) (k : ι) :
    ofHom b v φ (Ideal.Quotient.mk _ (X (s, k))) = coord b A k (φ (v s)) := by
  simp [ofHom]

variable (b v A) in
/-- **The universal property of the Weil restriction.** `K`-algebra maps `W → A` are `L`-algebra
maps `B → A ⊗[K] L`. -/
noncomputable def homEquiv (hv : Function.Surjective (aeval (R := L) v)) :
    (WeilRestriction b v →ₐ[K] A) ≃ (B →ₐ[L] A ⊗[K] L) where
  toFun := toHom b v hv
  invFun := ofHom b v
  left_inv χ := by
    refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun ⟨s, k⟩ ↦ ?_)
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, ofHom_mk, toHom_apply,
      coord_sum_tmul (A := A) b (fun k ↦ χ (Ideal.Quotient.mk _ (X (s, k))))]
  right_inv φ := by
    have hsurj : Function.Surjective (aeval (R := L) v) := hv
    have h : (toHom b v hv (ofHom b v φ)).comp (aeval v) = φ.comp (aeval v) := by
      ext s
      simp only [AlgHom.comp_apply, aeval_X, toHom_apply, ofHom_mk]
      exact sum_coord_tmul b A _
    refine AlgHom.ext fun x ↦ ?_
    obtain ⟨f, rfl⟩ := hsurj x
    exact congr($h f)

lemma homEquiv_apply (hv : Function.Surjective (aeval (R := L) v))
    (χ : WeilRestriction b v →ₐ[K] A) (s : σ) :
    homEquiv b v A hv χ (v s) = ∑ k, χ (Ideal.Quotient.mk _ (X (s, k))) ⊗ₜ b k :=
  toHom_apply hv χ s

/-- **Naturality of the universal property.** -/
lemma homEquiv_comp (hv : Function.Surjective (aeval (R := L) v)) {A' : Type*} [CommRing A']
    [Algebra K A'] (χ : WeilRestriction b v →ₐ[K] A) (g : A →ₐ[K] A') :
    homEquiv b v A' hv (g.comp χ) = (mapRight A g).comp (homEquiv b v A hv χ) := by
  have h : (homEquiv b v A' hv (g.comp χ)).comp (aeval v) =
      ((mapRight A g).comp (homEquiv b v A hv χ)).comp (aeval v) := by
    ext s
    simp [homEquiv_apply, map_sum]
  refine AlgHom.ext fun x ↦ ?_
  obtain ⟨f, rfl⟩ := hv x
  exact congr($h f)

/-- The Weil restriction of an algebra with finitely many generators is of finite type. -/
lemma finiteType [Finite σ] : Algebra.FiniteType K (WeilRestriction b v) :=
  Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K _) Ideal.Quotient.mk_surjective

end WeilRestriction

end Algebra
