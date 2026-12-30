/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
-/

@[expose] public section

open TensorProduct

variable {k P Q R S : Type*} [CommRing k] [CommRing P] [CommRing Q] [CommRing R] [CommRing S]
  [Algebra k P] [Algebra k Q] [Algebra k R] [Algebra k S]

/-- The tensor product of two integral algebra homomorphisms is integral. -/
lemma Algebra.TensorProduct.isIntegral_map (g : P →ₐ[k] R) (h : Q →ₐ[k] S) (hg : g.IsIntegral)
    (hh : h.IsIntegral) : (Algebra.TensorProduct.map g h).IsIntegral := by
  let m := Algebra.TensorProduct.map g h
  algebraize [g.toRingHom, h.toRingHom, m.toRingHom]
  have hl (r : R) : IsIntegral (P ⊗[k] Q) (r ⊗ₜ[k] (1 : S)) :=
    (Algebra.IsIntegral.isIntegral (R := P) r).map_of_comp_eq
      Algebra.TensorProduct.includeLeftRingHom Algebra.TensorProduct.includeLeftRingHom
      (by ext; simp [RingHom.algebraMap_toAlgebra, m])
  have hr (s : S) : IsIntegral (P ⊗[k] Q) ((1 : R) ⊗ₜ[k] s) :=
    (Algebra.IsIntegral.isIntegral (R := Q) s).map_of_comp_eq
      (Algebra.TensorProduct.includeRight (R := k) (A := P) (B := Q)).toRingHom
      (Algebra.TensorProduct.includeRight (R := k) (A := R) (B := S)).toRingHom
      (by ext; simp [RingHom.algebraMap_toAlgebra, m])
  have (x : R ⊗[k] S) : IsIntegral (P ⊗[k] Q) x := by
    induction x using TensorProduct.inductionOn with
    | tmul r s =>
      have : r ⊗ₜ[k] s = (r ⊗ₜ[k] (1 : S)) * ((1 : R) ⊗ₜ[k] s) := by simp
      rw [this]; exact (hl r).mul (hr s)
    | add x y hx hy => exact hx.add hy
  exact this

/-- Integrality is preserved by `k`-algebra maps `A → B` sending a set `s` into a subalgebra `t`. -/
lemma IsIntegral.map_adjoin {A B : Type*} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (φ : A →ₐ[k] B) {s : Set A} {t : Subalgebra k B} (hst : ∀ a ∈ s, φ a ∈ t) {x : A}
    (hx : IsIntegral (Algebra.adjoin k s) x) : IsIntegral t (φ x) := by
  have hle : Algebra.adjoin k s ≤ t.comap φ := Algebra.adjoin_le fun a ha ↦ hst a ha
  let g : Algebra.adjoin k s →+* t :=
    ((φ.comp (Algebra.adjoin k s).val).codRestrict t fun a ↦ hle a.property).toRingHom
  exact IsIntegral.map_of_comp_eq g φ.toRingHom (by ext; rfl) hx

/-- An algebra generated over `k` by elements integral over a subalgebra `R` is integral over
`R`. -/
lemma Algebra.IsIntegral.of_adjoin_range_eq_top {ι : Type*} (R : Subalgebra k S) {x : ι → S}
    (hx : Algebra.adjoin k (Set.range x) = ⊤) (h : ∀ i, _root_.IsIntegral R (x i)) :
    Algebra.IsIntegral R S :=
  ⟨fun s ↦ (Algebra.adjoin_le (S := (integralClosure R S).restrictScalars k)
    (Set.range_subset_iff.mpr h)) (hx ▸ Algebra.mem_top : s ∈ Algebra.adjoin k (Set.range x))⟩
