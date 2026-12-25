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
