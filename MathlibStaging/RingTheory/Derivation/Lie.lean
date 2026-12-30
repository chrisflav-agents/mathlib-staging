/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.RingTheory.Derivation.Lie

/-!
-/

@[expose] public section

namespace Derivation

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

lemma commutator_smul_right (D D' : Derivation R A A) (c : A) :
    ⁅D, c • D'⁆ = c • ⁅D, D'⁆ + D c • D' := by
  ext a
  simp only [commutator_apply, smul_apply, smul_eq_mul, leibniz, add_apply]
  ring

lemma commutator_smul_left (D D' : Derivation R A A) (c : A) :
    ⁅c • D, D'⁆ = c • ⁅D, D'⁆ - D' c • D := by
  ext a
  simp only [commutator_apply, smul_apply, smul_eq_mul, leibniz, sub_apply]
  ring

end Derivation
