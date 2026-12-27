/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.RingTheory.Flat.FaithfullyFlat.EffectiveDescent
public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Effective descent of affine schemes

T
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {R S T : Type u} [CommRing R] [CommRing S] [Algebra R S] [CommRing T] [Algebra S T]
  [Algebra R T] [IsScalarTower R S T]

/-- **Effective descent of affine schemes along flat morphisms.** -/
theorem isPullback_spec_descent (D : Algebra.DescentDatum R S T) [Module.Flat R S] :
    IsPullback (Spec.map (CommRingCat.ofHom (algebraMap S T)))
      (Spec.map (CommRingCat.ofHom (algebraMap D.descent T)))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))
      (Spec.map (CommRingCat.ofHom (algebraMap R D.descent))) :=
  have := D.isPushout
  isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout R S D.descent T)

end AlgebraicGeometry
