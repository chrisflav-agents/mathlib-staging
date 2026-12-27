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

Let `S` be a flat `R`-algebra and `T` a commutative `S`-algebra with a descent datum `D` relative to
`R → S` in comodule form (`Algebra.DescentDatum`). Then `Spec T` is the base change along
`Spec S ⟶ Spec R` of the affine scheme `Spec D.descent` over `Spec R`
(`AlgebraicGeometry.isPullback_spec_descent`). This is effective descent for affine schemes, with
descent data given in comodule form; for `S` faithfully flat the descended scheme is unique, see
`Algebra.DescentDatum.descentBaseChangeEquiv`.

## TODO

* Compare `Algebra.DescentDatum` with descent data for the pseudofunctor of affine schemes over
  `Spec S` in the sense of `CategoryTheory.Pseudofunctor.DescentData`, i.e. an isomorphism of the
  two pullbacks to `Spec (S ⊗[R] S)` satisfying the cocycle condition over `Spec (S ⊗[R] S ⊗[R] S)`.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {R S T : Type u} [CommRing R] [CommRing S] [Algebra R S] [CommRing T] [Algebra S T]
  [Algebra R T] [IsScalarTower R S T]

/-- **Effective descent of affine schemes along flat morphisms.** If `S` is flat over `R`, an
affine scheme `Spec T` over `Spec S` with a descent datum `D` on `T` is the base change of
`Spec D.descent` along `Spec S ⟶ Spec R`. -/
theorem isPullback_spec_descent (D : Algebra.DescentDatum R S T) [Module.Flat R S] :
    IsPullback (Spec.map (CommRingCat.ofHom (algebraMap S T)))
      (Spec.map (CommRingCat.ofHom (algebraMap D.descent T)))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))
      (Spec.map (CommRingCat.ofHom (algebraMap R D.descent))) :=
  have := D.isPushout
  isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout R S D.descent T)

end AlgebraicGeometry
