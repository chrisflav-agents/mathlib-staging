/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.EffectiveDescent.Affine
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Flat.Localization

/-!
# Examples of effective descent of modules, algebras and affine schemes

Usage examples (tests) for `Module.DescentDatum`, `Algebra.DescentDatum` and
`AlgebraicGeometry.isPullback_spec_descent`.
-/

noncomputable section

open Module TensorProduct CategoryTheory

/-- Descent along a field extension: an `L`-vector space with a descent datum to `k` is
`L ⊗[k]` its descended `k`-vector space. -/
example {k L V : Type*} [Field k] [Field L] [Algebra k L] [AddCommGroup V] [Module k V]
    [Module L V] [IsScalarTower k L V] (D : DescentDatum k L V) : L ⊗[k] D.descent ≃ₗ[L] V :=
  D.descentEquiv

/-- Descent along a localization, which is flat but not faithfully flat in general. -/
example {R M : Type*} [CommRing R] (s : Submonoid R) [AddCommGroup M] [Module R M]
    [Module (Localization s) M] [IsScalarTower R (Localization s) M]
    (D : DescentDatum R (Localization s) M) : IsBaseChange (Localization s) D.descent.subtype :=
  D.isBaseChange

/-- A `k`-vector space is recovered from its base change to `L` with the canonical descent
datum. -/
example {k L N : Type*} [Field k] [Field L] [Algebra k L] [AddCommGroup N] [Module k N] :
    N ≃ₗ[k] (DescentDatum.baseChange k L N).descent :=
  DescentDatum.descentBaseChangeEquiv k L N

/-- A `k`-algebra is recovered from its base change to `L` with the canonical descent datum. -/
example {k L A : Type*} [Field k] [Field L] [Algebra k L] [Ring A] [Algebra k A] :
    A ≃ₐ[k] (Algebra.DescentDatum.baseChange k L A).descent :=
  Algebra.DescentDatum.descentBaseChangeEquiv k L A

/-- An affine scheme over `Spec L` with a descent datum is the base change of an affine scheme over
`Spec k`. -/
example {k L T : Type} [Field k] [Field L] [Algebra k L] [CommRing T] [Algebra L T] [Algebra k T]
    [IsScalarTower k L T] (D : Algebra.DescentDatum k L T) :
    IsPullback (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap L T)))
      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap D.descent T)))
      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k L)))
      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k D.descent))) :=
  AlgebraicGeometry.isPullback_spec_descent D

end
