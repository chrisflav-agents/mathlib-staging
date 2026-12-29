/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import MathlibStaging.CategoryTheory.Monoidal.Cartesian.Over

/-!
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

namespace AlgebraicGeometry

instance {S : Scheme.{u}} (T U : Over S) [LocallyOfFiniteType T.hom]
    [LocallyOfFiniteType U.hom] : LocallyOfFiniteType (T ⊗ U).hom := by
  dsimp; infer_instance

end AlgebraicGeometry
