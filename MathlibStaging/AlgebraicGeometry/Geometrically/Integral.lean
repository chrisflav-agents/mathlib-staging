/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import MathlibStaging.AlgebraicGeometry.Geometrically.Irreducible
public import MathlibStaging.AlgebraicGeometry.Geometrically.Reduced

/-!
-/

@[expose] public section

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {X Y Z : Scheme} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The composition of geometrically integral morphisms is geometrically integral, provided the
first one is flat and both are universally open, and the second one is locally of finite type.
This applies for example to morphisms locally of finite type over a field. -/
lemma GeometricallyIntegral.comp [GeometricallyIntegral f] [GeometricallyIntegral g] [Flat f]
    [UniversallyOpen f] [UniversallyOpen g] [LocallyOfFiniteType g] :
    GeometricallyIntegral (f ≫ g) :=
  have := GeometricallyReduced.comp f g
  have := GeometricallyIrreducible.comp f g
  .of_geometricallyReduced_of_geometricallyIrreducible _

/-- Let `f : X ⟶ Y` be a quasi-compact scheme-theoretically dominant morphism over the spectrum `S`
of a field. If `X` is geometrically integral over `S`, then so is `Y`. -/
lemma GeometricallyIntegral.of_isSchemeTheoreticallyDominant {S : Scheme} [Subsingleton S]
    [IsIntegral S] (f : X ⟶ Y) (pY : Y ⟶ S) [IsSchemeTheoreticallyDominant f] [QuasiCompact f]
    [GeometricallyIntegral (f ≫ pY)] : GeometricallyIntegral pY :=
  have := GeometricallyReduced.of_isSchemeTheoreticallyDominant f pY
  have := GeometricallyIrreducible.of_isSchemeTheoreticallyDominant f pY
  .of_geometricallyReduced_of_geometricallyIrreducible _

end AlgebraicGeometry
