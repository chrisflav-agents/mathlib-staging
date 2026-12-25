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

/-- The identity of a scheme is geometrically integral. -/
instance {S : Scheme} : GeometricallyIntegral (𝟙 S) := ⟨fun K _ y Z fst snd h ↦ by
  have : IsIso snd := h.isIso_snd_of_isIso
  have : Nonempty Z := ⟨inv snd (Classical.arbitrary _)⟩
  exact isIntegral_of_isOpenImmersion snd⟩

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

/-- The restriction of a geometrically integral morphism to an open subscheme is geometrically
integral, provided it is still surjective (e.g. a nonempty open subscheme of a geometrically
integral scheme over a field). -/
lemma GeometricallyIntegral.comp_of_isOpenImmersion {U : Scheme} (j : U ⟶ X)
    [IsOpenImmersion j] [GeometricallyIntegral f] [Surjective (j ≫ f)] :
    GeometricallyIntegral (j ≫ f) := by
  refine ⟨fun K _ y Z fst snd h ↦ ?_⟩
  have : IsIntegral (pullback f y) := GeometricallyIntegral.geometrically_isIntegral y
    (pullback.fst f y) (pullback.snd f y) (IsPullback.of_hasPullback f y)
  let i : Z ⟶ pullback f y := pullback.lift (fst ≫ j) snd (by rw [Category.assoc, h.w])
  have hι : IsPullback i fst (pullback.fst f y) j :=
    IsPullback.of_right (by simpa [i] using h.flip) (by simp [i])
      (IsPullback.of_hasPullback f y).flip
  have : IsOpenImmersion i := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hι.flip ‹_›
  have : Surjective snd := MorphismProperty.of_isPullback (P := @Surjective) h ‹_›
  have : Nonempty Z := ⟨(snd.surjective (Classical.arbitrary _)).choose⟩
  exact isIntegral_of_isOpenImmersion i

end AlgebraicGeometry
