/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.Noetherian

/-!
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty

namespace AlgebraicGeometry

universe u

variable {X Y Z : Scheme.{u}}

section comp

variable (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The composition of geometrically reduced morphisms is geometrically reduced, provided the first
one is flat and the second one is locally of finite type.

The flatness hypothesis on `f` cannot be dropped: for a field `k`, the closed immersion
`Spec k[x]/(x²) ⟶ Spec k[x]` and the structure morphism `Spec k[x] ⟶ Spec k` are geometrically
reduced (the fibres of the former are `Spec k` or empty), but their composition is not even
reduced.

TODO: remove the finiteness hypothesis on `g`. -/
lemma GeometricallyReduced.comp [GeometricallyReduced f] [GeometricallyReduced g] [Flat f]
    [LocallyOfFiniteType g] : GeometricallyReduced (f ≫ g) := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ x ↦ ?_⟩
  have : IsReduced (pullback g x) :=
    GeometricallyReduced.geometrically_isReduced _ _ _ (.of_hasPullback _ _)
  have : IsLocallyNoetherian (pullback g x) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd g x)
  have : IsReduced (pullback f (pullback.fst g x)) :=
    GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian (pullback.snd _ _)
  exact isReduced_of_isOpenImmersion (pullbackRightPullbackFstIso g x f).inv

end comp

section IsSchemeTheoreticallyDominant

variable {S : Scheme.{u}} [Subsingleton S] [IsIntegral S]

/-- Let `f : X ⟶ Y` be a quasi-compact scheme-theoretically dominant morphism, where `Y` lies over
the spectrum `S` of a field. Then the base change of `f` along a morphism `Spec K ⟶ S` from the
spectrum of a field is again scheme-theoretically dominant, and its source is the base change of
`X`. -/
lemma IsSchemeTheoreticallyDominant.pullback_snd_of_isPullback (f : X ⟶ Y) (pY : Y ⟶ S)
    [IsSchemeTheoreticallyDominant f] [QuasiCompact f] {K : Type u} [Field K]
    (y : Spec (.of K) ⟶ S) {Z : Scheme.{u}} {fst : Z ⟶ Y} {snd : Z ⟶ Spec (.of K)}
    (h : IsPullback fst snd pY y) :
    IsSchemeTheoreticallyDominant (pullback.snd f fst) ∧
      IsPullback (pullback.fst f fst) (pullback.snd f fst ≫ snd) (f ≫ pY) y := by
  have : Flat fst := MorphismProperty.of_isPullback h.flip (inferInstanceAs (Flat y))
  exact ⟨inferInstance, (IsPullback.of_hasPullback f fst).paste_vert h⟩

/-- Let `f : X ⟶ Y` be a quasi-compact scheme-theoretically dominant morphism over the spectrum `S`
of a field. If `X` is geometrically reduced over `S`, then so is `Y`. -/
lemma GeometricallyReduced.of_isSchemeTheoreticallyDominant (f : X ⟶ Y) (pY : Y ⟶ S)
    [IsSchemeTheoreticallyDominant f] [QuasiCompact f] [GeometricallyReduced (f ≫ pY)] :
    GeometricallyReduced pY := by
  refine ⟨fun K _ y Z fst snd h ↦ ?_⟩
  obtain ⟨_, h'⟩ := IsSchemeTheoreticallyDominant.pullback_snd_of_isPullback f pY y h
  have : IsReduced (pullback f fst) := GeometricallyReduced.geometrically_isReduced _ _ _ h'
  exact IsSchemeTheoreticallyDominant.isReduced (pullback.snd f fst)

end IsSchemeTheoreticallyDominant

end AlgebraicGeometry
