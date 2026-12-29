/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
-/

@[expose] public section

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

/-- Every base change of a morphism to the spectrum `S` of a field is flat. -/
lemma flat_fst_of_isPullback {S T Y Z : Scheme.{u}} [Subsingleton S]
    [IsIntegral S] {pY : Y ⟶ S} {y : T ⟶ S} {fst : Z ⟶ Y} {snd : Z ⟶ T}
    (h : IsPullback fst snd pY y) : Flat fst :=
  MorphismProperty.of_isPullback h.flip (inferInstanceAs (Flat y))

/-- The stalk maps of a flat morphism are injective: they are flat local homomorphisms, hence
faithfully flat. -/
lemma Flat.injective_stalkMap {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] (x : X) :
    Function.Injective (f.stalkMap x) := by
  let := (f.stalkMap x).hom.toAlgebra
  have : Module.Flat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := Flat.stalkMap f x
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  have : Module.FaithfullyFlat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    .of_flat_of_isLocalHom
  exact (RingHom.faithfullyFlat_algebraMap_iff.mpr this).injective

/-- Reducedness descends along flat surjective morphisms. -/
lemma isReduced_of_flat_of_surjective {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] [Surjective f]
    [IsReduced X] : IsReduced Y := by
  have (y : Y) : _root_.IsReduced (Y.presheaf.stalk y) := by
    obtain ⟨x, rfl⟩ := f.surjective y
    exact isReduced_of_injective (f.stalkMap x).hom (Flat.injective_stalkMap f x)
  exact isReduced_of_isReduced_stalk Y

/-- Integrality descends along flat surjective morphisms. -/
lemma isIntegral_of_flat_of_surjective {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] [Surjective f]
    [IsIntegral X] : IsIntegral Y := by
  have := isReduced_of_flat_of_surjective f
  have : IrreducibleSpace Y := f.surjective.irreducibleSpace f.continuous
  exact isIntegral_of_irreducibleSpace_of_isReduced Y

end AlgebraicGeometry
