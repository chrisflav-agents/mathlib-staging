/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.Noetherian
public import MathlibStaging.AlgebraicGeometry.Morphisms.Flat
public import MathlibStaging.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced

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

instance [IsOpenImmersion f] [GeometricallyReduced g] : GeometricallyReduced (f ≫ g) := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ x ↦ ?_⟩
  have : IsReduced (pullback g x) :=
    GeometricallyReduced.geometrically_isReduced _ _ _ (.of_hasPullback _ _)
  exact isReduced_of_isOpenImmersion
    ((pullbackRightPullbackFstIso g x f).inv ≫ pullback.snd f (pullback.fst g x))

end comp

section Affine

open TensorProduct

/-- If `Spec A` is geometrically reduced over the spectrum of a field `K`, then `A` is a
geometrically reduced `K`-algebra. -/
lemma GeometricallyReduced.isGeometricallyReduced {K A : Type u} [Field K] [CommRing A]
    [Algebra K A] [GeometricallyReduced (Spec.map (CommRingCat.ofHom (algebraMap K A)))] :
    Algebra.IsGeometricallyReduced K A := by
  rw [Algebra.isGeometricallyReduced_field_iff]
  have : IsReduced (pullback (Spec.map (CommRingCat.ofHom (algebraMap K A)))
      (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))) :=
    GeometricallyReduced.geometrically_isReduced _ _ _ (.of_hasPullback _ _)
  have : IsReduced (Spec (.of (A ⊗[K] AlgebraicClosure K))) :=
    isReduced_of_isOpenImmersion (pullbackSpecIso K A (AlgebraicClosure K)).inv
  have := (affine_isReduced_iff _).mp this
  exact isReduced_of_injective (Algebra.TensorProduct.comm K (AlgebraicClosure K) A).toRingHom
    (Algebra.TensorProduct.comm K (AlgebraicClosure K) A).injective

/-- Let `X` be geometrically reduced over a field `K`. Then the sections of `X` over an affine open
form a geometrically reduced `K`-algebra. -/
lemma IsAffineOpen.isGeometricallyReduced {K : Type u} [Field K] (f : X ⟶ Spec (.of K))
    [GeometricallyReduced f] {V : X.Opens} (hV : IsAffineOpen V) :
    letI := ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appLE ⊤ V le_top).hom.toAlgebra
    Algebra.IsGeometricallyReduced K Γ(X, V) := by
  let := ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appLE ⊤ V le_top).hom.toAlgebra
  have : hV.fromSpec ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K Γ(X, V))) := by
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hV le_top,
      IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
    rfl
  have : GeometricallyReduced (Spec.map (CommRingCat.ofHom (algebraMap K Γ(X, V)))) :=
    this ▸ inferInstance
  exact GeometricallyReduced.isGeometricallyReduced

end Affine

section IsSchemeTheoreticallyDominant

variable {S : Scheme.{u}} [Subsingleton S] [IsIntegral S]

/-- Let `f : X ⟶ Y` be a quasi-compact scheme-theoretically dominant morphism over the spectrum `S`
of a field. If `X` is geometrically reduced over `S`, then so is `Y`. -/
lemma GeometricallyReduced.of_isSchemeTheoreticallyDominant (f : X ⟶ Y) (pY : Y ⟶ S)
    [IsSchemeTheoreticallyDominant f] [QuasiCompact f] [GeometricallyReduced (f ≫ pY)] :
    GeometricallyReduced pY := by
  refine ⟨fun K _ y Z fst snd h ↦ ?_⟩
  have := flat_fst_of_isPullback h
  have h' := (IsPullback.of_hasPullback f fst).paste_vert h
  have : IsReduced (pullback f fst) := GeometricallyReduced.geometrically_isReduced _ _ _ h'
  exact IsSchemeTheoreticallyDominant.isReduced (pullback.snd f fst)

end IsSchemeTheoreticallyDominant

end AlgebraicGeometry
