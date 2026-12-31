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
public import MathlibStaging.AlgebraicGeometry.Morphisms.Flat

/-!
-/

@[expose] public section

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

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

/-- Composing a geometrically integral morphism with an automorphism of the target (e.g. the
Frobenius of the spectrum of a perfect field) gives a geometrically integral morphism. -/
instance GeometricallyIntegral.comp_isIso (e : Y ⟶ Y) [IsIso e]
    [GeometricallyIntegral f] : GeometricallyIntegral (f ≫ e) :=
  MorphismProperty.of_isPullback (P := @GeometricallyIntegral) (f' := 𝟙 X) (g := f)
    (f := inv e) (IsPullback.of_horiz_isIso ⟨by simp⟩) ‹_›

open TensorProduct in
/-- **Geometric integrality descends along field extensions.** If the base change of
`f : X ⟶ Spec K` to a field extension `L` of `K` is geometrically integral, then so is `f`: for a
field `Ω` over `K`, the base change `X_Ω` is the image of the integral scheme `X_M`, for a field
`M` containing `Ω` and `L`, under a flat surjective morphism. -/
lemma GeometricallyIntegral.of_isPullback_spec {K L : Type u} [Field K] [Field L] [Algebra K L]
    {X X' : Scheme.{u}} {f : X ⟶ Spec (.of K)} {f' : X' ⟶ Spec (.of L)} {g : X' ⟶ X}
    (h : IsPullback g f' f (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    [GeometricallyIntegral f'] : GeometricallyIntegral f := by
  refine ⟨fun Ω _ y Z fst snd hZ ↦ ?_⟩
  obtain ⟨φ, rfl⟩ : ∃ φ, Spec.map φ = y := ⟨_, Spec.map_preimage y⟩
  let := φ.hom.toAlgebra
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (Ω ⊗[K] L)
  let := Ideal.Quotient.field m
  let ψ₁ : CommRingCat.of Ω ⟶ CommRingCat.of (Ω ⊗[K] L ⧸ m) :=
    CommRingCat.ofHom ((Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeLeftRingHom)
  let ψ₂ : CommRingCat.of L ⟶ CommRingCat.of (Ω ⊗[K] L ⧸ m) :=
    CommRingCat.ofHom ((Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeRight.toRingHom)
  have hψ : φ ≫ ψ₁ = CommRingCat.ofHom (algebraMap K L) ≫ ψ₂ := by
    ext x
    simp only [ψ₁, ψ₂, CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
      Function.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply,
      AlgHom.toRingHom_eq_ofClass, RingHom.coe_ofClass, Algebra.TensorProduct.includeRight_apply]
    congr 1
    rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    rfl
  have hsq : Spec.map ψ₁ ≫ Spec.map φ =
      Spec.map ψ₂ ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
    rw [← Spec.map_comp, ← Spec.map_comp, hψ]
  have H := (IsPullback.of_hasPullback snd (Spec.map ψ₁)).paste_horiz hZ
  rw [hsq] at H
  have w : (pullback.fst snd (Spec.map ψ₁) ≫ fst) ≫ f =
      (pullback.snd snd (Spec.map ψ₁) ≫ Spec.map ψ₂) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
    rw [H.w, Category.assoc]
  rw [← h.lift_fst _ _ w] at H
  have : IsIntegral (pullback snd (Spec.map ψ₁)) :=
    GeometricallyIntegral.geometrically_isIntegral (f := f') (Spec.map ψ₂) _ _
      (IsPullback.of_right H (h.lift_snd _ _ w) h)
  exact isIntegral_of_flat_of_surjective (pullback.fst snd (Spec.map ψ₁))

end AlgebraicGeometry
