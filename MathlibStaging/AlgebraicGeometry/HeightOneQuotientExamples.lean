/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.HeightOneQuotient

/-!
# Examples: height one quotients of integral schemes

Usage examples (tests) for `MathlibStaging.AlgebraicGeometry.HeightOneQuotient` and for the
general lemmas on degrees of morphisms it uses.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Module

variable (p : ℕ) [Fact p.Prime]

variable {X : Scheme.{u}} [IsIntegral X] [CharP X.functionField p] (E : Subfield X.functionField)
  (hE : ∀ x : X.functionField, x ^ p ∈ E)

/-- The height one quotient `X / E` of an integral scheme by a subfield of the function field
containing the `p`-th powers is integral, and `X ⟶ X / E` is bijective, integral and of degree
`[k(X) : E]`. -/
example : IsIntegral (heightOneQuotient E hE) ∧
    Function.Bijective (toHeightOneQuotient E hE) ∧ IsIntegralHom (toHeightOneQuotient E hE) ∧
    (toHeightOneQuotient E hE).degree = finrank E X.functionField :=
  ⟨inferInstance, ⟨toHeightOneQuotient_injective E hE, toHeightOneQuotient_surjective E hE⟩,
    inferInstance, degree_toHeightOneQuotient E hE⟩

/-- Over a nonempty affine open `U` of `X`, the sections with germs in `E` have fraction field
`E`. -/
example {U : X.Opens} (hU : IsAffineOpen U) (h : genericPoint X ∈ U) :
    letI := (HeightOneQuotient.germ E h).toAlgebra
    IsFractionRing (HeightOneQuotient.subring E U) E :=
  HeightOneQuotient.isFractionRing_subring E hE hU h

/-- The sections with germs in `E` over `D(r)` are the localization of those over `U` away from
`r ^ p`. -/
example {U : X.Opens} (hU : IsAffineOpen U) (r : Γ(X, U)) :
    letI := ((HeightOneQuotient.presheaf E).map (homOfLE (X.basicOpen_le r)).op).hom.toAlgebra
    IsLocalization.Away ((HeightOneQuotient.frobenius E hE).app (.op U) r)
      ((HeightOneQuotient.presheaf E).obj (.op (X.basicOpen r))) :=
  HeightOneQuotient.isLocalizationAway_subring E hE hU r

/-- A morphism `g : X ⟶ Spec R` whose functions have germs in `E` factors through `X / E`. -/
example {R : CommRingCat.{u}} (g : X ⟶ Spec R)
    (hg : ∀ r, g.appTop r ∈ HeightOneQuotient.subring E ⊤) :
    toHeightOneQuotient E hE ≫ HeightOneQuotient.liftSpec E hE g hg = g :=
  HeightOneQuotient.toHeightOneQuotient_liftSpec E hE g hg

/-- **The universal property.** A morphism from `X` whose functions have germs in `E` factors
uniquely through `X ⟶ X / E`; no separatedness of the target is needed. -/
example {Y : Scheme.{u}} (g : X ⟶ Y)
    (hg : ∀ (V : Y.Opens) (s : Γ(Y, V)), g.app V s ∈ HeightOneQuotient.subring E (g ⁻¹ᵁ V))
    (f : heightOneQuotient E hE ⟶ Y) (hf : toHeightOneQuotient E hE ≫ f = g) :
    toHeightOneQuotient E hE ≫ HeightOneQuotient.lift E hE g hg = g ∧
      f = HeightOneQuotient.lift E hE g hg :=
  ⟨HeightOneQuotient.toHeightOneQuotient_lift E hE g hg,
    HeightOneQuotient.lift_unique E hE g hg f hf⟩

/-- **The structure sheaf of `X / E`.** The sections of `X / E` over `W` are exactly the sections
of `X` over the preimage of `W` with germs in `E`. -/
example (W : (heightOneQuotient E hE).Opens) :
    ((toHeightOneQuotient E hE).app W).hom.range =
      HeightOneQuotient.subring E (toHeightOneQuotient E hE ⁻¹ᵁ W) :=
  HeightOneQuotient.range_app E hE W

/-- The quotient morphism `X ⟶ X / E` is an epimorphism of schemes. -/
example : Epi (toHeightOneQuotient E hE) :=
  inferInstance

/-- Every element of `E` is a quotient of pullbacks of functions on `X / E`. -/
example {e : X.functionField} (he : e ∈ E) :
    ∃ (W : (heightOneQuotient E hE).Opens) (h : genericPoint X ∈ toHeightOneQuotient E hE ⁻¹ᵁ W)
      (s t : Γ(heightOneQuotient E hE, W)),
      X.presheaf.germ _ _ h ((toHeightOneQuotient E hE).app W s) =
        e * X.presheaf.germ _ _ h ((toHeightOneQuotient E hE).app W t) ∧
      X.presheaf.germ _ _ h ((toHeightOneQuotient E hE).app W t) ≠ 0 :=
  HeightOneQuotient.exists_germ_app_eq_mul E hE he

/-- **Recognizing the height one quotient.** A morphism `h : X ⟶ Z` whose functions have germs in
`E` and which, over an affine open cover of `Z` with affine preimages, is injective on sections
with image the sections with germs in `E` induces `X / E ≅ Z`. -/
example {Z : Scheme.{u}} (h : X ⟶ Z)
    (hh : ∀ (V : Z.Opens) (s : Γ(Z, V)), h.app V s ∈ HeightOneQuotient.subring E (h ⁻¹ᵁ V))
    {ι : Type*} (W : ι → Z.Opens) (hW : iSup W = ⊤) (hWa : ∀ i, IsAffineOpen (W i))
    (hU : ∀ i, IsAffineOpen (h ⁻¹ᵁ W i)) (hinj : ∀ i, Function.Injective (h.app (W i)))
    (hrange : ∀ i, ∀ f ∈ HeightOneQuotient.subring E (h ⁻¹ᵁ W i), ∃ s, h.app (W i) s = f) :
    IsIso (HeightOneQuotient.lift E hE h hh) :=
  HeightOneQuotient.isIso_lift E hE h hh W hW hWa hU hinj hrange

/-- Over a field, the height one quotient of a geometrically integral scheme is geometrically
integral; the quotient morphism is scheme-theoretically dominant. -/
example {k : Type u} [Field k] (q : heightOneQuotient E hE ⟶ Spec (.of k))
    [GeometricallyIntegral (toHeightOneQuotient E hE ≫ q)] :
    GeometricallyIntegral q ∧ IsSchemeTheoreticallyDominant (toHeightOneQuotient E hE) :=
  ⟨HeightOneQuotient.geometricallyIntegral E hE q, inferInstance⟩

/-- **The converse.** Functions pulled back along a morphism factoring through `X / E` have germs
in `E`, and the sections of `X / E` are sections of `X`. -/
example {Y : Scheme.{u}} (f : heightOneQuotient E hE ⟶ Y) (V : Y.Opens) (s : Γ(Y, V)) :
    (toHeightOneQuotient E hE ≫ f).app V s ∈
      HeightOneQuotient.subring E ((toHeightOneQuotient E hE ≫ f) ⁻¹ᵁ V) ∧
    Function.Injective ((toHeightOneQuotient E hE).app (f ⁻¹ᵁ V)) :=
  ⟨HeightOneQuotient.comp_app_mem_subring E hE f V s, HeightOneQuotient.app_injective E hE _⟩

/-- The quotient morphism is a homeomorphism, and `X / E` is separated (resp. proper) over any base
over which `X` is. -/
example {S : Scheme.{u}} (q : heightOneQuotient E hE ⟶ S)
    [IsSeparated (toHeightOneQuotient E hE ≫ q)] :
    IsHomeomorph (toHeightOneQuotient E hE) ∧ IsSeparated q :=
  ⟨HeightOneQuotient.isHomeomorph E hE, HeightOneQuotient.isSeparated E hE q⟩

/-- The `p`-th power map of a ring in which `p` vanishes is a ring homomorphism, also for the zero
ring. -/
example (R : Type*) [CommRing R] (h : (p : R) = 0) (x y : R) : (x + y) ^ p = x ^ p + y ^ p :=
  map_add (frobeniusOfNatCastEqZero R p h) x y

/-- Open immersions into integral schemes are dominant, of degree one. -/
example {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsOpenImmersion f] :
    IsDominant f ∧ f.degree = 1 :=
  ⟨inferInstance, f.degree_eq_one_of_isOpenImmersion⟩

/-- The degree of `Spec S ⟶ Spec R` for an extension of domains is the degree of the extension of
fraction fields. -/
example {R S : CommRingCat.{u}} [IsDomain R] [IsDomain S] (φ : R ⟶ S) [IsDominant (Spec.map φ)]
    (K L : Type*) [Field K] [Field L] [Algebra R K] [Algebra S L] [IsFractionRing R K]
    [IsFractionRing S L] [Algebra K L]
    (h : ∀ x : R, algebraMap K L (algebraMap R K x) = algebraMap S L (φ x)) :
    (Spec.map φ).degree = finrank K L :=
  degree_SpecMap_eq_finrank φ K L h
