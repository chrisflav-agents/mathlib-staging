/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import MathlibStaging.AlgebraicGeometry.Group.Abelian
public import MathlibStaging.AlgebraicGeometry.Morphisms.Proper
public import MathlibStaging.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import MathlibStaging.CategoryTheory.Monoidal.Cartesian.Grp
public import MathlibStaging.CategoryTheory.Monoidal.Cartesian.Over

/-!
# The image of a homomorphism of group schemes over a field

Let `φ : A ⟶ B` be a quasi-compact morphism of schemes over `S`. Its scheme-theoretic image,
viewed as a scheme over `S`, is `AlgebraicGeometry.Over.image φ`; it comes with a closed immersion
`Over.imageι φ : Over.image φ ⟶ B` and a scheme-theoretically dominant morphism
`Over.toImage φ : A ⟶ Over.image φ` that compose to `φ`.

## Main results

* `AlgebraicGeometry.Over.image.grpObj`: if `S = Spec K` for a field `K` and `φ` is a
  homomorphism of group schemes, then the group law of `B` restricts to the image of `φ`, and
  `Over.imageι φ` and `Over.toImage φ` are homomorphisms.
* `AlgebraicGeometry.Over.image.isAbelianVariety`: the image of a homomorphism of abelian
  varieties is an abelian variety.

The group law is constructed without any reducedness hypothesis: the multiplication of `B`
restricted to `image φ ⊗ image φ` factors through the closed immersion `imageι φ` because its
precomposition with `toImage φ ⊗ toImage φ` does, and `toImage φ ⊗ toImage φ` is
scheme-theoretically dominant as a composition of flat base changes of `toImage φ`. For the same
reason the image of a geometrically integral scheme is geometrically integral, so the base field is
arbitrary.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace AlgebraicGeometry.Over

universe u

section image

variable {S : Scheme.{u}} {A B : Over S} (φ : A ⟶ B)

/-- The scheme-theoretic image of a morphism `φ : A ⟶ B` of schemes over `S`, as a scheme over
`S`. It is well behaved for quasi-compact `φ`. -/
noncomputable abbrev image : Over S :=
  Over.mk (φ.left.imageι ≫ B.hom)

lemma image_hom : (image φ).hom = φ.left.imageι ≫ B.hom := rfl

/-- The closed immersion of the scheme-theoretic image of `φ : A ⟶ B` into `B`. -/
noncomputable def imageι : image φ ⟶ B :=
  Over.homMk φ.left.imageι

/-- The morphism from `A` to the scheme-theoretic image of `φ : A ⟶ B`. -/
noncomputable def toImage : A ⟶ image φ :=
  Over.homMk φ.left.toImage (by simp [image, Over.w φ])

@[reassoc (attr := simp)]
lemma toImage_imageι : toImage φ ≫ imageι φ = φ :=
  Over.OverMorphism.ext φ.left.toImage_imageι

@[simp]
lemma imageι_left : (imageι φ).left = φ.left.imageι := rfl

@[simp]
lemma toImage_left : (toImage φ).left = φ.left.toImage := rfl

instance : IsClosedImmersion (imageι φ).left :=
  inferInstanceAs (IsClosedImmersion φ.left.imageι)

instance [QuasiCompact φ.left] : QuasiCompact (toImage φ).left :=
  inferInstanceAs (QuasiCompact φ.left.toImage)

instance [QuasiCompact φ.left] : IsSchemeTheoreticallyDominant (toImage φ).left :=
  inferInstanceAs (IsSchemeTheoreticallyDominant φ.left.toImage)

instance : Mono (imageι φ) :=
  (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono φ.left.imageι))

/-- A morphism `g : W ⟶ B` over `S` whose kernel contains the kernel of the closed immersion
`imageι φ` factors through the scheme-theoretic image of `φ`. -/
noncomputable def imageLift {W : Over S} (g : W ⟶ B) (H : φ.left.imageι.ker ≤ g.left.ker) :
    W ⟶ image φ :=
  Over.homMk (IsClosedImmersion.lift φ.left.imageι g.left H) (by
    rw [image_hom, IsClosedImmersion.lift_fac_assoc, Over.w g])

@[simp]
lemma imageLift_left {W : Over S} (g : W ⟶ B) (H : φ.left.imageι.ker ≤ g.left.ker) :
    (imageLift φ g H).left = IsClosedImmersion.lift φ.left.imageι g.left H := rfl

@[reassoc (attr := simp)]
lemma imageLift_imageι {W : Over S} (g : W ⟶ B) (H : φ.left.imageι.ker ≤ g.left.ker) :
    imageLift φ g H ≫ imageι φ = g :=
  Over.OverMorphism.ext (by
    rw [Over.comp_left, imageLift_left, imageι_left, IsClosedImmersion.lift_fac])

/-- If `φ` is universally closed, then `toImage φ` is surjective, so that `imageι φ` and `φ` have
the same range. -/
instance [UniversallyClosed φ.left] : Surjective (toImage φ).left :=
  inferInstanceAs (Surjective φ.left.toImage)

/-- A morphism over `S` from a proper scheme to a separated scheme is proper. -/
instance [IsProper A.hom] [IsSeparated B.hom] : IsProper φ.left :=
  have : IsProper (φ.left ≫ B.hom) := by rw [Over.w]; infer_instance
  IsProper.of_comp φ.left B.hom

end image

section field

variable {K : Type u} [Field K]

section tensor

variable {R T U V : Over (Spec (.of K))}

instance (f : T ⟶ U) [IsSchemeTheoreticallyDominant f.left] [QuasiCompact f.left] :
    IsSchemeTheoreticallyDominant (f ▷ R).left :=
  IsSchemeTheoreticallyDominant.of_isPullback (Over.isPullback_whiskerRight_left f).flip

instance (f : T ⟶ U) [IsSchemeTheoreticallyDominant f.left] [QuasiCompact f.left] :
    IsSchemeTheoreticallyDominant (R ◁ f).left :=
  IsSchemeTheoreticallyDominant.of_isPullback (Over.isPullback_whiskerLeft_left f).flip

instance (f : T ⟶ U) [QuasiCompact f.left] : QuasiCompact (f ▷ R).left :=
  MorphismProperty.of_isPullback (Over.isPullback_whiskerRight_left f).flip ‹_›

instance (f : T ⟶ U) [QuasiCompact f.left] : QuasiCompact (R ◁ f).left :=
  MorphismProperty.of_isPullback (Over.isPullback_whiskerLeft_left f).flip ‹_›

instance (f : T ⟶ U) [Surjective f.left] : Surjective (f ▷ R).left :=
  MorphismProperty.of_isPullback (Over.isPullback_whiskerRight_left f).flip ‹_›

instance (f : T ⟶ U) [Surjective f.left] : Surjective (R ◁ f).left :=
  MorphismProperty.of_isPullback (Over.isPullback_whiskerLeft_left f).flip ‹_›

/-- Over a field, the product of two quasi-compact scheme-theoretically dominant morphisms is
scheme-theoretically dominant. -/
instance (f : T ⟶ U) (g : R ⟶ V) [IsSchemeTheoreticallyDominant f.left] [QuasiCompact f.left]
    [IsSchemeTheoreticallyDominant g.left] [QuasiCompact g.left] :
    IsSchemeTheoreticallyDominant (f ⊗ₘ g).left := by
  rw [tensorHom_def, Over.comp_left]
  infer_instance

instance (f : T ⟶ U) (g : R ⟶ V) [QuasiCompact f.left] [QuasiCompact g.left] :
    QuasiCompact (f ⊗ₘ g).left := by
  rw [tensorHom_def, Over.comp_left]
  infer_instance

/-- The product of two surjective morphisms is surjective, since surjectivity is stable under base
change. -/
instance (f : T ⟶ U) (g : R ⟶ V) [Surjective f.left] [Surjective g.left] :
    Surjective (f ⊗ₘ g).left := by
  rw [tensorHom_def, Over.comp_left]
  infer_instance

end tensor

section grp

variable {A B : Over (Spec (.of K))} [GrpObj A] [GrpObj B] (φ : A ⟶ B) [IsMonHom φ]
  [QuasiCompact φ.left]

/-- The multiplication of the image of a homomorphism `φ : A ⟶ B` of group schemes over a field:
the restriction of the multiplication of `B`. -/
noncomputable def image.mul : image φ ⊗ image φ ⟶ image φ :=
  imageLift φ ((imageι φ ⊗ₘ imageι φ) ≫ μ)
    (IsClosedImmersion.ker_le_ker_of_comp_eq _ (toImage φ ⊗ₘ toImage φ).left _
      (μ[A] ≫ toImage φ).left (by
        rw [← imageι_left, ← Over.comp_left, ← Over.comp_left]
        congr 1
        simp [IsMonHom.mul_hom]))

/-- The inverse of the image of a homomorphism `φ : A ⟶ B` of group schemes over a field: the
restriction of the inverse of `B`. -/
noncomputable def image.inv : image φ ⟶ image φ :=
  imageLift φ (imageι φ ≫ ι[B])
    (IsClosedImmersion.ker_le_ker_of_comp_eq _ (toImage φ).left _ (ι[A] ≫ toImage φ).left (by
      rw [← imageι_left, ← Over.comp_left, ← Over.comp_left]
      congr 1
      simp [GrpObj.inv_hom]))

omit [QuasiCompact φ.left] in
lemma image.one_imageι : (η[A] ≫ toImage φ) ≫ imageι φ = η[B] := by
  simp [IsMonHom.one_hom]

@[reassoc (attr := simp)]
lemma image.mul_imageι : image.mul φ ≫ imageι φ = (imageι φ ⊗ₘ imageι φ) ≫ μ := by
  simp [image.mul]

@[reassoc (attr := simp)]
lemma image.inv_imageι : image.inv φ ≫ imageι φ = imageι φ ≫ ι[B] := by
  simp [image.inv]

/-- The group law of `B` restricts to the scheme-theoretic image of a homomorphism
`φ : A ⟶ B` of group schemes over a field. -/
noncomputable instance image.grpObj : GrpObj (image φ) :=
  GrpObj.ofMono (imageι φ) (η[A] ≫ toImage φ) (image.mul φ) (image.inv φ)
    (image.one_imageι φ) (image.mul_imageι φ) (image.inv_imageι φ)

/-- The closed immersion of the image of a homomorphism into the target is a homomorphism. -/
instance : IsMonHom (imageι φ) :=
  GrpObj.isMonHom_ofMono _ _ _ _ (image.one_imageι φ) (image.mul_imageι φ) (image.inv_imageι φ)

/-- The morphism from the source of a homomorphism onto its image is a homomorphism. -/
instance : IsMonHom (toImage φ) where
  one_hom := rfl
  mul_hom := by
    rw [← cancel_mono (imageι φ)]
    simp [IsMonHom.mul_hom]

end grp

section abelian

variable {A B : Over (Spec (.of K))} [GrpObj A] [GrpObj B] [IsAbelianVariety A]
  [IsAbelianVariety B] (φ : A ⟶ B) [IsMonHom φ]

/-- The image of a homomorphism of abelian varieties is an abelian variety. The base field is
arbitrary: geometric integrality passes to the image because `toImage φ` is scheme-theoretically
dominant (`GeometricallyIntegral.of_isSchemeTheoreticallyDominant`). -/
instance image.isAbelianVariety : IsAbelianVariety (image φ) where
  isProper := by rw [image_hom]; infer_instance
  geometricallyIntegral :=
    have : GeometricallyIntegral ((toImage φ).left ≫ (image φ).hom) := by
      rw [Over.w]; infer_instance
    GeometricallyIntegral.of_isSchemeTheoreticallyDominant (toImage φ).left _

omit [IsMonHom φ] in
/-- The morphism from an abelian variety onto the image of a homomorphism is surjective (`φ` is
proper, so its range is closed), so that the image of `φ` has the same underlying set as the
range of `φ`. -/
lemma surjective_toImage : Surjective (toImage φ).left :=
  inferInstance

omit [IsMonHom φ] in
/-- The square `toImage φ ⊗ toImage φ` of the morphism onto the image is surjective as well, since
surjectivity is stable under base change. -/
lemma surjective_toImage_tensorHom : Surjective (toImage φ ⊗ₘ toImage φ).left :=
  inferInstance

end abelian

end field


end AlgebraicGeometry.Over
