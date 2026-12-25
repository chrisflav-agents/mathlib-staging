/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import MathlibStaging.AlgebraicGeometry.Dimension
public import MathlibStaging.AlgebraicGeometry.Group.Image

/-!
# Abelian subvarieties

Let `B` be an abelian variety over a field `K`. The abelian subvarieties of `B` we work with are
the images of homomorphisms `φ : A ⟶ B` of abelian varieties: by
`AlgebraicGeometry.Over.image.isAbelianVariety`, the scheme-theoretic image of `φ` is an abelian
variety, and its underlying set is the range of `φ`.

## Main results

* `AlgebraicGeometry.IsAbelianVariety.rangeIrreducibleCloseds`: the range of a morphism of
  abelian varieties, as an irreducible closed subset of the target.
* `AlgebraicGeometry.IsAbelianVariety.topologicalKrullDim_image_le`: the image of a homomorphism
  has at most the dimension of the source; by `topologicalKrullDim_image_le_target` it has at most
  the dimension of the target.
* `AlgebraicGeometry.IsAbelianVariety.topologicalKrullDim_tensorObj`:
  `dim (A₁ ⊗ A₂) = dim A₁ + dim A₂`.
* `AlgebraicGeometry.IsAbelianVariety.range_eq_of_range_subset`: if the range of `φ` is contained
  in the range of `ψ` and the image of `φ` has at least the dimension of the image of `ψ`, then
  the ranges agree.
* `AlgebraicGeometry.IsAbelianVariety.exists_range_eq_of_monotone`: an ascending chain of abelian
  subvarieties of `B` stabilises.
* `AlgebraicGeometry.IsAbelianVariety.sumHom`: the morphism `A₁ ⊗ A₂ ⟶ B`, `(x, y) ↦ φ₁ x * φ₂ y`,
  of two morphisms `φ₁`, `φ₂`, i.e. `fst ≫ φ₁ * snd ≫ φ₂` in the monoid `A₁ ⊗ A₂ ⟶ B`
  (`sumHom_eq_mul`). For homomorphisms to a commutative group it is a homomorphism, and its image
  is the smallest abelian subvariety containing the ranges of `φ₁` and `φ₂`
  (`range_subset_range_sumHom_left`, `range_subset_range_sumHom_right`, `range_sumHom_subset`).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace

namespace AlgebraicGeometry.IsAbelianVariety

universe u

variable {K : Type u} [Field K] {A B : Over (Spec (.of K))} [GrpObj A] [GrpObj B]
  [IsAbelianVariety A] [IsAbelianVariety B]

/-- The range of a morphism of abelian varieties, as an irreducible closed subset of the
target. -/
noncomputable def rangeIrreducibleCloseds (φ : A ⟶ B) : IrreducibleCloseds B.left where
  carrier := Set.range φ.left
  isIrreducible' := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ φ.left.continuous.continuousOn
  isClosed' := φ.left.isClosedMap.isClosed_range

@[simp]
lemma coe_rangeIrreducibleCloseds (φ : A ⟶ B) :
    (rangeIrreducibleCloseds φ : Set B.left) = Set.range φ.left :=
  rfl

/-- The image of a morphism `φ` of abelian varieties has the dimension of the range of `φ`. -/
lemma topologicalKrullDim_image_eq (φ : A ⟶ B) :
    topologicalKrullDim (Over.image φ).left = topologicalKrullDim (Set.range φ.left) := by
  rw [← Scheme.Hom.range_imageι_of_isClosed _ φ.left.isClosedMap.isClosed_range]
  exact (Over.imageι φ).left.isClosedEmbedding.isEmbedding.toHomeomorph.isHomeomorph
    |>.topologicalKrullDim_eq

/-- The image of a homomorphism of abelian varieties has at most the dimension of the source. -/
lemma topologicalKrullDim_image_le (φ : A ⟶ B) [IsMonHom φ] :
    topologicalKrullDim (Over.image φ).left ≤ topologicalKrullDim A.left := by
  have : LocallyOfFiniteType ((Over.toImage φ).left ≫ (Over.image φ).hom) := by
    rw [Over.w]; infer_instance
  exact topologicalKrullDim_le_of_isDominant (Over.toImage φ).left (Over.image φ).hom

/-- The image of a morphism of abelian varieties has at most the dimension of the target. -/
lemma topologicalKrullDim_image_le_target (φ : A ⟶ B) :
    topologicalKrullDim (Over.image φ).left ≤ topologicalKrullDim B.left := by
  rw [topologicalKrullDim_image_eq]
  exact topologicalKrullDim_subspace_le _ _

/-- The dimension of a product of abelian varieties is the sum of their dimensions. -/
lemma topologicalKrullDim_tensorObj :
    topologicalKrullDim (A ⊗ B).left = topologicalKrullDim A.left + topologicalKrullDim B.left :=
  topologicalKrullDim_pullback A.hom B.hom

/-- An abelian variety has finite dimension. -/
lemma topologicalKrullDim_ne_top : topologicalKrullDim A.left ≠ ⊤ :=
  AlgebraicGeometry.topologicalKrullDim_ne_top A.hom

variable (A) in
/-- The dimension of an abelian variety is a natural number. -/
lemma exists_topologicalKrullDim_eq :
    ∃ n : ℕ, topologicalKrullDim A.left = n := by
  have h₁ := AlgebraicGeometry.topologicalKrullDim_ne_top A.hom
  have h₂ : topologicalKrullDim A.left ≠ ⊥ := by
    rw [Ne, topologicalKrullDim, Order.krullDim_eq_bot_iff, not_isEmpty_iff]
    exact ⟨⟨⊤, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩⟩
  generalize topologicalKrullDim A.left = d at h₁ h₂
  induction d using WithBot.recBotCoe with
  | bot => exact absurd rfl h₂
  | coe d =>
    induction d using ENat.recTopCoe with
    | top => exact absurd rfl h₁
    | coe n => exact ⟨n, rfl⟩

variable {A' : Over (Spec (.of K))} [GrpObj A'] [IsAbelianVariety A']

/-- If the range of `φ` is contained in the range of `ψ` and the image of `ψ` has at most the
dimension of the image of `φ`, then `φ` and `ψ` have the same range. -/
lemma range_eq_of_range_subset (φ : A ⟶ B) (ψ : A' ⟶ B)
    (h : Set.range φ.left ⊆ Set.range ψ.left)
    (hdim : topologicalKrullDim (Over.image ψ).left ≤ topologicalKrullDim (Over.image φ).left) :
    Set.range φ.left = Set.range ψ.left := by
  rw [topologicalKrullDim_image_eq, topologicalKrullDim_image_eq] at hdim
  have := IrreducibleCloseds.eq_of_le_of_topologicalKrullDim_le
    (Z := rangeIrreducibleCloseds φ) (Z' := rangeIrreducibleCloseds ψ) h hdim
    (ne_top_of_le_ne_top (topologicalKrullDim_ne_top (A := B))
      (topologicalKrullDim_subspace_le _ _))
  exact congrArg (fun Z : IrreducibleCloseds B.left ↦ (Z : Set B.left)) this

/-- An ascending chain of abelian subvarieties of an abelian variety stabilises: if the ranges of
morphisms `φ n : A n ⟶ B` of abelian varieties increase, they are eventually constant. -/
lemma exists_range_eq_of_monotone {A : ℕ → Over (Spec (.of K))} [∀ n, GrpObj (A n)]
    [∀ n, IsAbelianVariety (A n)] (φ : ∀ n, A n ⟶ B)
    (hφ : Monotone fun n ↦ Set.range (φ n).left) :
    ∃ N, ∀ n, N ≤ n → Set.range (φ n).left = Set.range (φ N).left := by
  have := wellFoundedGT_irreducibleCloseds B.hom
  obtain ⟨N, hN⟩ := WellFoundedGT.monotone_chain_condition
    ⟨fun n ↦ rangeIrreducibleCloseds (φ n), fun _ _ h ↦ hφ h⟩
  exact ⟨N, fun n hn ↦ congrArg (fun Z : IrreducibleCloseds B.left ↦ (Z : Set B.left))
    (hN n hn).symm⟩

section sum

variable {A₁ A₂ : Over (Spec (.of K))} [GrpObj A₁] [GrpObj A₂]

/-- The sum of two morphisms `φ₁ : A₁ ⟶ B` and `φ₂ : A₂ ⟶ B` to a group object: the morphism
`A₁ ⊗ A₂ ⟶ B`, `(x, y) ↦ φ₁ x * φ₂ y`, written multiplicatively like the group law of `B`. It
equals `fst ≫ φ₁ * snd ≫ φ₂` in the monoid `A₁ ⊗ A₂ ⟶ B` (`sumHom_eq_mul`). For homomorphisms to
a commutative group, it is a homomorphism, and its image is the sum of the images of `φ₁`
and `φ₂`. -/
noncomputable def sumHom (φ₁ : A₁ ⟶ B) (φ₂ : A₂ ⟶ B) : A₁ ⊗ A₂ ⟶ B :=
  (φ₁ ⊗ₘ φ₂) ≫ μ

omit [IsAbelianVariety B] [GrpObj A₁] [GrpObj A₂] in
lemma sumHom_eq_mul (φ₁ : A₁ ⟶ B) (φ₂ : A₂ ⟶ B) :
    sumHom φ₁ φ₂ = fst A₁ A₂ ≫ φ₁ * snd A₁ A₂ ≫ φ₂ := by
  rw [Hom.mul_def, sumHom, ← lift_fst_comp_snd_comp]

instance (φ₁ : A₁ ⟶ B) (φ₂ : A₂ ⟶ B) [IsCommMonObj B] [IsMonHom φ₁] [IsMonHom φ₂] :
    IsMonHom (sumHom φ₁ φ₂) := by
  unfold sumHom; infer_instance

omit [IsAbelianVariety B] [GrpObj A₁] in
lemma range_subset_range_sumHom_left (φ₁ : A₁ ⟶ B) (φ₂ : A₂ ⟶ B) [IsMonHom φ₂] :
    Set.range φ₁.left ⊆ Set.range (sumHom φ₁ φ₂).left := by
  have : lift (𝟙 A₁) (toUnit A₁ ≫ η[A₂]) ≫ sumHom φ₁ φ₂ = φ₁ := by
    simp [sumHom, IsMonHom.one_hom]
  nth_rw 1 [← this]
  rw [Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp]
  exact Set.range_comp_subset_range _ _

omit [IsAbelianVariety B] [GrpObj A₂] in
lemma range_subset_range_sumHom_right (φ₁ : A₁ ⟶ B) (φ₂ : A₂ ⟶ B) [IsMonHom φ₁] :
    Set.range φ₂.left ⊆ Set.range (sumHom φ₁ φ₂).left := by
  have : lift (toUnit A₂ ≫ η[A₁]) (𝟙 A₂) ≫ sumHom φ₁ φ₂ = φ₂ := by
    simp [sumHom, IsMonHom.one_hom]
  nth_rw 1 [← this]
  rw [Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp]
  exact Set.range_comp_subset_range _ _

/-- **Minimality of the sum.** If the ranges of `φ₁` and `φ₂` are contained in the range of a
homomorphism `ψ`, then so is the range of `sumHom φ₁ φ₂`: both factor through the image of `ψ`,
which is a subgroup. -/
lemma range_sumHom_subset [IsAbelianVariety A₁] [IsAbelianVariety A₂] (φ₁ : A₁ ⟶ B)
    (φ₂ : A₂ ⟶ B) (ψ : A' ⟶ B) [IsMonHom ψ] (h₁ : Set.range φ₁.left ⊆ Set.range ψ.left)
    (h₂ : Set.range φ₂.left ⊆ Set.range ψ.left) :
    Set.range (sumHom φ₁ φ₂).left ⊆ Set.range ψ.left := by
  have hψ : Set.range (Over.imageι ψ).left = Set.range ψ.left :=
    Scheme.Hom.range_imageι_of_isClosed _ ψ.left.isClosedMap.isClosed_range
  rw [← hψ] at h₁ h₂ ⊢
  let l₁ := Over.imageLift ψ φ₁ (IsClosedImmersion.ker_le_ker_of_range_subset _ _ h₁)
  let l₂ := Over.imageLift ψ φ₂ (IsClosedImmersion.ker_le_ker_of_range_subset _ _ h₂)
  have : sumHom φ₁ φ₂ = sumHom l₁ l₂ ≫ Over.imageι ψ := by
    rw [sumHom, sumHom, Category.assoc, IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc,
      Over.imageLift_imageι, Over.imageLift_imageι]
  rw [this, Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp]
  exact Set.range_comp_subset_range _ _

end sum

end AlgebraicGeometry.IsAbelianVariety
