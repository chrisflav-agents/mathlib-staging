/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.AlgClosed.Rigidity
public import MathlibStaging.AlgebraicGeometry.Group.Abelian

/-!
# Morphisms of abelian varieties

Let `K` be an algebraically closed field. We show that every morphism `h : A ⟶ B` of abelian
varieties over `K` is a homomorphism followed by a translation. The proof applies the rigidity
lemma to `(x, y) ↦ h(x + y) - h(x) - h(y)`.

## Main results

* `AlgebraicGeometry.IsAbelianVariety.isMonHom_of_one_comp`: a morphism of abelian varieties
  mapping `0` to `0` is a homomorphism.
* `AlgebraicGeometry.IsAbelianVariety.isTranslatedHom`: every morphism of abelian varieties is a
  translated homomorphism.
* `AlgebraicGeometry.IsAbelianVariety.homMulEquiv`: the group of morphisms `A ⟶ B` is the product
  of the commutative group `homSubgroup A B` of homomorphisms and the group of `K`-points of `B`.
* `AlgebraicGeometry.IsAlbaneseHom.id`: the identity of an abelian variety is an Albanese morphism.

## References

* D. Mumford, *Abelian varieties*, §4, Corollary 1.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace AlgebraicGeometry

universe u

namespace IsAbelianVariety

variable {K : Type u} [Field K] {A B : Over (Spec (.of K))} [GrpObj A] [GrpObj B]

section homSubgroup

variable [IsAbelianVariety B]

variable (A B) in
/-- The homomorphisms from a group scheme `A` to an abelian variety `B` form a subgroup of the
commutative group `A ⟶ B` of all morphisms. -/
noncomputable def homSubgroup : Subgroup (A ⟶ B) where
  carrier := {φ | IsMonHom φ}
  one_mem' := by rw [Set.mem_ofPred, Hom.one_def]; infer_instance
  mul_mem' {φ ψ} (_ : IsMonHom φ) (_ : IsMonHom ψ) := by
    rw [Set.mem_ofPred, Hom.mul_def]; infer_instance
  inv_mem' {φ} (_ : IsMonHom φ) := by rw [Set.mem_ofPred]; infer_instance

@[simp]
lemma mem_homSubgroup {φ : A ⟶ B} : φ ∈ homSubgroup A B ↔ IsMonHom φ := Iff.rfl

/-- The homomorphisms from a group scheme to an abelian variety form a commutative group. -/
noncomputable instance : CommGroup (homSubgroup A B) := inferInstance

end homSubgroup

variable [IsAlgClosed K] [IsAbelianVariety A] [IsAbelianVariety B]

/-- A morphism of abelian varieties over an algebraically closed field that maps `0` to `0` is a
homomorphism. -/
theorem isMonHom_of_one_comp (h : A ⟶ B) (h₀ : η[A] ≫ h = η[B]) : IsMonHom h := by
  have h₁ : (1 : A ⟶ A) ≫ h = 1 := by rw [Hom.one_def, Category.assoc, h₀, ← Hom.one_def]
  -- The morphism `f(x, y) = h(x + y) - h(x) - h(y)` vanishes on `A × {0}` ...
  let f : A ⊗ A ⟶ B := μ ≫ h * (fst A A ≫ h)⁻¹ * (snd A A ≫ h)⁻¹
  have hf (a b : A ⟶ A) : lift a b ≫ f = (a * b) ≫ h * (a ≫ h)⁻¹ * (b ≫ h)⁻¹ := by
    simp only [f, comp_mul, GrpObj.comp_inv, ← Category.assoc, lift_fst, lift_snd, ← Hom.mul_def]
  have hf₀ : lift (𝟙 A) (toUnit A ≫ η[A]) ≫ f = toUnit A ≫ η[B] := by
    rw [← Hom.one_def, hf, h₁, ← Hom.one_def]
    simp
  -- ... hence it vanishes everywhere by rigidity.
  have hf₁ : f = 1 := by
    rw [eq_snd_comp_of_comp_eq_toUnit_comp f η[A] η[B] hf₀ η[A], ← Hom.one_def, hf, h₁]
    simp
  refine ⟨h₀, ?_⟩
  have : μ ≫ h = (fst A A ≫ h) * (snd A A ≫ h) := by
    rw [← mul_inv_eq_one, ← hf₁, _root_.mul_inv_rev, _root_.mul_comm (snd A A ≫ h)⁻¹,
      ← _root_.mul_assoc]
  rw [this, Hom.mul_def, lift_fst_comp_snd_comp]

lemma isMonHom_iff_one_comp (h : A ⟶ B) : IsMonHom h ↔ η[A] ≫ h = η[B] :=
  ⟨fun _ ↦ IsMonHom.one_hom h, isMonHom_of_one_comp h⟩

/-- For a morphism `h` of abelian varieties, `h - h(0)` is a homomorphism. -/
instance isMonHom_mul_inv_toUnit_comp (h : A ⟶ B) : IsMonHom (h * (toUnit A ≫ η[A] ≫ h)⁻¹) := by
  refine isMonHom_of_one_comp _ ?_
  rw [comp_mul, GrpObj.comp_inv, ← Category.assoc η[A], toUnit_unique (η[A] ≫ toUnit A) (𝟙 _),
    Category.id_comp, _root_.mul_inv_cancel, one_eq_one]

/-- **Morphisms of abelian varieties are translated homomorphisms.** Every morphism `h : A ⟶ B`
of abelian varieties over an algebraically closed field is a homomorphism followed by a
translation, namely `h = (h - h(0)) + h(0)`. -/
theorem isTranslatedHom (h : A ⟶ B) : IsTranslatedHom h :=
  ⟨_, inferInstance, η[A] ≫ h, (_root_.inv_mul_cancel_right _ _).symm⟩

variable (A B) in
/-- Every morphism of abelian varieties over an algebraically closed field is uniquely of the form
`φ + b` for a homomorphism `φ` and a `K`-point `b`. This identifies the group of morphisms
`A ⟶ B` with the product of the group of homomorphisms and the group of `K`-points of `B`. -/
noncomputable def homMulEquiv :
    (A ⟶ B) ≃* homSubgroup A B × (𝟙_ (Over (Spec (.of K))) ⟶ B) where
  toFun h := (⟨h * (toUnit A ≫ η[A] ≫ h)⁻¹, inferInstanceAs (IsMonHom _)⟩, η[A] ≫ h)
  invFun p := p.1.val * (toUnit A ≫ p.2)
  left_inv h := by simp
  right_inv p := by
    obtain ⟨⟨φ, hφ⟩, b⟩ := p
    have : IsMonHom φ := hφ
    have hb : η[A] ≫ (φ * (toUnit A ≫ b)) = b := by
      rw [comp_mul, IsMonHom.one_hom, ← Category.assoc, toUnit_unique (η[A] ≫ toUnit A) (𝟙 _),
        Category.id_comp, one_eq_one, _root_.one_mul]
    refine Prod.ext (Subtype.ext ?_) hb
    simp only [hb, _root_.mul_inv_cancel_right]
  map_mul' h k := by
    refine Prod.ext (Subtype.ext ?_) (comp_mul _ _ _)
    simp only [comp_mul, Prod.fst_mul, Subgroup.coe_mul, _root_.mul_inv_rev]
    rw [_root_.mul_comm (toUnit A ≫ η[A] ≫ k)⁻¹, _root_.mul_mul_mul_comm]

@[simp]
lemma homMulEquiv_apply_fst_coe (h : A ⟶ B) :
    ((homMulEquiv A B h).1 : A ⟶ B) = h * (toUnit A ≫ η[A] ≫ h)⁻¹ := rfl

@[simp]
lemma homMulEquiv_apply_snd (h : A ⟶ B) : (homMulEquiv A B h).2 = η[A] ≫ h := rfl

@[simp]
lemma homMulEquiv_symm_apply (p : homSubgroup A B × (𝟙_ (Over (Spec (.of K))) ⟶ B)) :
    (homMulEquiv A B).symm p = p.1 * (toUnit A ≫ p.2) := rfl

end IsAbelianVariety

variable {K : Type u} [Field K] [IsAlgClosed K] (A : Over (Spec (.of K))) [GrpObj A]
  [IsAbelianVariety A]

/-- **The Albanese variety of an abelian variety**, for morphisms: over an algebraically closed
field, the identity of an abelian variety `A` is an Albanese morphism. Every morphism `g : A ⟶ B` to
an abelian variety factors through `𝟙 A` as the translated homomorphism `g` itself. -/
theorem IsAlbaneseHom.id : IsAlbaneseHom (𝟙 A) where
  isAbelianVariety := inferInstance
  existsUnique _ _ _ g :=
    ⟨g, ⟨IsAbelianVariety.isTranslatedHom g, Category.id_comp g⟩,
      fun h hh ↦ (Category.id_comp h).symm.trans hh.2⟩

end AlgebraicGeometry
