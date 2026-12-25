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

Let `K` be an algebraically closed field. We show that every morphism `h : A ⟶ B` from an
abelian variety to a separated group scheme locally of finite type over `K` is a homomorphism
followed by a translation. The proof applies the rigidity lemma to
`(x, y) ↦ h(x + y) · h(y)⁻¹ · h(x)⁻¹`. As a consequence, the factorisations through a pointed
Albanese map are homomorphisms.

## Main results

* `AlgebraicGeometry.IsAbelianVariety.isMonHom_of_one_comp`: a morphism from an abelian variety
  to a separated group scheme locally of finite type mapping `1` to `1` is a homomorphism.
* `AlgebraicGeometry.IsAbelianVariety.isTranslatedHom`: every such morphism is a translated
  homomorphism.
* `AlgebraicGeometry.IsAbelianVariety.homMulEquiv`: the group of morphisms `A ⟶ B` is the product
  of the commutative group `homSubgroup A B` of homomorphisms and the group of `K`-points of `B`.
* `AlgebraicGeometry.IsAlbaneseHom.id`: the identity of an abelian variety is an Albanese morphism.
* `AlgebraicGeometry.IsAlbaneseMap.existsUnique_isMonHom`: if an Albanese map `α` sends a
  `K`-point `x₀` of its domain to `1`, then every rational map `g` to an abelian variety with
  `g(x₀) = 1` factors through `α` via a unique homomorphism.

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

variable [IsCommMonObj B]

variable (A B) in
/-- The homomorphisms from a group scheme `A` to a commutative group scheme `B` form a subgroup
of the commutative group `A ⟶ B` of all morphisms. In particular they form a commutative group
(`Subgroup.toCommGroup`). -/
noncomputable def homSubgroup : Subgroup (A ⟶ B) where
  carrier := {φ | IsMonHom φ}
  one_mem' := by rw [Set.mem_ofPred, Hom.one_def]; infer_instance
  mul_mem' {φ ψ} (_ : IsMonHom φ) (_ : IsMonHom ψ) := by
    rw [Set.mem_ofPred, Hom.mul_def]; infer_instance
  inv_mem' {φ} (_ : IsMonHom φ) := by rw [Set.mem_ofPred]; infer_instance

@[simp]
lemma mem_homSubgroup {φ : A ⟶ B} : φ ∈ homSubgroup A B ↔ IsMonHom φ := Iff.rfl

end homSubgroup

section isTranslatedHom

variable [IsAlgClosed K] [IsAbelianVariety A] [IsSeparated B.hom] [LocallyOfFiniteType B.hom]

/-- A morphism from an abelian variety to a separated group scheme locally of finite type over an
algebraically closed field that maps `1` to `1` is a homomorphism. The target need not be
commutative. -/
theorem isMonHom_of_one_comp (h : A ⟶ B) (h₀ : η[A] ≫ h = η[B]) : IsMonHom h := by
  have h₁ : (1 : A ⟶ A) ≫ h = 1 := by rw [Hom.one_def, Category.assoc, h₀, ← Hom.one_def]
  -- The morphism `f(x, y) = h(x + y) · h(y)⁻¹ · h(x)⁻¹` is trivial on `A × {1}` ...
  let f : A ⊗ A ⟶ B := μ ≫ h * (snd A A ≫ h)⁻¹ * (fst A A ≫ h)⁻¹
  have hf (a b : A ⟶ A) : lift a b ≫ f = (a * b) ≫ h * (b ≫ h)⁻¹ * (a ≫ h)⁻¹ := by
    simp only [f, comp_mul, GrpObj.comp_inv, ← Category.assoc, lift_fst, lift_snd, ← Hom.mul_def]
  have hf₀ : lift (𝟙 A) (toUnit A ≫ η[A]) ≫ f = toUnit A ≫ η[B] := by
    rw [← Hom.one_def, hf, h₁, ← Hom.one_def]
    simp
  -- ... hence it is trivial everywhere by rigidity.
  have hf₁ : f = 1 := by
    rw [eq_snd_comp_of_comp_eq_toUnit_comp f η[A] η[B] hf₀ η[A], ← Hom.one_def, hf, h₁]
    simp
  refine ⟨h₀, ?_⟩
  have : μ ≫ h = (fst A A ≫ h) * (snd A A ≫ h) := by
    rw [← mul_inv_eq_one, _root_.mul_inv_rev, ← _root_.mul_assoc]
    exact hf₁
  rw [this, Hom.mul_def, lift_fst_comp_snd_comp]

lemma isMonHom_iff_one_comp (h : A ⟶ B) : IsMonHom h ↔ η[A] ≫ h = η[B] :=
  ⟨fun _ ↦ IsMonHom.one_hom h, isMonHom_of_one_comp h⟩

/-- For a morphism `h` from an abelian variety to a separated group scheme locally of finite type,
`h · h(1)⁻¹` is a homomorphism. -/
instance isMonHom_mul_inv_toUnit_comp (h : A ⟶ B) : IsMonHom (h * (toUnit A ≫ η[A] ≫ h)⁻¹) := by
  refine isMonHom_of_one_comp _ ?_
  rw [comp_mul, GrpObj.comp_inv, ← Category.assoc η[A], toUnit_unique (η[A] ≫ toUnit A) (𝟙 _),
    Category.id_comp, _root_.mul_inv_cancel, one_eq_one]

/-- **Morphisms of abelian varieties are translated homomorphisms.** Every morphism `h : A ⟶ B`
from an abelian variety to a separated group scheme locally of finite type over an algebraically
closed field is a homomorphism followed by a translation, namely `h = (h · h(1)⁻¹) · h(1)`. -/
theorem isTranslatedHom (h : A ⟶ B) : IsTranslatedHom h :=
  ⟨_, inferInstance, η[A] ≫ h, (_root_.inv_mul_cancel_right _ _).symm⟩

end isTranslatedHom

variable [IsAlgClosed K] [IsAbelianVariety A] [IsAbelianVariety B]

variable (A B) in
/-- Every morphism of abelian varieties over an algebraically closed field is uniquely of the form
`φ * b` (written additively, `φ + b`) for a homomorphism `φ` and a `K`-point `b`. This identifies
the group of morphisms `A ⟶ B` with the product of the group of homomorphisms and the group of
`K`-points of `B`. -/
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

namespace IsAlbaneseMap

/-! ### The pointed universal property -/

variable {A} {X : Over (Spec (.of K))} [IsReduced X.left] {α : X.left.RationalMap A.left}
  (hα : IsAlbaneseMap X A α) (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X)
  (hx₀ : Set.range x₀.left ⊆ α.domain)
include hα

/-- **The pointed Albanese property.** Let `α` be an Albanese map that sends a `K`-point `x₀` of
its domain of definition to `1`. If a rational map `g` to an abelian variety sends `x₀` to `1`,
then the translated homomorphism through which `g` factors is a homomorphism. -/
theorem isMonHom_desc (hα₀ : α.eval x₀.left hx₀ = η[A].left)
    (B : Over (Spec (.of K))) [GrpObj B] [IsAbelianVariety B] (g : X.left.RationalMap B.left)
    [g.IsOver X.hom B.hom] (hg : Set.range x₀.left ⊆ g.domain)
    (hg₀ : g.eval x₀.left hg = η[B].left) : IsMonHom (hα.desc B g) := by
  rw [IsAbelianVariety.isMonHom_iff_one_comp]
  refine Over.OverMorphism.ext ?_
  rw [Over.comp_left, ← hα₀, ← α.eval_compHom _ _ _
    (hx₀.trans (SetLike.coe_subset_coe.mpr (α.domain_le_domain_compHom _))), ← hg₀]
  exact Scheme.RationalMap.eval_congr (hα.compHom_desc B g) _ _ _

/-- **The pointed Albanese property.** Let `α` be an Albanese map that sends a `K`-point `x₀` of
its domain of definition to `1`. Every rational map `g` to an abelian variety that sends `x₀`
to `1` factors as `g = h ∘ α` for a unique homomorphism `h`. -/
theorem existsUnique_isMonHom (hα₀ : α.eval x₀.left hx₀ = η[A].left)
    (B : Over (Spec (.of K))) [GrpObj B] [IsAbelianVariety B] (g : X.left.RationalMap B.left)
    [g.IsOver X.hom B.hom] (hg : Set.range x₀.left ⊆ g.domain)
    (hg₀ : g.eval x₀.left hg = η[B].left) :
    ∃! h : A ⟶ B, IsMonHom h ∧ α.compHom h.left = g :=
  ⟨hα.desc B g, ⟨hα.isMonHom_desc x₀ hx₀ hα₀ B g hg hg₀, hα.compHom_desc B g⟩,
    fun h ⟨_, hh⟩ ↦ hα.eq_desc (.of_isMonHom h) hh⟩

omit [IsAlgClosed K] in
/-- An Albanese map can be normalised to send a given `K`-point `x₀` of its domain to `1`: if
`α(x₀) = a₀`, then `α` followed by the translation by `a₀⁻¹` is an Albanese map sending `x₀`
to `1`. -/
theorem translate (a₀ : 𝟙_ (Over (Spec (.of K))) ⟶ A) (ha₀ : α.eval x₀.left hx₀ = a₀.left) :
    IsAlbaneseMap X A (α.compHom (translationIso a₀⁻¹).hom.left) ∧
      (α.compHom (translationIso a₀⁻¹).hom.left).eval x₀.left
        (hx₀.trans (SetLike.coe_subset_coe.mpr (α.domain_le_domain_compHom _))) =
        η[A].left := by
  refine ⟨hα.of_iso _ (IsTranslatedHom.translationIso_hom _), ?_⟩
  rw [α.eval_compHom _ _ hx₀, ha₀, ← Over.comp_left, translationIso_hom, comp_mul,
    Category.comp_id, ← Category.assoc, toUnit_unique (a₀ ≫ toUnit A) (𝟙 _), Category.id_comp,
    _root_.mul_inv_cancel, one_eq_one]

end IsAlbaneseMap

end AlgebraicGeometry
