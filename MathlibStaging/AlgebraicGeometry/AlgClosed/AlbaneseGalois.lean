/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.AlgClosed.AlbaneseTorsor

/-!
# Galois actions on Albanese varieties

Let `Y` be a scheme over a field `L` with an Albanese cocycle `δ : Y ⊗ Y ⟶ A`, and let a group `G`
act on `L` and semilinearly on `Y` (`AlgebraicGeometry.Scheme.SemilinearAction`). By the
uniqueness of the Albanese variety, `G` acts semilinearly on `A`, by homomorphisms, such that `δ`
is equivariant (`AlgebraicGeometry.IsAlbaneseCocycle.galoisAction`): for `g : G`, the conjugate
of `δ` by `g` is again an Albanese cocycle, and `act g` is the comparison morphism. This is the
descent datum on `Alb(X_L)` for a scheme `X` over `K` and a finite Galois extension `L/K`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry

universe u

open Over

/-- The composite of a cocycle with `r ⊗ r` is a cocycle. -/
lemma Over.IsCocycle.tensorHom_comp {K : Type u} [Field K] {X Y B : Over (Spec (.of K))}
    [GrpObj B] {ε : X ⊗ X ⟶ B} (hε : IsCocycle ε) (r : Y ⟶ X) : IsCocycle ((r ⊗ₘ r) ≫ ε) :=
  fun _ x y z ↦ by simpa only [Category.assoc, CartesianMonoidalCategory.lift_map_assoc] using hε (x ≫ r) (y ≫ r) (z ≫ r)

namespace IsAlbaneseCocycle

variable {L : Type u} [Field L] {Y A : Over (Spec (.of L))} [GrpObj A] {δ : Y ⊗ Y ⟶ A}
  (hδ : IsAlbaneseCocycle δ)

section uniqueness

variable [Nonempty Y.left] [QuasiCompact Y.hom]

omit [GrpObj A] in
/-- Morphisms out of `Spec L` agree if they agree after composing with `Y ⟶ Spec L`. -/
lemma toUnit_cancel {B : Over (Spec (.of L))} {a b : 𝟙_ (Over (Spec (.of L))) ⟶ B}
    (h : toUnit Y ≫ a = toUnit Y ≫ b) : a = b :=
  Over.OverMorphism.ext ((cancel_epi Y.hom).mp congr(($h).left))

include hδ

/-- A morphism of abelian varieties whose composite with an Albanese cocycle is a cocycle is a
homomorphism (by rigidity). -/
lemma isMonHom_of_isCocycle_comp {B : Over (Spec (.of L))} [GrpObj B] [IsAbelianVariety B]
    (u : A ⟶ B) (hu : IsCocycle (δ ≫ u)) : IsMonHom u := by
  have := hδ.isAbelianVariety
  refine IsAbelianVariety.isMonHom_of_one_comp_of_field u (toUnit_cancel (Y := Y) ?_)
  rw [← Category.assoc, ← Hom.one_def, ← hδ.isCocycle.lift_self (𝟙 Y), Category.assoc,
    hu.lift_self, Hom.one_def]

/-- Two morphisms out of `A` that agree on an Albanese cocycle `δ` agree, if their composite with
`δ` is a cocycle. -/
lemma eq_of_comp_eq {B : Over (Spec (.of L))} [GrpObj B] [IsAbelianVariety B] {u v : A ⟶ B}
    (hc : IsCocycle (δ ≫ u)) (h : δ ≫ u = δ ≫ v) : u = v := by
  have := hδ.isMonHom_of_isCocycle_comp u hc
  have := hδ.isMonHom_of_isCocycle_comp v (h ▸ hc)
  obtain ⟨_, -, huniq⟩ := hδ.existsUnique B _ hc
  exact (huniq u ⟨inferInstance, rfl⟩).trans (huniq v ⟨inferInstance, h.symm⟩).symm

/-- An endomorphism of `A` fixing an Albanese cocycle is the identity. -/
lemma eq_id_of_comp_eq {u : A ⟶ A} (h : δ ≫ u = δ) : u = 𝟙 A :=
  have := hδ.isAbelianVariety
  hδ.eq_of_comp_eq (by rw [h]; exact hδ.isCocycle) (h.trans (Category.comp_id δ).symm)

end uniqueness

section galois

variable {G : Type*} [Group G] [MulSemiringAction G L] (ρ : Y.left.SemilinearAction G Y.hom)

set_option quotPrecheck false in
local notation "σ[" g "]" => (Scheme.SemilinearAction.spec G L).act g

omit [GrpObj A] in
variable (G) in
/-- The base change of `u : Z ⟶ Z'` along `Spec g`, composed with `Z ⟶ Z^g`: on points,
`(u ⊗ v)` followed by the comparison `Z^g ⊗ W^g ≅ (Z ⊗ W)^g`. -/
@[reassoc (attr := simp)]
lemma tensorHom_μ_pullback_left_fst_fst (g : G) {Z W Z' W' : Over (Spec (.of L))}
    (u : Z ⟶ (Over.pullback σ[g]).obj Z') (v : W ⟶ (Over.pullback σ[g]).obj W') :
    (u ⊗ₘ v).left ≫ (Functor.LaxMonoidal.μ (Over.pullback σ[g]) Z' W').left ≫
      pullback.fst _ _ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ u.left ≫ pullback.fst _ _ := by
  rw [Over.μ_pullback_left_fst_fst, ← Over.tensorHom_left_fst_assoc]
  rfl

omit [GrpObj A] in
variable (G) in
@[reassoc (attr := simp)]
lemma tensorHom_μ_pullback_left_fst_snd (g : G) {Z W Z' W' : Over (Spec (.of L))}
    (u : Z ⟶ (Over.pullback σ[g]).obj Z') (v : W ⟶ (Over.pullback σ[g]).obj W') :
    (u ⊗ₘ v).left ≫ (Functor.LaxMonoidal.μ (Over.pullback σ[g]) Z' W').left ≫
      pullback.fst _ _ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ v.left ≫ pullback.fst _ _ := by
  rw [Over.μ_pullback_left_fst_snd, ← Over.tensorHom_left_snd_assoc]
  rfl

omit [GrpObj A] in
/-- The morphism `Y ⟶ Y^g` over `Spec L` given by the semilinear automorphism `act g` of `Y`. -/
noncomputable def galoisTwist (g : G) : Y ⟶ (Over.pullback σ[g]).obj Y :=
  Over.homMk (pullback.lift (ρ.act g) Y.hom (ρ.act_comp g)) (pullback.lift_snd _ _ _)

omit [GrpObj A] in
@[reassoc (attr := simp)]
lemma galoisTwist_left_fst (g : G) :
    (galoisTwist ρ g).left ≫ pullback.fst _ _ = ρ.act g :=
  pullback.lift_fst _ _ _

variable (δ) in
/-- The conjugate `(y, y') ↦ δ(g y, g y')` of `δ` by `g`, a cocycle with values in `A^g`. -/
noncomputable def galoisCocycle (g : G) : Y ⊗ Y ⟶ (Over.pullback σ[g]).obj A :=
  (galoisTwist ρ g ⊗ₘ galoisTwist ρ g) ≫ Functor.LaxMonoidal.μ (Over.pullback σ[g]) Y Y ≫
    (Over.pullback σ[g]).map δ

omit [GrpObj A] in
lemma galoisCocycle_left_fst (g : G) :
    (galoisCocycle δ ρ g).left ≫ pullback.fst _ _ = (ρ.prod ρ).act g ≫ δ.left := by
  have : (galoisTwist ρ g ⊗ₘ galoisTwist ρ g).left ≫
      (Functor.LaxMonoidal.μ (Over.pullback σ[g]) Y Y).left ≫ pullback.fst _ _ =
      (ρ.prod ρ).act g := by
    apply pullback.hom_ext
    · simp only [Category.assoc]
      exact (tensorHom_μ_pullback_left_fst_fst G g _ _).trans (by simp)
    · simp only [Category.assoc]
      exact (tensorHom_μ_pullback_left_fst_snd G g _ _).trans (by simp)
  simp only [galoisCocycle, Over.comp_left, Category.assoc, Over.pullback_map_left,
    pullback.lift_fst]
  rw [reassoc_of% this]

include hδ in
lemma isCocycle_galoisCocycle (g : G) : IsCocycle (galoisCocycle δ ρ g) :=
  (hδ.isCocycle.pullback σ[g]).tensorHom_comp _

/-- The comparison homomorphism `A ⟶ A^g` from the universal property of `δ`, sending `δ` to its
conjugate `galoisCocycle δ ρ g`. -/
noncomputable def galoisHom (g : G) : A ⟶ (Over.pullback σ[g]).obj A :=
  have := hδ.isAbelianVariety
  have := IsAbelianVariety.pullback A σ[g]
  (hδ.existsUnique _ _ (hδ.isCocycle_galoisCocycle ρ g)).exists.choose

lemma isMonHom_galoisHom_and (g : G) :
    IsMonHom (hδ.galoisHom ρ g) ∧ δ ≫ hδ.galoisHom ρ g = galoisCocycle δ ρ g :=
  have := hδ.isAbelianVariety
  have := IsAbelianVariety.pullback A σ[g]
  (hδ.existsUnique _ _ (hδ.isCocycle_galoisCocycle ρ g)).exists.choose_spec

instance (g : G) : IsMonHom (hδ.galoisHom ρ g) :=
  (hδ.isMonHom_galoisHom_and ρ g).1

lemma comp_galoisHom (g : G) : δ ≫ hδ.galoisHom ρ g = galoisCocycle δ ρ g :=
  (hδ.isMonHom_galoisHom_and ρ g).2

/-- The semilinear automorphism of `A` over `Spec g` induced by `act g` on `Y`. -/
noncomputable def galoisAct (g : G) : A.left ⟶ A.left :=
  (hδ.galoisHom ρ g).left ≫ pullback.fst _ _

variable (δ) in
/-- A morphism `u : A ⟶ A` *is compatible with `g`* if it lies over `Spec g` and
`δ(g y, g y') = u (δ(y, y'))`. -/
structure IsGaloisCompatible (g : G) (u : A.left ⟶ A.left) : Prop where
  comp_hom : u ≫ A.hom = A.hom ≫ σ[g]
  comp_eq : δ.left ≫ u = (ρ.prod ρ).act g ≫ δ.left

lemma isGaloisCompatible_galoisAct (g : G) : IsGaloisCompatible δ ρ g (hδ.galoisAct ρ g) where
  comp_hom := by
    rw [galoisAct, Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ σ[g]) (Over.w (hδ.galoisHom ρ g))
  comp_eq := by
    rw [galoisAct, ← Category.assoc, ← Over.comp_left, comp_galoisHom, galoisCocycle_left_fst]

omit [GrpObj A] in
variable {ρ} in
lemma IsGaloisCompatible.comp {g h : G} {u v : A.left ⟶ A.left}
    (hu : IsGaloisCompatible δ ρ g u) (hv : IsGaloisCompatible δ ρ h v) :
    IsGaloisCompatible δ ρ (g * h) (u ≫ v) where
  comp_hom := by
    rw [Category.assoc, hv.comp_hom, reassoc_of% hu.comp_hom, (Scheme.SemilinearAction.spec G L).act_mul]
  comp_eq := by
    rw [reassoc_of% hu.comp_eq, hv.comp_eq, (ρ.prod ρ).act_mul, Category.assoc]

variable [Nonempty Y.left] [QuasiCompact Y.hom]

include hδ in
variable {ρ} in
lemma IsGaloisCompatible.eq_id {u : A.left ⟶ A.left} (hu : IsGaloisCompatible δ ρ 1 u) :
    u = 𝟙 A.left := by
  have hu' : u ≫ A.hom = A.hom := by
    rw [hu.comp_hom, (Scheme.SemilinearAction.spec G L).act_one, Category.comp_id]
  have := hδ.eq_id_of_comp_eq (u := Over.homMk u hu') (Over.OverMorphism.ext (by
    simp [hu.comp_eq, (ρ.prod ρ).act_one]))
  exact congr(($this).left)

include hδ in
variable {ρ} in
lemma IsGaloisCompatible.unique {g : G} {u v : A.left ⟶ A.left}
    (hu : IsGaloisCompatible δ ρ g u) (hv : IsGaloisCompatible δ ρ g v) : u = v := by
  have h₁ := (hu.comp (hδ.isGaloisCompatible_galoisAct ρ g⁻¹))
  have h₂ := ((hδ.isGaloisCompatible_galoisAct ρ g⁻¹).comp hv)
  rw [mul_inv_cancel] at h₁
  rw [inv_mul_cancel] at h₂
  rw [← Category.comp_id u, ← h₂.eq_id hδ, ← Category.assoc, h₁.eq_id hδ, Category.id_comp]

/-- **The Galois action on the Albanese variety.** A semilinear action of `G` on `Y` induces a
semilinear action on the target `A` of an Albanese cocycle `δ`, the unique one for which `δ` is
equivariant (`AlgebraicGeometry.IsAlbaneseCocycle.isEquivariant_galoisAction`); it acts by
homomorphisms (`AlgebraicGeometry.IsAlbaneseCocycle.isEquivariant_galoisAction_μ`). -/
noncomputable def galoisAction : A.left.SemilinearAction G A.hom where
  act := hδ.galoisAct ρ
  act_one := (hδ.isGaloisCompatible_galoisAct ρ 1).eq_id hδ
  act_mul g h := (hδ.isGaloisCompatible_galoisAct ρ (g * h)).unique hδ
    ((hδ.isGaloisCompatible_galoisAct ρ g).comp (hδ.isGaloisCompatible_galoisAct ρ h))
  act_comp g := (hδ.isGaloisCompatible_galoisAct ρ g).comp_hom

lemma galoisAction_act (g : G) : (hδ.galoisAction ρ).act g = hδ.galoisAct ρ g :=
  rfl

/-- `δ` is equivariant for the diagonal action on `Y ⊗ Y` and the Galois action on `A`. -/
lemma isEquivariant_galoisAction : (hδ.galoisAction ρ).IsEquivariant (ρ.prod ρ) δ.left where
  comp_over := Over.w δ
  act_comp g := (hδ.isGaloisCompatible_galoisAct ρ g).comp_eq.symm

/-- The Galois action on `A` is the unique action for which `δ` is equivariant. -/
lemma galoisAction_unique (ρ' : A.left.SemilinearAction G A.hom)
    (hρ' : ρ'.IsEquivariant (ρ.prod ρ) δ.left) : ρ' = hδ.galoisAction ρ := by
  have : ρ'.act = (hδ.galoisAction ρ).act := funext fun g ↦
    IsGaloisCompatible.unique hδ ⟨ρ'.act_comp g, (hρ'.act_comp g).symm⟩
      (hδ.isGaloisCompatible_galoisAct ρ g)
  cases ρ'
  cases this
  rfl

/-- **The Galois action is by homomorphisms**: the multiplication of `A` is equivariant. -/
lemma isEquivariant_galoisAction_μ :
    (hδ.galoisAction ρ).IsEquivariant ((hδ.galoisAction ρ).prod (hδ.galoisAction ρ)) μ[A].left where
  comp_over := Over.w μ[A]
  act_comp g := by
    have h := congr(($(IsMonHom.mul_hom (f := hδ.galoisHom ρ g))).left ≫ pullback.fst _ _)
    simp only [Over.comp_left, Category.assoc, Functor.obj.μ_def, Over.pullback_map_left,
      pullback.lift_fst] at h
    have key : ((hδ.galoisAction ρ).prod (hδ.galoisAction ρ)).act g =
        (hδ.galoisHom ρ g ⊗ₘ hδ.galoisHom ρ g).left ≫
          (Functor.LaxMonoidal.μ (Over.pullback σ[g]) A A).left ≫ pullback.fst _ _ := by
      apply pullback.hom_ext
      · simp only [Category.assoc]
        rw [tensorHom_μ_pullback_left_fst_fst]
        simp [galoisAction_act, galoisAct]
      · simp only [Category.assoc]
        rw [tensorHom_μ_pullback_left_fst_snd]
        simp [galoisAction_act, galoisAct]
    rw [key, galoisAction_act, galoisAct]
    simp only [Category.assoc]
    exact h.symm

end galois

end IsAlbaneseCocycle

end AlgebraicGeometry
