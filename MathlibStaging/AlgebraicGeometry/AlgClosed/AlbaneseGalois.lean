/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.AlgClosed.AlbaneseTorsor
public import MathlibStaging.AlgebraicGeometry.Group.GaloisDescent

/-!
# Galois actions on Albanese varieties and base change

Let `Y` be a scheme over a field `L` with an Albanese cocycle `δ : Y ⊗ Y ⟶ A`, and let a group `G`
act on `L` and semilinearly on `Y` (`AlgebraicGeometry.Scheme.SemilinearAction`). By the
uniqueness of the Albanese variety, `G` acts semilinearly on `A`, by homomorphisms, such that `δ`
is equivariant (`AlgebraicGeometry.IsAlbaneseCocycle.galoisAction`): for `g : G`, the conjugate
of `δ` by `g` is a cocycle with values in the base change of `A` along `Spec g`, and `act g` is
the comparison morphism.

For a scheme `X` over `K` and a finite Galois extension `L/K`, this is a descent datum on the
Albanese variety `A'` of `X_L`. Its Galois descent is an abelian variety over `K`
(`MathlibStaging.AlgebraicGeometry.Group.GaloisDescent`), and the descent of the Albanese cocycle
of `X_L` is an Albanese cocycle of `X`. By uniqueness, the Albanese variety of `X` therefore
commutes with base change to `L`.

## Main results

* `AlgebraicGeometry.IsAlbaneseCocycle.galoisAction`: the Galois action on the Albanese variety,
  with `AlgebraicGeometry.IsAlbaneseCocycle.isEquivariant_galoisAction`,
  `AlgebraicGeometry.IsAlbaneseCocycle.isEquivariant_galoisAction_μ` and
  `AlgebraicGeometry.IsAlbaneseCocycle.galoisAction_unique`.
* `AlgebraicGeometry.isAlbaneseCocycle_descentCocycle`: the descent of an equivariant Albanese
  cocycle of `X_L` is an Albanese cocycle of `X`.
* `AlgebraicGeometry.IsAlbaneseCocycle.exists_isAlbaneseCocycle_of_isGaloisGroup`: if `X_L` has
  an Albanese cocycle, so has `X`, and its base change is the one of `X_L`.
* `AlgebraicGeometry.IsAlbaneseCocycle.pullback_of_isGalois`: the base change of an Albanese
  cocycle of `X` to a finite Galois extension `L` is an Albanese cocycle of `X_L`, if `X_L` has
  one.
* `AlgebraicGeometry.IsAlbaneseCocycle.isAlbaneseHom_pullback_of_isGalois`: the same for the
  Albanese morphism of `X` with a rational point.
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
  fun _ x y z ↦ by
    simpa only [Category.assoc, CartesianMonoidalCategory.lift_map_assoc] using
      hε (x ≫ r) (y ≫ r) (z ≫ r)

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
@[reassoc]
lemma tensorHom_μ_pullback_left_fst_fst (g : G) {Z W Z' W' : Over (Spec (.of L))}
    (u : Z ⟶ (Over.pullback σ[g]).obj Z') (v : W ⟶ (Over.pullback σ[g]).obj W') :
    (u ⊗ₘ v).left ≫ (Functor.LaxMonoidal.μ (Over.pullback σ[g]) Z' W').left ≫
      pullback.fst _ _ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ u.left ≫ pullback.fst _ _ := by
  rw [Over.μ_pullback_left_fst_fst, ← Over.tensorHom_left_fst_assoc]
  rfl

omit [GrpObj A] in
variable (G) in
@[reassoc]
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
    rw [Category.assoc, hv.comp_hom, reassoc_of% hu.comp_hom,
      (Scheme.SemilinearAction.spec G L).act_mul]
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

omit [GrpObj A] in
variable {G : Type*} [Group G] [MulSemiringAction G L] [Finite G] in
instance [Nonempty Y.left] [QuasiCompact Y.hom] (ρ : Y.left.SemilinearAction G Y.hom) :
    Over.IsHomAction (hδ.galoisAction ρ) :=
  ⟨hδ.isEquivariant_galoisAction_μ ρ⟩

/-- `Alb(Y)` has a stable affine cover for the Galois action. -/
lemma hasStableAffineCover_galoisAction {G : Type*} [Group G] [MulSemiringAction G L] [Finite G]
    [Nonempty Y.left] [QuasiCompact Y.hom] (ρ : Y.left.SemilinearAction G Y.hom) :
    (hδ.galoisAction ρ).HasStableAffineCover :=
  have := hδ.isAbelianVariety
  Over.hasStableAffineCover _

include hδ in
/-- Albanese cocycles can be composed with isomorphisms of abelian varieties. -/
lemma comp_iso {A' : Over (Spec (.of L))} [GrpObj A'] (e : A ≅ A') [IsMonHom e.hom] :
    IsAlbaneseCocycle (δ ≫ e.hom) where
  isAbelianVariety := have := hδ.isAbelianVariety; .of_iso A e
  isCocycle := hδ.isCocycle.comp e.hom
  existsUnique B _ _ ε hε := by
    obtain ⟨φ, ⟨_, hφ⟩, huniq⟩ := hδ.existsUnique B ε hε
    refine ⟨e.inv ≫ φ, ⟨inferInstance, by simp [hφ]⟩, fun ψ ⟨_, hψ⟩ ↦ ?_⟩
    rw [← huniq (e.hom ≫ ψ) ⟨inferInstance, by rw [← Category.assoc, hψ]⟩, Iso.inv_hom_id_assoc]

end IsAlbaneseCocycle

end AlgebraicGeometry

/-! ### Galois descent of the Albanese variety and base change -/

namespace AlgebraicGeometry

open Over Scheme.SemilinearAction

universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L] {G : Type u} [Group G]
  [MulSemiringAction G L] [IsGaloisGroup G K L] [Finite G]

set_option quotPrecheck false in
/-- Base change from `K` to `L`. -/
local notation "𝔅" => Over.pullback (specOver K L).hom


variable {X : Over (Spec (.of K))}

variable (G) in
/-- The Galois action on `X_L`, through `L`. -/
noncomputable abbrev Over.galoisBaseChange (X : Over (Spec (.of K))) :
    ((Over.pullback (specOver K L).hom).obj X).left.SemilinearAction G
      ((Over.pullback (specOver K L).hom).obj X).hom :=
  baseChange G (L := L) X.hom

omit [Finite G] in
/-- Base change of morphisms is equivariant for the Galois actions through `L`. -/
@[reassoc]
lemma Over.galoisBaseChange_act_pullback_map_left {X' : Over (Spec (.of K))} (h : X ⟶ X')
    (g : G) : (galoisBaseChange G X).act g ≫ ((Over.pullback (specOver K L).hom).map h).left =
      ((Over.pullback (specOver K L).hom).map h).left ≫ (galoisBaseChange G X').act g := by
  apply pullback.hom_ext <;> simp [Over.pullback_map_left]

omit [Finite G] in
/-- The comparison `(X ⊗ X)_L ≅ X_L ⊗ X_L` is equivariant. -/
@[reassoc]
lemma Over.galoisBaseChange_act_μIso_inv_left (g : G) :
    (galoisBaseChange G (X ⊗ X)).act g ≫ (Functor.Monoidal.μIso 𝔅 X X).inv.left =
      (Functor.Monoidal.μIso 𝔅 X X).inv.left ≫
        ((galoisBaseChange G X).prod (galoisBaseChange G X)).act g := by
  have h₁ : (Functor.Monoidal.μIso 𝔅 X X).inv.left ≫ pullback.fst _ _ =
      ((𝔅).map (fst X X)).left := by
    rw [← Over.fst_left, ← Over.comp_left]
    exact congr(($((Iso.inv_comp_eq _).mpr (Functor.Monoidal.μ_fst 𝔅 X X).symm)).left)
  have h₂ : (Functor.Monoidal.μIso 𝔅 X X).inv.left ≫ pullback.snd _ _ =
      ((𝔅).map (snd X X)).left := by
    rw [← Over.snd_left, ← Over.comp_left]
    exact congr(($((Iso.inv_comp_eq _).mpr (Functor.Monoidal.μ_snd 𝔅 X X).symm)).left)
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, prod_act_fst, h₁, reassoc_of% h₁]
    exact galoisBaseChange_act_pullback_map_left _ g
  · rw [Category.assoc, Category.assoc, prod_act_snd, h₂, reassoc_of% h₂]
    exact galoisBaseChange_act_pullback_map_left _ g

omit [Finite G] in
@[reassoc]
lemma Over.galoisBaseChange_prod_act_μ_left (g : G) :
    ((galoisBaseChange G X).prod (galoisBaseChange G X)).act g ≫
      (Functor.LaxMonoidal.μ 𝔅 X X).left =
      (Functor.LaxMonoidal.μ 𝔅 X X).left ≫ (galoisBaseChange G (X ⊗ X)).act g := by
  have h := galoisBaseChange_act_μIso_inv_left (K := K) (L := L) (X := X) g
  rw [← Functor.Monoidal.μIso_hom, ← cancel_epi (Functor.Monoidal.μIso 𝔅 X X).inv.left,
    ← reassoc_of% h, ← Over.comp_left, Iso.inv_hom_id, Over.id_left, Category.comp_id,
    ← Category.assoc, ← Over.comp_left, Iso.inv_hom_id, Over.id_left, Category.id_comp]

instance Over.nonempty_pullback_left [Nonempty X.left] : Nonempty ((𝔅).obj X).left := by
  obtain ⟨x, -⟩ := (pullback.snd X.hom (specOver K L).hom).surjective (Classical.arbitrary _)
  exact ⟨x⟩

section descent

variable {A' : Over (Spec (.of L))} [GrpObj A']
  {δ' : (Over.pullback (specOver K L).hom).obj X ⊗ (Over.pullback (specOver K L).hom).obj X ⟶ A'}
  (ρ : A'.left.SemilinearAction G A'.hom) [ρ.HasStableAffineCover]
  (hρ : ρ.IsEquivariant ((galoisBaseChange G X).prod (galoisBaseChange G X)) δ'.left)

omit [Finite G] [GrpObj A'] [ρ.HasStableAffineCover] in
include hρ in
lemma isEquivariantPoint_μIso_inv_comp :
    ρ.IsEquivariantPoint ((Functor.Monoidal.μIso 𝔅 X X).inv ≫ δ') := fun g ↦ by
  rw [Over.comp_left, galoisBaseChange_act_μIso_inv_left_assoc, hρ.act_comp g, Category.assoc]

/-- The descent `X ⊗ X ⟶ A'₀` of an equivariant `δ' : X_L ⊗ X_L ⟶ A'`. -/
noncomputable def descentCocycle : X ⊗ X ⟶ ρ.overDescent K :=
  ρ.ofCoord _ (isEquivariantPoint_μIso_inv_comp ρ hρ)

omit [GrpObj A'] in
lemma coord_descentCocycle :
    ρ.coord (descentCocycle ρ hρ) = (Functor.Monoidal.μIso 𝔅 X X).inv ≫ δ' :=
  ρ.coord_ofCoord _ _

omit [GrpObj A'] in
lemma μ_comp_pullback_map_descentCocycle :
    Functor.LaxMonoidal.μ 𝔅 X X ≫ (𝔅).map (descentCocycle ρ hρ) ≫ (ρ.baseChangeIso K).hom = δ' := by
  rw [pullback_map_comp_baseChangeIso_hom, coord_descentCocycle, ← Functor.Monoidal.μIso_hom,
    Iso.hom_inv_id_assoc]

omit [GrpObj A'] in
lemma coord_lift_comp_descentCocycle {T : Over (Spec (.of K))} (x y : T ⟶ X) :
    ρ.coord (lift x y ≫ descentCocycle ρ hρ) = lift ((𝔅).map x) ((𝔅).map y) ≫ δ' := by
  rw [coord_comp, coord_descentCocycle, ← Functor.Monoidal.lift_μ_assoc,
    ← Functor.Monoidal.μIso_hom, Iso.hom_inv_id_assoc]

variable [IsHomAction ρ]

lemma isCocycle_descentCocycle (hδ' : IsCocycle δ') : IsCocycle (descentCocycle ρ hρ) :=
  fun _ x y z ↦ ρ.coord_injective (by
    rw [coord_mul, coord_lift_comp_descentCocycle, coord_lift_comp_descentCocycle,
      coord_lift_comp_descentCocycle, hδ']) 

variable [Nonempty X.left] [QuasiCompact X.hom]

omit [Finite G] [ρ.HasStableAffineCover] [IsHomAction ρ] in
include hρ in
/-- The comparison morphism from `Alb(X_L)` to the base change of an abelian variety over `K` is
equivariant. -/
lemma act_comp_left_eq_of_isAlbaneseCocycle (hδ' : IsAlbaneseCocycle δ')
    {B : Over (Spec (.of K))} [GrpObj B] [IsAbelianVariety B] {ε : X ⊗ X ⟶ B} (hε : IsCocycle ε)
    {φ : A' ⟶ (𝔅).obj B} (hφ : δ' ≫ φ = Functor.LaxMonoidal.μ 𝔅 X X ≫ (𝔅).map ε) (g : G) :
    ρ.act g ≫ φ.left = φ.left ≫ (galoisBaseChange G B).act g := by
  have := IsAbelianVariety.pullback B (specOver K L).hom
  let u : A' ⟶ (𝔅).obj B := Over.homMk (ρ.act g ≫ φ.left ≫ (galoisBaseChange G B).act g⁻¹) (by
    rw [Category.assoc, Category.assoc]
    refine (congrArg (ρ.act g ≫ φ.left ≫ ·) ((galoisBaseChange G B).act_comp g⁻¹)).trans ?_
    rw [← Category.assoc φ.left, Over.w φ, ρ.act_comp_assoc]
    exact (congrArg (A'.hom ≫ ·) ((spec G L).act_hom_inv g)).trans (Category.comp_id _))
  have hu : δ' ≫ u = δ' ≫ φ := by
    refine Over.OverMorphism.ext ?_
    have h := congr(($hφ).left)
    rw [Over.comp_left, Over.comp_left] at h
    simp only [u, Over.comp_left, Over.homMk_left]
    rw [← Category.assoc, ← hρ.act_comp g, Category.assoc, reassoc_of% h,
      galoisBaseChange_prod_act_μ_left_assoc, galoisBaseChange_act_pullback_map_left_assoc,
      act_hom_inv, Category.comp_id]
    exact h.symm
  have hc : IsCocycle (δ' ≫ u) := by rw [hu, hφ]; exact hε.pullback _
  have h := congr(($(hδ'.eq_of_comp_eq hc (hu.trans rfl))).left ≫ (galoisBaseChange G B).act g)
  simpa only [u, Over.homMk_left, Category.assoc, act_inv_hom, Category.comp_id] using h

end descent

section descendMap

omit [Finite G] in
/-- The morphism `Z ⊗ Spec L ⟶ W` attached to a morphism `Z_L ⟶ W_L`. -/
noncomputable def Over.galoisDescMapAux {Z W : Over (Spec (.of K))}
    (c : (𝔅).obj Z ⟶ (𝔅).obj W) : Z ⊗ specOver K L ⟶ W :=
  Over.homMk (c.left ≫ pullback.fst _ _) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact (congrArg (· ≫ _) (Over.w c)).trans pullback.condition.symm)

omit [Finite G] in
lemma Over.galoisDescMapAux_invariant {Z W : Over (Spec (.of K))} (c : (𝔅).obj Z ⟶ (𝔅).obj W)
    (hc : ∀ g, (galoisBaseChange G Z).act g ≫ c.left = c.left ≫ (galoisBaseChange G W).act g)
    (g : G) : (Z ◁ galoisAct K (L := L) g) ≫ galoisDescMapAux c = galoisDescMapAux c := by
  refine Over.OverMorphism.ext ?_
  rw [Over.comp_left, whiskerLeft_galoisAct_left]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst _ _) (hc g)).trans
    ((Category.assoc _ _ _).trans (congrArg (c.left ≫ ·) (baseChange_act_fst W.hom g))))

/-- An equivariant morphism `Z_L ⟶ W_L` descends to a morphism `Z ⟶ W` over `K`
(`AlgebraicGeometry.Over.pullback_map_galoisDescMap`). -/
noncomputable def Over.galoisDescMap {Z W : Over (Spec (.of K))} (c : (𝔅).obj Z ⟶ (𝔅).obj W)
    (hc : ∀ g, (galoisBaseChange G Z).act g ≫ c.left = c.left ≫ (galoisBaseChange G W).act g) :
    Z ⟶ W :=
  galoisDesc G (galoisDescMapAux c) (galoisDescMapAux_invariant c hc)

lemma Over.pullback_map_galoisDescMap {Z W : Over (Spec (.of K))}
    (c : (𝔅).obj Z ⟶ (𝔅).obj W)
    (hc : ∀ g, (galoisBaseChange G Z).act g ≫ c.left = c.left ≫ (galoisBaseChange G W).act g) :
    (𝔅).map (galoisDescMap c hc) = c := by
  refine Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)
  · simp only [Over.pullback_map_left, pullback.lift_fst]
    exact congr(($(fst_galoisDesc (G := G) (galoisDescMapAux c)
      (galoisDescMapAux_invariant c hc))).left)
  · simp only [Over.pullback_map_left, pullback.lift_snd]
    exact (Over.w c).symm

end descendMap

section albanese

variable [Nonempty X.left] [QuasiCompact X.hom] {A' : Over (Spec (.of L))} [GrpObj A']
  {δ' : (Over.pullback (specOver K L).hom).obj X ⊗ (Over.pullback (specOver K L).hom).obj X ⟶ A'}
  (ρ : A'.left.SemilinearAction G A'.hom) [ρ.HasStableAffineCover] [IsHomAction ρ]
  (hρ : ρ.IsEquivariant ((galoisBaseChange G X).prod (galoisBaseChange G X)) δ'.left)

/-- **Galois descent of the Albanese variety.** Let `δ' : X_L ⊗ X_L ⟶ A'` be an Albanese cocycle,
equivariant for a semilinear action of `G` on `A'` by homomorphisms. Then its descent
`X ⊗ X ⟶ A'₀` is an Albanese cocycle of `X`: a cocycle `ε : X ⊗ X ⟶ B` gives a homomorphism
`A' ⟶ B_L`, which is equivariant by the uniqueness in the universal property of `δ'`, and so
descends to `A'₀ ⟶ B`. -/
theorem isAlbaneseCocycle_descentCocycle (hδ' : IsAlbaneseCocycle δ') :
    IsAlbaneseCocycle (descentCocycle ρ hρ) where
  isAbelianVariety := have := hδ'.isAbelianVariety; inferInstance
  isCocycle := isCocycle_descentCocycle ρ hρ hδ'.isCocycle
  existsUnique B _ _ ε hε := by
    have := IsAbelianVariety.pullback B (specOver K L).hom
    have hεL := hε.pullback (specOver K L).hom
    obtain ⟨φ, ⟨_, hφ⟩, -⟩ := hδ'.existsUnique _ _ hεL
    have hc (g : G) : (galoisBaseChange G (ρ.overDescent K)).act g ≫
        ((ρ.baseChangeIso K).hom ≫ φ).left =
        ((ρ.baseChangeIso K).hom ≫ φ).left ≫ (galoisBaseChange G B).act g := by
      rw [Over.comp_left, baseChangeIso_hom, ← Category.assoc, ρ.isEquivariantPoint_coord,
        Category.assoc, act_comp_left_eq_of_isAlbaneseCocycle ρ hρ hδ' hε hφ, Category.assoc]
    have hφ₀ := pullback_map_galoisDescMap _ hc
    have hδφ₀ : descentCocycle ρ hρ ≫ galoisDescMap _ hc = ε := by
      refine (𝔅).map_injective ?_
      rw [Functor.map_comp, hφ₀, ← Category.assoc, pullback_map_comp_baseChangeIso_hom,
        coord_descentCocycle, Category.assoc, hφ, ← Functor.Monoidal.μIso_hom,
        Iso.inv_hom_id_assoc]
    have : IsMonHom ((𝔅).map (galoisDescMap _ hc)) := by rw [hφ₀]; infer_instance
    have : IsMonHom (galoisDescMap _ hc) :=
      IsAbelianVariety.isMonHom_of_isMonHom_pullback_map (specOver K L).hom _
    refine ⟨galoisDescMap _ hc, ⟨inferInstance, hδφ₀⟩, fun ψ ⟨_, hψ⟩ ↦ (𝔅).map_injective ?_⟩
    have key (χ : ρ.overDescent K ⟶ B) (hχ : descentCocycle ρ hρ ≫ χ = ε) :
        δ' ≫ (ρ.baseChangeIso K).inv ≫ (𝔅).map χ =
          Functor.LaxMonoidal.μ 𝔅 X X ≫ (𝔅).map ε := by
      rw [← μ_comp_pullback_map_descentCocycle ρ hρ, Category.assoc, Category.assoc,
        Iso.hom_inv_id_assoc, ← Functor.map_comp, hχ]
    have hu := hδ'.eq_of_comp_eq (u := (ρ.baseChangeIso K).inv ≫ (𝔅).map ψ)
      (v := (ρ.baseChangeIso K).inv ≫ (𝔅).map (galoisDescMap _ hc))
      (by rw [key ψ hψ]; exact hεL) ((key ψ hψ).trans (key _ hδφ₀).symm)
    exact (cancel_epi _).mp hu

end albanese



end AlgebraicGeometry

/-! ### Base change of the Albanese variety -/

namespace AlgebraicGeometry

open Over Scheme.SemilinearAction

universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L] {X : Over (Spec (.of K))}

set_option quotPrecheck false in
/-- Base change from `K` to `L`. -/
local notation "𝔅" => Over.pullback (specOver K L).hom

section baseChange

variable [Nonempty X.left] [QuasiCompact X.hom] {A' : Over (Spec (.of L))} [GrpObj A']
  {δ' : (Over.pullback (specOver K L).hom).obj X ⊗ (Over.pullback (specOver K L).hom).obj X ⟶ A'}

/-- **Albanese cocycles descend along finite Galois extensions.** If `X_L` has an Albanese cocycle
`δ' : X_L ⊗ X_L ⟶ A'` for a finite Galois extension `L/K` with group `G`, then `X` has an Albanese
cocycle `δ : X ⊗ X ⟶ A` whose base change is `δ'`, up to an isomorphism `A_L ≅ A'` of group
schemes. `A` is the Galois descent of `A'` for the action of `G` induced by the action on `X_L`
through `L` (`AlgebraicGeometry.IsAlbaneseCocycle.galoisAction`). -/
theorem IsAlbaneseCocycle.exists_isAlbaneseCocycle_of_isGaloisGroup (G : Type u) [Group G]
    [MulSemiringAction G L] [IsGaloisGroup G K L] [Finite G] (hδ' : IsAlbaneseCocycle δ') :
    ∃ (A : Over (Spec (.of K))) (_ : GrpObj A) (δ : X ⊗ X ⟶ A) (e : (𝔅).obj A ≅ A'),
      IsAlbaneseCocycle δ ∧ IsMonHom e.hom ∧
        Functor.LaxMonoidal.μ 𝔅 X X ≫ (𝔅).map δ ≫ e.hom = δ' := by
  let ρ := hδ'.galoisAction (galoisBaseChange G X)
  have := hδ'.hasStableAffineCover_galoisAction (galoisBaseChange G X)
  have hρ := hδ'.isEquivariant_galoisAction (galoisBaseChange G X)
  exact ⟨_, inferInstance, descentCocycle ρ hρ, ρ.baseChangeIso K,
    isAlbaneseCocycle_descentCocycle ρ hρ hδ', inferInstance,
    μ_comp_pullback_map_descentCocycle ρ hρ⟩

/-- **Base change of Albanese cocycles along finite Galois extensions.** If `X_L` has an Albanese
cocycle for a finite Galois extension `L/K` with group `G`, then the base change `δ_L` of an
Albanese cocycle `δ` of `X` is an Albanese cocycle of `X_L`: by uniqueness, `δ` is the descent of
the Albanese cocycle of `X_L`
(`AlgebraicGeometry.IsAlbaneseCocycle.exists_isAlbaneseCocycle_of_isGaloisGroup`). -/
theorem IsAlbaneseCocycle.pullback_of_isGaloisGroup (G : Type u) [Group G]
    [MulSemiringAction G L] [IsGaloisGroup G K L] [Finite G] {A : Over (Spec (.of K))} [GrpObj A]
    {δ : X ⊗ X ⟶ A} (hδ : IsAlbaneseCocycle δ) (hδ' : IsAlbaneseCocycle δ') :
    IsAlbaneseCocycle (Functor.LaxMonoidal.μ 𝔅 X X ≫ (𝔅).map δ) := by
  obtain ⟨A₀, _, δ₀, e, hδ₀, _, he⟩ := hδ'.exists_isAlbaneseCocycle_of_isGaloisGroup G
  obtain ⟨i, ⟨_, hi⟩, -⟩ := hδ.existsUnique_iso hδ₀
  let j := (𝔅).mapIso i ≪≫ e
  have : IsMonHom j.hom := by
    simp only [j, Iso.trans_hom, Functor.mapIso_hom]
    infer_instance
  have hj : (Functor.LaxMonoidal.μ 𝔅 X X ≫ (𝔅).map δ) ≫ j.hom = δ' := by
    simp only [j, Iso.trans_hom, Functor.mapIso_hom, Category.assoc, ← Functor.map_comp_assoc, hi,
      he]
  have : IsMonHom j.symm.hom := inferInstanceAs (IsMonHom j.inv)
  have := hδ'.comp_iso j.symm
  rwa [Iso.symm_hom, ← hj, Category.assoc, Iso.hom_inv_id, Category.comp_id] at this

/-- **Base change of the Albanese variety along finite Galois extensions.** Let `L/K` be a finite
Galois extension such that `X_L` has an Albanese cocycle. Then the base change `δ_L` of an Albanese
cocycle `δ : X ⊗ X ⟶ A` of `X` is an Albanese cocycle of `X_L`: `A_L = Alb⁰(X_L)`. -/
theorem IsAlbaneseCocycle.pullback_of_isGalois [FiniteDimensional K L] [IsGalois K L]
    {A : Over (Spec (.of K))} [GrpObj A] {δ : X ⊗ X ⟶ A} (hδ : IsAlbaneseCocycle δ)
    (hδ' : IsAlbaneseCocycle δ') :
    IsAlbaneseCocycle (Functor.LaxMonoidal.μ 𝔅 X X ≫ (𝔅).map δ) :=
  pullback_of_isGaloisGroup Gal(L/K) hδ hδ'

omit [Nonempty X.left] in
/-- **Base change of the Albanese morphism along finite Galois extensions.** If `X` has a
rational point `x₀` and an Albanese cocycle `δ`, then the base change of the Albanese morphism
`x ↦ δ(x, x₀)` to a finite Galois extension `L` such that `X_L` has an Albanese cocycle is the
Albanese morphism of `X_L`. -/
theorem IsAlbaneseCocycle.isAlbaneseHom_pullback_of_isGalois [FiniteDimensional K L]
    [IsGalois K L] [GeometricallyIntegral X.hom] [LocallyOfFiniteType X.hom]
    {A : Over (Spec (.of K))} [GrpObj A] {δ : X ⊗ X ⟶ A} (hδ : IsAlbaneseCocycle δ)
    (hδ' : IsAlbaneseCocycle δ') (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) :
    IsAlbaneseHom ((𝔅).map (lift (𝟙 X) (toUnit X ≫ x₀) ≫ δ)) := by
  have : Nonempty X.left := ⟨x₀.left (Classical.arbitrary _)⟩
  have hL := hδ.pullback_of_isGalois hδ'
  have : GeometricallyIntegral ((𝔅).obj X).hom :=
    inferInstanceAs (GeometricallyIntegral (Limits.pullback.snd X.hom _))
  have : LocallyOfFiniteType ((𝔅).obj X).hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd X.hom _))
  have : QuasiCompact ((𝔅).obj X).hom :=
    inferInstanceAs (QuasiCompact (Limits.pullback.snd X.hom _))
  have h := hL.isAlbaneseHom (Functor.LaxMonoidal.ε 𝔅 ≫ (𝔅).map x₀)
  rw [Functor.Monoidal.toUnit_ε_assoc, ← Functor.map_comp] at h
  rw [Functor.map_comp, ← Functor.Monoidal.lift_μ, CategoryTheory.Functor.map_id, Category.assoc]
  exact h

end baseChange

end AlgebraicGeometry
