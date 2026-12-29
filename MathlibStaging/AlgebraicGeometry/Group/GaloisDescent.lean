/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.Group.Twist
public import MathlibStaging.AlgebraicGeometry.Morphisms.FlatDescent

/-!
# Galois descent of group schemes

Let `L/K` be a finite Galois extension with Galois group `G` (`IsGaloisGroup G K L`) and `A` a
group scheme over `L` with a semilinear action `ρ` of `G` by homomorphisms
(`AlgebraicGeometry.Over.IsHomAction`) and a stable affine cover. Then the descent
`ρ.overDescent K` of `A` is a group scheme over `K` whose base change to `L` is `A`, as a group
scheme (`AlgebraicGeometry.Scheme.SemilinearAction.baseChangeIso`).

The group structure comes from the points: a point `p : Z ⟶ ρ.overDescent K` is the same as an
equivariant point `Z_L ⟶ A` over `L`, its *coordinate*
(`AlgebraicGeometry.Scheme.SemilinearAction.coord`), and the equivariant points form a subgroup
of the group of all points `Z_L ⟶ A`, since `G` acts by homomorphisms. So the presheaf of points
of the descent is a presheaf of groups, and `GrpObj.ofRepresentableBy` applies.

## Main definitions and results

* `AlgebraicGeometry.Scheme.SemilinearAction.overDescent`: the descent, as a scheme over `K`.
* `AlgebraicGeometry.Scheme.SemilinearAction.coord`: the coordinate of a point of the descent,
  and `AlgebraicGeometry.Scheme.SemilinearAction.pointsEquiv`: points of the descent are
  equivariant points of `A`.
* `AlgebraicGeometry.Scheme.SemilinearAction.instGrpObjOverDescent`: the group structure, with
  `AlgebraicGeometry.Scheme.SemilinearAction.coord_mul`.
* `AlgebraicGeometry.Scheme.SemilinearAction.baseChangeIso`: the base change of the descent is
  `A`, by a homomorphism.
* `AlgebraicGeometry.Scheme.SemilinearAction.instIsAbelianVarietyOverDescent`: the descent of an
  abelian variety is an abelian variety.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry

universe u

namespace Over

variable {L : Type u} [CommRing L] {G : Type*} [Group G] [MulSemiringAction G L]

/-- A semilinear action on a group scheme `A` over `Spec L` *acts by homomorphisms* if the
multiplication of `A` is equivariant for the diagonal action on `A ⊗ A`. -/
class IsHomAction {A : Over (Spec (.of L))} [GrpObj A] (ρ : A.left.SemilinearAction G A.hom) :
    Prop where
  isEquivariant_μ : ρ.IsEquivariant (ρ.prod ρ) μ[A].left

end Over

namespace Scheme.SemilinearAction

open Over

variable {K L : Type u} [Field K] [Field L] [Algebra K L] {G : Type u} [Group G]
  [MulSemiringAction G L] [IsGaloisGroup G K L] [Finite G] {A : Over (Spec (.of L))}
  (ρ : A.left.SemilinearAction G A.hom) [ρ.HasStableAffineCover]

variable (K) in
/-- The Galois descent of `A`, as a scheme over `K`. -/
noncomputable abbrev overDescent : Over (Spec (.of K)) :=
  Over.mk (ρ.descentToSpec K)

set_option quotPrecheck false in
/-- Base change from `K` to `L`. -/
local notation "⟦" Z "⟧ᴸ" => (Over.pullback (specOver K L).hom).obj Z

omit [ρ.HasStableAffineCover] in
lemma overDescent_hom : (ρ.overDescent K).hom = ρ.descentToSpec K :=
  rfl

variable {Z : Over (Spec (.of K))}

/-- A point `c : Z_L ⟶ A` is *equivariant* for the action of `G` on `Z_L` through `L`. -/
def IsEquivariantPoint (c : ⟦Z⟧ᴸ ⟶ A) : Prop :=
  ∀ g : G, (baseChange G (L := L) Z.hom).act g ≫ c.left = c.left ≫ ρ.act g

/-- The *coordinate* of a point `p : Z ⟶ ρ.overDescent K`: the unique point `c : Z_L ⟶ A` lifting
`p` (`AlgebraicGeometry.Scheme.SemilinearAction.eq_coord_iff`). -/
noncomputable def coord (p : Z ⟶ ρ.overDescent K) : ⟦Z⟧ᴸ ⟶ A :=
  Over.homMk ((ρ.isPullback_toDescent K).lift (pullback.fst _ _ ≫ p.left) (pullback.snd _ _)
    (by rw [Category.assoc, ← overDescent_hom, Over.w p]; exact pullback.condition))
    (IsPullback.lift_snd _ _ _ _)

@[reassoc (attr := simp)]
lemma coord_left_toDescent (p : Z ⟶ ρ.overDescent K) :
    (ρ.coord p).left ≫ ρ.toDescent K = pullback.fst _ _ ≫ p.left :=
  IsPullback.lift_fst _ _ _ _

/-- The coordinate of `p` is the unique point of `A` over `Z_L` lifting `p`. -/
lemma eq_coord_iff (p : Z ⟶ ρ.overDescent K) (c : ⟦Z⟧ᴸ ⟶ A) :
    c = ρ.coord p ↔ c.left ≫ ρ.toDescent K = pullback.fst _ _ ≫ p.left := by
  refine ⟨fun h ↦ h ▸ ρ.coord_left_toDescent p, fun h ↦ Over.OverMorphism.ext ?_⟩
  refine (ρ.isPullback_toDescent K).hom_ext ?_ ?_
  · rw [h, coord_left_toDescent]
  · exact (Over.w c).trans (Over.w (ρ.coord p)).symm

lemma coord_injective : Function.Injective (ρ.coord (Z := Z)) := fun p q h ↦ by
  have h' := (ρ.coord_left_toDescent p).symm.trans (h ▸ ρ.coord_left_toDescent q)
  exact Over.OverMorphism.ext ((cancel_epi (fst Z (specOver K L)).left).mp h')

lemma isEquivariantPoint_coord (p : Z ⟶ ρ.overDescent K) :
    ρ.IsEquivariantPoint (ρ.coord p) := fun g ↦ by
  refine (ρ.isPullback_toDescent K).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, coord_left_toDescent, act_toDescent,
      coord_left_toDescent]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ p.left) (baseChange_act_fst Z.hom g))
  · rw [Category.assoc, Category.assoc, Over.w (ρ.coord p), ρ.act_comp,
      reassoc_of% (Over.w (ρ.coord p))]
    exact (baseChange G (L := L) Z.hom).act_comp g

lemma coord_comp {Z' : Over (Spec (.of K))} (h : Z' ⟶ Z) (p : Z ⟶ ρ.overDescent K) :
    ρ.coord (h ≫ p) = (Over.pullback (specOver K L).hom).map h ≫ ρ.coord p := by
  refine ((ρ.eq_coord_iff _ _).mpr ?_).symm
  simp [Over.pullback_map_left]

/-- The morphism `Z ⊗ Spec L ⟶ ρ.overDescent K` attached to a point `c : Z_L ⟶ A`. -/
noncomputable def ofCoordAux (c : ⟦Z⟧ᴸ ⟶ A) : Z ⊗ specOver K L ⟶ ρ.overDescent K :=
  Over.homMk (c.left ≫ ρ.toDescent K) (by
    rw [Category.assoc]
    exact (congrArg (c.left ≫ ·) (ρ.toDescent_descentToSpec K)).trans
      (((congrArg (· ≫ _) (Over.w c))).trans pullback.condition.symm))

lemma ofCoordAux_invariant (c : ⟦Z⟧ᴸ ⟶ A) (hc : ρ.IsEquivariantPoint c) (g : G) :
    (Z ◁ galoisAct K (L := L) g) ≫ ρ.ofCoordAux c = ρ.ofCoordAux c := by
  refine Over.OverMorphism.ext ?_
  rw [Over.comp_left, whiskerLeft_galoisAct_left]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ρ.toDescent K) (hc g)).trans
    ((Category.assoc _ _ _).trans (congrArg (c.left ≫ ·) (ρ.act_toDescent K g))))

/-- An equivariant point of `A` over `Z_L` descends to a point of the descent. -/
noncomputable def ofCoord (c : ⟦Z⟧ᴸ ⟶ A) (hc : ρ.IsEquivariantPoint c) :
    Z ⟶ ρ.overDescent K :=
  galoisDesc G (ρ.ofCoordAux c) (ρ.ofCoordAux_invariant c hc)

lemma coord_ofCoord (c : ⟦Z⟧ᴸ ⟶ A) (hc : ρ.IsEquivariantPoint c) :
    ρ.coord (ρ.ofCoord c hc) = c := by
  refine ((ρ.eq_coord_iff _ _).mpr ?_).symm
  exact (congr(($(fst_galoisDesc (G := G) (ρ.ofCoordAux c)
    (ρ.ofCoordAux_invariant c hc))).left)).symm

omit [Finite G] [ρ.HasStableAffineCover] in
lemma isEquivariantPoint_pullback_map_comp {Z' : Over (Spec (.of K))} (h : Z' ⟶ Z)
    {c : ⟦Z⟧ᴸ ⟶ A} (hc : ρ.IsEquivariantPoint c) :
    ρ.IsEquivariantPoint ((Over.pullback (specOver K L).hom).map h ≫ c) := fun g ↦ by
  have : (baseChange G (L := L) Z'.hom).act g ≫ ((Over.pullback (specOver K L).hom).map h).left =
      ((Over.pullback (specOver K L).hom).map h).left ≫ (baseChange G (L := L) Z.hom).act g := by
    apply pullback.hom_ext <;> simp [Over.pullback_map_left]
  rw [Over.comp_left, reassoc_of% this, hc g, Category.assoc]

/-- The points of the descent over `Z` are the equivariant points of `A` over `Z_L`. -/
noncomputable def pointsEquiv :
    (Z ⟶ ρ.overDescent K) ≃ {c : ⟦Z⟧ᴸ ⟶ A // ρ.IsEquivariantPoint c} where
  toFun p := ⟨ρ.coord p, ρ.isEquivariantPoint_coord p⟩
  invFun c := ρ.ofCoord c.val c.property
  left_inv _ := ρ.coord_injective (ρ.coord_ofCoord _ _)
  right_inv _ := Subtype.ext (ρ.coord_ofCoord _ _)

/-! ### The group structure -/

section group

variable [GrpObj A] [IsHomAction ρ]

omit [IsGaloisGroup G K L] [Finite G] [ρ.HasStableAffineCover] [GrpObj A] [IsHomAction ρ] in
@[reassoc]
lemma spec_act_inv_hom (g : G) :
    Spec.map (CommRingCat.ofHom (MulSemiringAction.toRingHom G L g⁻¹)) ≫
      Spec.map (CommRingCat.ofHom (MulSemiringAction.toRingHom G L g)) = 𝟙 _ :=
  (spec G L).act_inv_hom g

variable (Z) in
/-- Conjugation `c ↦ g ∘ c ∘ g⁻¹` of points of `A` over `Z_L`, a group endomorphism since `G`
acts by homomorphisms. Its fixed points are the equivariant points. -/
noncomputable def conj (g : G) : (⟦Z⟧ᴸ ⟶ A) →* (⟦Z⟧ᴸ ⟶ A) :=
  MonoidHom.mk' (fun c ↦ Over.homMk ((baseChange G (L := L) Z.hom).act g⁻¹ ≫ c.left ≫ ρ.act g)
    (by
      rw [Category.assoc, Category.assoc, ρ.act_comp, reassoc_of% (Over.w c)]
      exact ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) ((baseChange G (L := L) Z.hom).act_comp g⁻¹))).trans
        ((Category.assoc _ _ _).trans ((congrArg (pullback.snd _ _ ≫ ·)
          (spec_act_inv_hom g)).trans (Category.comp_id _)))))
    fun c d ↦ by
      refine Over.OverMorphism.ext ?_
      simp only [Hom.mul_def, Over.comp_left, Over.homMk_left, Over.lift_left, Category.assoc,
        ← (IsHomAction.isEquivariant_μ (ρ := ρ)).act_comp g]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      apply pullback.hom_ext <;> simp

omit [Finite G] [ρ.HasStableAffineCover] in
lemma conj_left (g : G) (c : ⟦Z⟧ᴸ ⟶ A) :
    (ρ.conj Z g c).left = (baseChange G (L := L) Z.hom).act g⁻¹ ≫ c.left ≫ ρ.act g :=
  rfl

omit [Finite G] [ρ.HasStableAffineCover] in
lemma isEquivariantPoint_iff (c : ⟦Z⟧ᴸ ⟶ A) :
    ρ.IsEquivariantPoint c ↔ ∀ g, ρ.conj Z g c = c := by
  refine ⟨fun hc g ↦ Over.OverMorphism.ext ?_, fun hc g ↦ ?_⟩
  · rw [conj_left, ← hc g, act_inv_hom_assoc]
  · have h := congr((baseChange G (L := L) Z.hom).act g ≫ ($(hc g)).left)
    rw [conj_left, act_hom_inv_assoc] at h
    exact h.symm

variable (Z) in
/-- The subgroup of equivariant points of `A` over `Z_L`. -/
noncomputable def equivariantPoints : Subgroup (⟦Z⟧ᴸ ⟶ A) :=
  ⨅ g : G, (ρ.conj Z g).eqLocus (MonoidHom.id _)

omit [Finite G] [ρ.HasStableAffineCover] in
lemma mem_equivariantPoints_iff (c : ⟦Z⟧ᴸ ⟶ A) :
    c ∈ ρ.equivariantPoints Z ↔ ρ.IsEquivariantPoint c := by
  rw [isEquivariantPoint_iff]
  exact Subgroup.mem_iInf.trans (forall_congr' fun _ ↦ Iff.rfl)

variable (K) in
/-- The presheaf of groups of equivariant points of `A`, on schemes over `K`. -/
noncomputable def pointsFunctor : (Over (Spec (.of K)))ᵒᵖ ⥤ GrpCat.{u} where
  obj Z := GrpCat.of (ρ.equivariantPoints Z.unop)
  map h := GrpCat.ofHom
    { toFun c := ⟨(Over.pullback (specOver K L).hom).map h.unop ≫ c.val,
        (ρ.mem_equivariantPoints_iff _).mpr (ρ.isEquivariantPoint_pullback_map_comp h.unop
          ((ρ.mem_equivariantPoints_iff _).mp c.property))⟩
      map_one' := Subtype.ext (MonObj.comp_one _)
      map_mul' _ _ := Subtype.ext (comp_mul _ _ _) }
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun c ↦ Subtype.ext
    ((congrArg (· ≫ c.val) ((Over.pullback (specOver K L).hom).map_id _)).trans
      (Category.id_comp _)))
  map_comp _ _ := GrpCat.hom_ext (MonoidHom.ext fun c ↦ Subtype.ext
    ((congrArg (· ≫ c.val) ((Over.pullback (specOver K L).hom).map_comp _ _)).trans
      (Category.assoc _ _ _)))

variable (K) in
/-- The descent represents the presheaf of equivariant points of `A`. -/
noncomputable def pointsRepresentableBy :
    (ρ.pointsFunctor K ⋙ CategoryTheory.forget _).RepresentableBy (ρ.overDescent K) where
  homEquiv {Z} := (ρ.pointsEquiv (Z := Z)).trans
    (Equiv.subtypeEquivRight fun c ↦ (ρ.mem_equivariantPoints_iff c).symm)
  homEquiv_comp h p := Subtype.ext (ρ.coord_comp h p)

/-- **Galois descent of group schemes.** The descent of a group scheme with a semilinear action
by homomorphisms is a group scheme. -/
noncomputable instance instGrpObjOverDescent : GrpObj (ρ.overDescent K) :=
  .ofRepresentableBy _ (ρ.pointsFunctor K) (ρ.pointsRepresentableBy K)

lemma coord_mul (p q : Z ⟶ ρ.overDescent K) : ρ.coord (p * q) = ρ.coord p * ρ.coord q :=
  congrArg Subtype.val
    (((yonedaGrpObjIsoOfRepresentableBy _ _ (ρ.pointsRepresentableBy K)).hom.app
      (Opposite.op Z)).hom.map_mul p q)

lemma coord_one : ρ.coord (1 : Z ⟶ ρ.overDescent K) = 1 :=
  congrArg Subtype.val
    (((yonedaGrpObjIsoOfRepresentableBy _ _ (ρ.pointsRepresentableBy K)).hom.app
      (Opposite.op Z)).hom.map_one)

omit [GrpObj A] [IsHomAction ρ] in
variable (K) in
/-- **The base change of the descent is `A`**, by a homomorphism
(`AlgebraicGeometry.Scheme.SemilinearAction.baseChangeIso_hom`). -/
noncomputable def baseChangeIso : ⟦ρ.overDescent K⟧ᴸ ≅ A :=
  Over.isoMk (ρ.isoBaseChange K).symm (by
    rw [Iso.symm_hom, Iso.inv_comp_eq, isoBaseChange_hom]
    exact (pullback.lift_snd _ _ _).symm)

omit [GrpObj A] [IsHomAction ρ] in
lemma baseChangeIso_hom : (ρ.baseChangeIso K).hom = ρ.coord (𝟙 _) := by
  refine (ρ.eq_coord_iff _ _).mpr ?_
  rw [Over.id_left, Category.comp_id]
  exact (Iso.inv_comp_eq _).mpr (pullback.lift_fst _ _ _).symm

omit [GrpObj A] [IsHomAction ρ] in
lemma pullback_map_comp_baseChangeIso_hom (p : Z ⟶ ρ.overDescent K) :
    (Over.pullback (specOver K L).hom).map p ≫ (ρ.baseChangeIso K).hom = ρ.coord p := by
  rw [baseChangeIso_hom, ← coord_comp, Category.comp_id]

instance : IsMonHom (ρ.baseChangeIso K).hom where
  one_hom := by
    rw [Functor.obj.η_def, Category.assoc, pullback_map_comp_baseChangeIso_hom]
    simp only [one_eq_one]
    rw [coord_one, MonObj.comp_one]
  mul_hom := by
    rw [Functor.obj.μ_def, Category.assoc, pullback_map_comp_baseChangeIso_hom]
    simp only [mul_eq_mul]
    rw [coord_mul, comp_mul, comp_mul, ← pullback_map_comp_baseChangeIso_hom,
      ← pullback_map_comp_baseChangeIso_hom, Functor.Monoidal.μ_fst_assoc,
      Functor.Monoidal.μ_snd_assoc, tensorHom_fst, tensorHom_snd]

/-- **Galois descent of abelian varieties.** The descent of an abelian variety with a
semilinear action by homomorphisms is an abelian variety: properness and geometric integrality
descend along `Spec L ⟶ Spec K`. -/
instance isAbelianVariety_overDescent [IsAbelianVariety A] :
    IsAbelianVariety (ρ.overDescent K) where
  isProper :=
    have : IsSeparated (ρ.descentToSpec K) :=
      ρ.descentToSpec_of_descendsAlong K isSeparated (inferInstanceAs (IsSeparated A.hom))
    have : UniversallyClosed (ρ.descentToSpec K) := ρ.descentToSpec_of_descendsAlong K
      universallyClosed (inferInstanceAs (UniversallyClosed A.hom))
    have : LocallyOfFiniteType (ρ.descentToSpec K) := ρ.descentToSpec_of_descendsAlong K
      locallyOfFiniteType (inferInstanceAs (LocallyOfFiniteType A.hom))
    (⟨⟩ : IsProper (ρ.descentToSpec K))
  geometricallyIntegral := GeometricallyIntegral.of_isPullback_spec (ρ.isPullback_toDescent K)

end group

end Scheme.SemilinearAction

end AlgebraicGeometry
