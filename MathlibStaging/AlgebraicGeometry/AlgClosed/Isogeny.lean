/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.AlgClosed.AbelianVariety
public import MathlibStaging.AlgebraicGeometry.Degree
public import MathlibStaging.AlgebraicGeometry.SpreadingOut
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-!
# Homomorphisms of degree one

Let `q : C ⟶ A` be a surjective homomorphism of abelian varieties over an algebraically closed
field `K`. If `q` has degree one, i.e. induces an isomorphism of function fields, then `q` is an
isomorphism.

The isomorphism of function fields spreads out to an inverse of `q` over a nonempty open `U` of
`A` (`Scheme.Hom.exists_isIso_morphismRestrict_of_bijective`). Since `q` commutes with the
translations by `c ∈ C(K)` and `q(c)`, it is also an isomorphism over the translates of `U` by
the `q(c)`. As `q` is surjective on `K`-points, these translates contain all closed points of `A`,
so they cover `A`, and being an isomorphism is local on the target.

## Main results

* `AlgebraicGeometry.Over.exists_comp_eq_of_surjective`: a surjective morphism of schemes locally
  of finite type over an algebraically closed field `K` is surjective on `K`-points.
* `AlgebraicGeometry.IsAbelianVariety.isIso_of_degree_eq_one`: a surjective homomorphism of
  abelian varieties of degree one is an isomorphism.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace AlgebraicGeometry

universe u

variable {K : Type u} [Field K] [IsAlgClosed K]

namespace Over

variable {G : Over (Spec (.of K))} [LocallyOfFiniteType G.hom]

/-- The `K`-point of a scheme locally of finite type over an algebraically closed field `K` at a
closed point. -/
noncomputable def pointOfClosedPoint (x : G.left) (hx : IsClosed {x}) :
    𝟙_ (Over (Spec (.of K))) ⟶ G :=
  Over.homMk (AlgebraicGeometry.pointOfClosedPoint G.hom x hx) (pointOfClosedPoint_comp _ _ _)

@[simp]
lemma pointOfClosedPoint_left_apply (x : G.left) (hx : IsClosed {x}) (a : Spec (.of K)) :
    (pointOfClosedPoint x hx).left a = x :=
  AlgebraicGeometry.pointOfClosedPoint_apply _ _ _ _

/-- The point of `G` at which a `K`-point lies is closed. -/
lemma isClosed_singleton_left_apply (p : 𝟙_ (Over (Spec (.of K))) ⟶ G) (a : Spec (.of K)) :
    IsClosed {p.left a} := by
  have := ((pointEquivClosedPoint G.hom) ⟨p.left, Over.w p⟩).property
  rwa [pointEquivClosedPoint_apply_coe, Subsingleton.elim (IsLocalRing.closedPoint K) a] at this

omit [LocallyOfFiniteType G.hom] in
/-- `K`-points are determined by the point at which they lie. -/
lemma point_ext {G : Over (Spec (.of K))} [LocallyOfFiniteType G.hom]
    {p p' : 𝟙_ (Over (Spec (.of K))) ⟶ G} (a : Spec (.of K)) (h : p.left a = p'.left a) :
    p = p' :=
  Over.OverMorphism.ext (ext_of_apply_closedPoint_eq G.hom (Over.w p) (Over.w p')
    (by rwa [Subsingleton.elim (IsLocalRing.closedPoint K) a]))

/-- A surjective morphism of schemes locally of finite type over an algebraically closed field `K`
is surjective on `K`-points. -/
lemma exists_comp_eq_of_surjective {C A : Over (Spec (.of K))} [LocallyOfFiniteType C.hom]
    [LocallyOfFiniteType A.hom] (q : C ⟶ A) (hq : Function.Surjective q.left)
    (b : 𝟙_ (Over (Spec (.of K))) ⟶ A) : ∃ c : 𝟙_ (Over (Spec (.of K))) ⟶ C, c ≫ q = b := by
  have := LocallyOfFiniteType.jacobsonSpace C.hom
  let a : Spec (.of K) := IsLocalRing.closedPoint K
  obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints
    (Z := q.left ⁻¹' {b.left a}) (hq.nonempty_preimage.mpr (Set.singleton_nonempty _))
    ((isClosed_singleton_left_apply b a).preimage q.left.continuous).isLocallyClosed
  replace hxc : IsClosed {x} := hxc
  refine ⟨pointOfClosedPoint x hxc, point_ext a ?_⟩
  rw [Over.comp_left, Scheme.Hom.comp_apply, pointOfClosedPoint_left_apply]
  exact hx

end Over

namespace IsAbelianVariety

variable {A C : Over (Spec (.of K))} [GrpObj A] [GrpObj C]
  [IsAbelianVariety A] [IsAbelianVariety C]

omit [IsAlgClosed K] [IsAbelianVariety A] [IsAbelianVariety C] in
lemma translationIso_hom_comp (q : C ⟶ A) [IsMonHom q] (c : 𝟙_ (Over (Spec (.of K))) ⟶ C) :
    (translationIso c).hom ≫ q = q ≫ (translationIso (c ≫ q)).hom := by
  rw [translationIso_hom, translationIso_hom, MonObj.mul_comp, comp_mul, Category.id_comp,
    Category.comp_id, Category.assoc, ← Category.assoc q, toUnit_unique (q ≫ toUnit A)]

omit [IsAlgClosed K] [IsAbelianVariety A] [IsAbelianVariety C] in
lemma comp_translationIso_hom (p b : 𝟙_ (Over (Spec (.of K))) ⟶ A) :
    p ≫ (translationIso b).hom = p * b := by
  rw [translationIso_hom, comp_mul, Category.comp_id, ← Category.assoc,
    toUnit_unique (p ≫ toUnit A) (𝟙 _), Category.id_comp]

omit [IsAlgClosed K] [IsAbelianVariety A] [IsAbelianVariety C] in
lemma _root_.AlgebraicGeometry.isIso_morphismRestrict_congr {X Y : Scheme.{u}} {f g : X ⟶ Y}
    (e : f = g) (U : Y.Opens) : IsIso (f ∣_ U) ↔ IsIso (g ∣_ U) := by
  subst e; rfl

/-- **Homomorphisms of degree one.** Over an algebraically closed field, a surjective homomorphism
of abelian varieties of degree one is an isomorphism. -/
theorem isIso_of_degree_eq_one (q : C ⟶ A) [IsMonHom q] [IsDominant q.left]
    (h : q.left.degree = 1) : IsIso q := by
  obtain ⟨U, hU, hiso⟩ := q.left.exists_isIso_morphismRestrict_of_bijective C.hom A.hom (Over.w q)
    ((Scheme.Hom.degree_eq_one_iff _).mp h)
  have := LocallyOfFiniteType.jacobsonSpace A.hom
  have hsurj : Function.Surjective q.left :=
    (surjective_of_isDominant_of_isClosed_range q.left
      q.left.isClosedMap.isClosed_range).surj
  let τ (a : 𝟙_ (Over (Spec (.of K))) ⟶ A) := (translationIso a).hom.left
  have key (c : 𝟙_ (Over (Spec (.of K))) ⟶ C) : IsIso (q.left ∣_ (τ (c ≫ q) ⁻¹ᵁ U)) := by
    have hc : IsIso (translationIso c).hom.left :=
      inferInstanceAs (IsIso ((Over.forget _).map (translationIso c).hom))
    have hcq : IsIso (τ (c ≫ q)) :=
      inferInstanceAs (IsIso ((Over.forget _).map (translationIso (c ≫ q)).hom))
    have e : (translationIso c).hom.left ≫ q.left = q.left ≫ τ (c ≫ q) := by
      rw [← Over.comp_left, ← Over.comp_left, translationIso_hom_comp]
    have h₁ : IsIso (((translationIso c).hom.left ≫ q.left) ∣_ U) := by
      rw [morphismRestrict_comp]
      have : IsIso ((translationIso c).hom.left ∣_ q.left ⁻¹ᵁ U) := inferInstance
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ this hiso
    rw [isIso_morphismRestrict_congr e] at h₁
    rw [morphismRestrict_comp] at h₁
    have : IsIso (τ (c ≫ q) ∣_ U) := inferInstance
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ this h₁
  have hcover : ⨆ c, τ (c ≫ q) ⁻¹ᵁ U = ⊤ := by
    let a : Spec (.of K) := IsLocalRing.closedPoint K
    have hclosed (x : A.left) (hx : IsClosed {x}) : x ∈ ⨆ c, τ (c ≫ q) ⁻¹ᵁ U := by
      obtain ⟨u, huU, hu⟩ := nonempty_inter_closedPoints ⟨_, hU⟩ U.isOpen.isLocallyClosed
      replace hu : IsClosed {u} := hu
      obtain ⟨c, hc⟩ := Over.exists_comp_eq_of_surjective q hsurj
        ((Over.pointOfClosedPoint x hx)⁻¹ * Over.pointOfClosedPoint u hu)
      rw [TopologicalSpace.Opens.mem_iSup]
      refine ⟨c, ?_⟩
      rw [Scheme.Hom.mem_preimage, ← Over.pointOfClosedPoint_left_apply x hx a,
        ← Scheme.Hom.comp_apply, ← Over.comp_left, comp_translationIso_hom, hc,
        _root_.mul_inv_cancel_left, Over.pointOfClosedPoint_left_apply]
      exact huU
    refine top_le_iff.mp fun x _ ↦ by_contra fun hx ↦ ?_
    obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints (Z := ((⨆ c, τ (c ≫ q) ⁻¹ᵁ U :
      A.left.Opens) : Set A.left)ᶜ) ⟨x, hx⟩
      (TopologicalSpace.Opens.isOpen _).isClosed_compl.isLocallyClosed
    exact hy (hclosed y hyc)
  have : IsIso q.left :=
    IsZariskiLocalAtTarget.of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme) _ hcover key
  have : IsIso ((Over.forget _).map q) := this
  exact isIso_of_reflects_iso q (Over.forget _)

end IsAbelianVariety

end AlgebraicGeometry
