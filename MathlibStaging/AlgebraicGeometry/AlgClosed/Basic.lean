/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import MathlibStaging.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} {K : Type u} [Field K] [IsAlgClosed K]

/-- If `X` is an integral scheme that is universally closed over an algebraically closed field `K`
(for example proper), then the structure map `K → Γ(X, ⊤)` is an isomorphism, i.e. every global
function on `X` is constant. -/
instance isIso_appTop_of_universallyClosed (f : X ⟶ Spec (.of K)) [IsIntegral X]
    [UniversallyClosed f] : IsIso f.appTop := by
  let F := (Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop
  have : IsIso F := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact IsAlgClosed.ringHom_bijective_of_isIntegral F.hom (isIntegral_ΓSpecIso_inv_comp_appTop f)
  have : f.appTop = (Scheme.ΓSpecIso (.of K)).hom ≫ F := by simp [F]
  rw [this]
  infer_instance

/-- If `X` is an integral scheme that is universally closed over an algebraically closed field `K`
(for example proper), then every morphism from `X` to an affine scheme is constant: it factors
through the structure morphism `X ⟶ Spec K`. -/
theorem exists_eq_comp_of_universallyClosed_of_isAffine (f : X ⟶ Spec (.of K)) [IsIntegral X]
    [UniversallyClosed f] (g : X ⟶ Y) [IsAffine Y] :
    ∃ s : Spec (.of K) ⟶ Y, g = f ≫ s := by
  refine ⟨(Spec (.of K)).toSpecΓ ≫ Spec.map (g.appTop ≫ inv f.appTop) ≫ Y.isoSpec.inv, ?_⟩
  rw [← Category.assoc, ← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc,
    Category.assoc, ← Spec.map_comp_assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
    ← Scheme.toSpecΓ_naturality_assoc, ← Scheme.isoSpec_hom, Iso.hom_inv_id, Category.comp_id]

/-- A variant of `exists_eq_comp_of_universallyClosed_of_isAffine` for `K`-morphisms: if `X` is an
integral scheme that is universally closed over an algebraically closed field `K`, then every
`K`-morphism from `X` to an affine `K`-scheme factors through a `K`-point. -/
theorem exists_section_eq_comp_of_universallyClosed_of_isAffine (f : X ⟶ Spec (.of K))
    [IsIntegral X] [UniversallyClosed f] (q : Y ⟶ Spec (.of K)) (g : X ⟶ Y) (hg : g ≫ q = f)
    [IsAffine Y] :
    ∃ s : Spec (.of K) ⟶ Y, s ≫ q = 𝟙 _ ∧ g = f ≫ s := by
  obtain ⟨s, rfl⟩ := exists_eq_comp_of_universallyClosed_of_isAffine f g
  refine ⟨s, ext_of_isAffine ?_, rfl⟩
  rw [← cancel_mono f.appTop, ← Scheme.Hom.comp_appTop, ← Category.assoc, hg]
  simp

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

/-- A nonempty scheme locally of finite type over an algebraically closed field `K` has a
`K`-point. -/
lemma nonempty_point (X : Over (Spec (.of K))) [LocallyOfFiniteType X.hom] [Nonempty X.left] :
    Nonempty (𝟙_ (Over (Spec (.of K))) ⟶ X) := by
  have := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨x, -, hx⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := X.left))
    isClosed_univ.isLocallyClosed
  exact ⟨pointOfClosedPoint x hx⟩

end Over

end AlgebraicGeometry
