/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.AlgClosed.AbelianVariety
public import MathlibStaging.AlgebraicGeometry.Degree
public import MathlibStaging.AlgebraicGeometry.SpreadingOut
public import MathlibStaging.AlgebraicGeometry.AlgClosed.Basic
public import MathlibStaging.AlgebraicGeometry.Restrict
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

* `AlgebraicGeometry.IsAbelianVariety.isIso_of_isIso_morphismRestrict`: a surjective homomorphism
  of abelian varieties that is an isomorphism over a nonempty open of the target is an
  isomorphism.
* `AlgebraicGeometry.IsAbelianVariety.isIso_of_degree_eq_one`: a surjective homomorphism of
  abelian varieties of degree one is an isomorphism.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace AlgebraicGeometry

universe u

variable {K : Type u} [Field K] [IsAlgClosed K]


namespace IsAbelianVariety

variable {A C : Over (Spec (.of K))} [GrpObj A] [GrpObj C]
  [IsAbelianVariety A] [IsAbelianVariety C]

/-- Over an algebraically closed field, a surjective homomorphism `q` of abelian varieties that
restricts to an isomorphism over a nonempty open `U` of the target is an isomorphism. The
hypothesis is that `q` is dominant, which is equivalent to surjectivity here: `q` is proper since
`C` is, so its range is closed. -/
theorem isIso_of_isIso_morphismRestrict (q : C ⟶ A) [IsMonHom q] [IsDominant q.left]
    (U : A.left.Opens) (hU : (U : Set A.left).Nonempty) (hiso : IsIso (q.left ∣_ U)) :
    IsIso q := by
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
      obtain ⟨u, huU, hu⟩ := nonempty_inter_closedPoints hU U.isOpen.isLocallyClosed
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

/-- **Homomorphisms of degree one.** Over an algebraically closed field, a surjective homomorphism
of abelian varieties of degree one is an isomorphism. The hypothesis is that `q` is dominant, which
is equivalent to surjectivity here: `q` is proper since `C` is, so its range is closed. -/
theorem isIso_of_degree_eq_one (q : C ⟶ A) [IsMonHom q] [IsDominant q.left]
    (h : q.left.degree = 1) : IsIso q := by
  obtain ⟨U, hU, hiso⟩ := q.left.exists_isIso_morphismRestrict_of_bijective C.hom A.hom (Over.w q)
    ((Scheme.Hom.degree_eq_one_iff _).mp h)
  exact isIso_of_isIso_morphismRestrict q U ⟨_, hU⟩ hiso

end IsAbelianVariety

end AlgebraicGeometry
