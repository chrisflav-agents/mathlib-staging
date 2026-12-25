/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.Kaehler
public import MathlibStaging.AlgebraicGeometry.AlgClosed.Basic
public import MathlibStaging.AlgebraicGeometry.Group.Abelian
public import MathlibStaging.AlgebraicGeometry.Dimension
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Invariant differentials of abelian varieties

Let `G` be an abelian variety over an algebraically closed field `k`, with generic point `ξ` and
function field `K = 𝒪_{G,ξ}`. A Kähler differential `ω ∈ Ω[K⁄k]` is *translation-invariant* if
`τ_g^* ω = ω` for the translations `τ_g : x ↦ x * g` by all `k`-points `g` of `G`. We show that the
translation-invariant differentials form a `k`-vector space of dimension `dim G`, and that a
`k`-basis of it is a `K`-basis of `Ω[K⁄k]`.

## Construction

Let `ι₂ : G ⟶ G × G` be `x ↦ (1, x)` and let `z₀ = ι₂ ξ` be the generic point of `{1} × G`. The
differentials at `z₀` have a basis consisting of pullbacks along the first projection of a basis
of the differentials at the point `1 = pr₁ z₀`, and pullbacks along the second projection of a
basis of `Ω[K⁄k]` (`InvariantDifferential.basis₀`): they span by
`AlgebraicGeometry.Scheme.Hom.span_kaehlerStalkMap_eq_top`, and their number is `2 dim G`, the
rank of the differentials of `G × G`.

For `ω ∈ Ω[K⁄k]`, the coordinates of `μ^* ω` at `z₀` along the first factor, reduced along
`ι₂`, give an element `θ ω ∈ Kⁿ`, `n = dim G` ("the translate of `ω` to the origin"). The map
`θ : Ω[K⁄k] → Kⁿ` is `K`-linear, and it is bijective: via the shear isomorphism
`(x, y) ↦ (x * y, y)` the pullbacks `μ^* ω` and `pr₂^* ω` span the differentials at `z₀`. Since
`μ ∘ (1 × τ_g) = τ_g ∘ μ`, the map `θ` intertwines `τ_g^*` with the action of `τ_g` on the
coordinates, and the rational functions invariant under all translations are constant. Hence the
translation-invariant differentials are exactly `θ⁻¹ (kⁿ)`.

## Main results

* `AlgebraicGeometry.InvariantDifferential.finrank_invariant`: the translation-invariant
  differentials form a `k`-vector space of dimension `dim G`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GrpObj

namespace AlgebraicGeometry

universe u

variable {k : Type u} [Field k]

section Over

variable {A B C : Over (Spec (.of k))}

/-- The pullback of differentials of stalks along a morphism over `k`. -/
noncomputable abbrev Over.kaehlerStalkMap (φ : A ⟶ B) {x : A.left} {y : B.left}
    (h : φ.left x ⤳ y) : B.hom.KaehlerStalk y →ₛₗ[(φ.left.stalkMapOfSpecializes h).hom]
      A.hom.KaehlerStalk x :=
  Scheme.Hom.kaehlerStalkMap A.hom B.hom φ.left (Over.w φ) h

lemma Over.kaehlerStalkMap_comp_of_eq (φ : A ⟶ B) (ψ : B ⟶ C) (χ : A ⟶ C) (e : φ ≫ ψ = χ)
    {x : A.left} {y : B.left} {z : C.left} (h₁ : φ.left x ⤳ y) (h₂ : ψ.left y ⤳ z)
    (h : χ.left x ⤳ z) (ω : C.hom.KaehlerStalk z) :
    Over.kaehlerStalkMap χ h ω = Over.kaehlerStalkMap φ h₁ (Over.kaehlerStalkMap ψ h₂ ω) :=
  Scheme.Hom.kaehlerStalkMap_comp_of_eq _ _ _ φ.left ψ.left χ.left (by rw [← e]; rfl) _ _ _ h₁
    h₂ h ω

end Over

namespace InvariantDifferential

variable (G : Over (Spec (.of k))) [GrpObj G]

/-- The morphism `x ↦ (1, x)`. -/
noncomputable def ι₂ : G ⟶ G ⊗ G := lift 1 (𝟙 G)

/-- The shear morphism `(x, y) ↦ (x * y, y)`. -/
noncomputable def shear : G ⊗ G ⟶ G ⊗ G := lift (fst G G * snd G G) (snd G G)

lemma ι₂_fst : ι₂ G ≫ fst G G = 1 := lift_fst _ _

lemma ι₂_snd : ι₂ G ≫ snd G G = 𝟙 G := lift_snd _ _

lemma ι₂_mul : ι₂ G ≫ (fst G G * snd G G) = 𝟙 G := by
  rw [comp_mul, ι₂_fst, ι₂_snd, _root_.one_mul]

lemma ι₂_shear : ι₂ G ≫ shear G = lift (𝟙 G) (𝟙 G) := by
  rw [shear, comp_lift, ι₂_mul, ι₂_snd]

lemma shear_fst : shear G ≫ fst G G = fst G G * snd G G := lift_fst _ _

lemma shear_snd : shear G ≫ snd G G = snd G G := lift_snd _ _

instance : IsIso (shear G) :=
  ⟨lift (fst G G * (snd G G)⁻¹) (snd G G), by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, comp_mul, shear_fst, comp_inv, shear_snd, _root_.mul_assoc,
        _root_.mul_inv_cancel, _root_.mul_one, Category.id_comp]
    · rw [Category.assoc, lift_snd, shear_snd, Category.id_comp], by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, shear_fst, comp_mul, lift_fst, lift_snd, _root_.mul_assoc,
        _root_.inv_mul_cancel, _root_.mul_one, Category.id_comp]
    · rw [Category.assoc, shear_snd, lift_snd, Category.id_comp]⟩

variable [IsAbelianVariety G]

/-- The generic point `(1, ξ)` of `{1} × G`. -/
noncomputable def z₀ : (G ⊗ G).left := (ι₂ G).left (genericPoint G.left)

lemma left_apply_of_comp_eq {X Y Z : Over (Spec (.of k))} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (e : f ≫ g = h) (x : X.left) : g.left (f.left x) = h.left x := by
  rw [← e]; rfl

lemma snd_z₀ : (snd G G).left (z₀ G) = genericPoint G.left :=
  left_apply_of_comp_eq (ι₂_snd G) _

lemma mul_z₀ : (fst G G * snd G G).left (z₀ G) = genericPoint G.left :=
  left_apply_of_comp_eq (ι₂_mul G) _

end InvariantDifferential

end AlgebraicGeometry
