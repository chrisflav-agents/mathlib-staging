/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# The rigidity lemma

Let `K` be an algebraically closed field, `X` a proper geometrically integral `K`-scheme, `Y` an
integral `K`-scheme locally of finite type and `Z` a separated `K`-scheme locally of finite type.
If a `K`-morphism `f : X × Y ⟶ Z` contracts `X × {y₀}` to a point for some `K`-point `y₀` of `Y`,
then `f` factors through the projection `X × Y ⟶ Y`.

We work in `Over (Spec K)` with its cartesian monoidal structure, so `X × Y` is written `X ⊗ Y`.

## Main results

* `AlgebraicGeometry.eq_snd_comp_of_comp_eq_toUnit_comp`: the rigidity lemma, with the explicit
  factorisation `y ↦ f(x₀, y)` for any `K`-point `x₀` of `X`.
* `AlgebraicGeometry.exists_eq_snd_comp_of_comp_eq_toUnit_comp`: the rigidity lemma in the form
  "`f` factors through the projection to `Y`".

## References

* D. Mumford, *Abelian varieties*, §4, Rigidity lemma.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace AlgebraicGeometry

universe u

/-- For an `S`-point `y` of `Y`, the points of `X × Y` lying over `y` are exactly those in the
image of the section `x ↦ (x, y)`. -/
lemma range_lift_id_toUnit_comp_left_eq_preimage {S : Scheme.{u}} (X Y : Over S) (y : 𝟙_ _ ⟶ Y) :
    Set.range (lift (𝟙 X) (toUnit X ≫ y)).left = (snd X Y).left ⁻¹' Set.range y.left := by
  have : lift (𝟙 X) (toUnit X ≫ y) = (ρ_ X).inv ≫ X ◁ y := by ext <;> simp
  rw [this, Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.range_eq_univ.mpr (ρ_ X).inv.left.surjective, Set.image_univ,
    Over.whiskerLeft_left, Scheme.Pullback.range_map]
  simp

variable {K : Type u} [Field K] [IsAlgClosed K]

/-- **Rigidity lemma.** Let `X` be a proper geometrically integral `K`-scheme, `Y` an integral
`K`-scheme locally of finite type and `Z` a separated `K`-scheme locally of finite type, over an
algebraically closed field `K`. If `f : X × Y ⟶ Z` maps `X × {y₀}` to a single `K`-point `z₀`
of `Z`, then `f(x, y) = f(x₀, y)` for every `K`-point `x₀` of `X`, i.e. `f` factors through the
projection `X × Y ⟶ Y`. -/
theorem eq_snd_comp_of_comp_eq_toUnit_comp {X Y Z : Over (Spec (.of K))}
    [IsProper X.hom] [GeometricallyIntegral X.hom] [IsIntegral Y.left] [LocallyOfFiniteType Y.hom]
    [IsSeparated Z.hom] [LocallyOfFiniteType Z.hom]
    (f : X ⊗ Y ⟶ Z) (y₀ : 𝟙_ _ ⟶ Y) (z₀ : 𝟙_ _ ⟶ Z)
    (hf : lift (𝟙 X) (toUnit X ≫ y₀) ≫ f = toUnit X ≫ z₀) (x₀ : 𝟙_ _ ⟶ X) :
    f = snd X Y ≫ lift (toUnit Y ≫ x₀) (𝟙 Y) ≫ f := by
  let pt : Spec (.of K) := IsLocalRing.closedPoint K
  let j (y : 𝟙_ _ ⟶ Y) : X ⟶ X ⊗ Y := lift (𝟙 X) (toUnit X ≫ y)
  have : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  have hj (y : 𝟙_ _ ⟶ Y) (x : X.left) : (snd X Y).left ((j y).left x) = y.left pt := by
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_snd, Over.comp_left,
      Scheme.Hom.comp_apply]
    exact congr(y.left $(Subsingleton.elim (α := Spec (.of K)) _ _))
  set g := snd X Y ≫ lift (toUnit Y ≫ x₀) (𝟙 Y) ≫ f
  -- If `f` is constant on the fibre over a `K`-point `y`, then `f` and `g` agree on that fibre.
  have key (y : 𝟙_ _ ⟶ Y) (hy : (Set.range (j y ≫ f).left).Subsingleton) (p : (X ⊗ Y).left)
      (hp : (snd X Y).left p = y.left pt) : f.left p = g.left p := by
    obtain ⟨x, rfl⟩ : p ∈ Set.range (j y).left := by
      rw [range_lift_id_toUnit_comp_left_eq_preimage]
      exact ⟨pt, hp.symm⟩
    have : j y ≫ g = toUnit X ≫ x₀ ≫ j y ≫ f := by
      simp only [g, j, ← Category.assoc]
      congr 1
      ext <;> simp
    refine hy ⟨x, rfl⟩ ⟨(toUnit X ≫ x₀).left x, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, Category.assoc, ← this, Over.comp_left,
      Scheme.Hom.comp_apply]
  -- Choose an affine open neighbourhood `U` of `z₀` and let `F` be the image in `Y` of the closed
  -- set `f⁻¹(Z ∖ U)`; it is closed since `X` is proper.
  obtain ⟨_, ⟨U, hU, rfl⟩, hzU, -⟩ := Z.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (z₀.left pt)) isOpen_univ
  have : IsAffine U := hU
  have : UniversallyClosed (snd X Y).left := by dsimp; infer_instance
  let F := (snd X Y).left '' (f.left ⁻¹' (U : Set Z.left)ᶜ)
  have hF : IsClosed F := (snd X Y).left.isClosedMap _
    (U.isOpen.isClosed_compl.preimage f.left.continuous)
  -- Over a `K`-point `y ∉ F`, the map `x ↦ f(x, y)` lands in the affine `U`, hence is constant.
  have hconst (y : 𝟙_ _ ⟶ Y) (hy : y.left pt ∉ F) : (Set.range (j y ≫ f).left).Subsingleton := by
    have hrange : Set.range (j y ≫ f).left ⊆ U := by
      rintro _ ⟨x, rfl⟩
      by_contra h
      exact hy ⟨(j y).left x, h, hj y x⟩
    let φ := IsOpenImmersion.lift (Scheme.Opens.ι U) (j y ≫ f).left (by simpa using hrange)
    obtain ⟨s, hs⟩ := exists_eq_comp_of_universallyClosed_of_isAffine X.hom φ
    have : (j y ≫ f).left = X.hom ≫ s ≫ Scheme.Opens.ι U := by
      rw [← Category.assoc, ← hs, IsOpenImmersion.lift_fac]
    rw [this, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
    exact Set.subsingleton_of_subsingleton.image _
  -- The fibre over `y₀` is mapped to `z₀ ∈ U`, so `y₀ ∉ F`.
  have hy₀ : y₀.left pt ∉ F := by
    rintro ⟨p, hp, hp'⟩
    obtain ⟨x, rfl⟩ : p ∈ Set.range (j y₀).left := by
      rw [range_lift_id_toUnit_comp_left_eq_preimage]
      exact ⟨pt, hp'.symm⟩
    refine hp ?_
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hf, Over.comp_left,
      Scheme.Hom.comp_apply]
    convert hzU
    exact Subsingleton.elim (α := Spec (.of K)) _ _
  -- Hence `f` and `g` agree on the closed points of the dense open `X × (Y ∖ F)`.
  have : LocallyOfFiniteType (f.left ≫ Z.hom) := by rw [Over.w]; dsimp; infer_instance
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have : IsIntegral (X ⊗ Y).left := by dsimp; infer_instance
  ext1
  refine ext_of_apply_eq Z.hom ((snd X Y).left ⁻¹' Fᶜ)
    (hF.isOpen_compl.preimage (snd X Y).left.continuous).isLocallyClosed
    ((hF.isOpen_compl.preimage (snd X Y).left.continuous).dense
      ⟨(j y₀).left (x₀.left pt), by rw [Set.mem_preimage, hj]; exact hy₀⟩) ?_
    ((Over.w f).trans (Over.w g).symm)
  intro p hp hpc
  have hy : IsClosed {(snd X Y).left p} := by
    simpa using (snd X Y).left.isClosedMap _ hpc
  let y : 𝟙_ _ ⟶ Y := Over.homMk (pointOfClosedPoint Y.hom _ hy) (by simp)
  have hyp : y.left pt = (snd X Y).left p := pointOfClosedPoint_apply _ _ _ _
  exact key y (hconst y (hyp ▸ hp)) p hyp.symm

/-- **Rigidity lemma.** Let `X` be a proper geometrically integral `K`-scheme, `Y` an integral
`K`-scheme locally of finite type and `Z` a separated `K`-scheme locally of finite type, over an
algebraically closed field `K`. If `f : X × Y ⟶ Z` maps `X × {y₀}` to a single `K`-point of `Z`,
then `f` factors through the projection `X × Y ⟶ Y`. -/
theorem exists_eq_snd_comp_of_comp_eq_toUnit_comp {X Y Z : Over (Spec (.of K))}
    [IsProper X.hom] [GeometricallyIntegral X.hom] [IsIntegral Y.left] [LocallyOfFiniteType Y.hom]
    [IsSeparated Z.hom] [LocallyOfFiniteType Z.hom]
    (f : X ⊗ Y ⟶ Z) (y₀ : 𝟙_ _ ⟶ Y) (z₀ : 𝟙_ _ ⟶ Z)
    (hf : lift (𝟙 X) (toUnit X ≫ y₀) ≫ f = toUnit X ≫ z₀) :
    ∃ g : Y ⟶ Z, f = snd X Y ≫ g := by
  have : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨x, -, hx⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := X.left))
    isOpen_univ.isLocallyClosed
  exact ⟨_, eq_snd_comp_of_comp_eq_toUnit_comp f y₀ z₀ hf
    (Over.homMk (pointOfClosedPoint X.hom x hx) (pointOfClosedPoint_comp _ _ _))⟩

end AlgebraicGeometry
