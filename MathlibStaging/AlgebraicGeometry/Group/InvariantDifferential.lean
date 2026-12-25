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
noncomputable abbrev z₀ : (G ⊗ G).left := (ι₂ G).left (genericPoint G.left)

lemma left_apply_of_comp_eq {X Y Z : Over (Spec (.of k))} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (e : f ≫ g = h) (x : X.left) : g.left (f.left x) = h.left x := by
  rw [← e]; rfl

lemma snd_z₀ : (snd G G).left (z₀ G) = genericPoint G.left :=
  left_apply_of_comp_eq (ι₂_snd G) _

lemma mul_z₀ : (fst G G * snd G G).left (z₀ G) = genericPoint G.left :=
  left_apply_of_comp_eq (ι₂_mul G) _

variable [IsAlgClosed k]

/-- The dimension of `G`, as the rank of the differentials of its function field. -/
noncomputable def n : ℕ :=
  Module.finrank (G.left.presheaf.stalk (genericPoint G.left))
    (G.hom.KaehlerStalk (genericPoint G.left))

lemma finrank_eq (x : G.left) :
    Module.finrank (G.left.presheaf.stalk x) (G.hom.KaehlerStalk x) = n G := by
  have h1 := (G.hom.free_finrank_kaehlerStalk x).2.2
  have h2 := (G.hom.free_finrank_kaehlerStalk (genericPoint G.left)).2.2
  exact_mod_cast h1.trans h2.symm

lemma n_eq : (n G : WithBot ℕ∞) = topologicalKrullDim G.left :=
  (G.hom.free_finrank_kaehlerStalk (genericPoint G.left)).2.2

lemma finrank_eq₂ (z : (G ⊗ G).left) :
    Module.finrank ((G ⊗ G).left.presheaf.stalk z) ((G ⊗ G).hom.KaehlerStalk z) = n G + n G := by
  have h1 := ((G ⊗ G).hom.free_finrank_kaehlerStalk z).2.2
  have hd : topologicalKrullDim (G ⊗ G).left =
      topologicalKrullDim G.left + topologicalKrullDim G.left :=
    topologicalKrullDim_pullback G.hom G.hom
  rw [hd, ← n_eq] at h1
  exact_mod_cast h1

/-- A basis of the differentials of a stalk of `G`. -/
noncomputable def basisAt (x : G.left) :
    Module.Basis (Fin (n G)) (G.left.presheaf.stalk x) (G.hom.KaehlerStalk x) :=
  haveI := (G.hom.free_finrank_kaehlerStalk x).1
  haveI := (G.hom.free_finrank_kaehlerStalk x).2.1
  Module.finBasisOfFinrankEq _ _ (finrank_eq G x)

/-- The family of pullbacks of bases along the two projections at `z₀`. -/
noncomputable def family₀ : Fin (n G) ⊕ Fin (n G) → (G ⊗ G).hom.KaehlerStalk (z₀ G) :=
  Sum.elim (Over.kaehlerStalkMap (fst G G) (specializes_refl _) ∘ basisAt G _)
    (Over.kaehlerStalkMap (snd G G) (specializes_of_eq (snd_z₀ G)) ∘
      basisAt G (genericPoint G.left))

lemma top_le_span_family₀ :
    ⊤ ≤ Submodule.span ((G ⊗ G).left.presheaf.stalk (z₀ G)) (Set.range (family₀ G)) :=
  Scheme.Hom.top_le_span_kaehlerStalkMap G.hom G.hom (G ⊗ G).hom (fst G G).left (snd G G).left
    (Over.w _) (Over.w _) (z₀ G) (essGenerates_stalkMap_pullback G.hom G.hom (z₀ G))
    (specializes_refl _) (specializes_refl _) (specializes_of_eq (snd_z₀ G))
    (specializes_of_eq (snd_z₀ G).symm) _ _

/-- The basis of the differentials at `z₀` given by pullbacks along the two projections. -/
noncomputable def basis₀ :
    Module.Basis (Fin (n G) ⊕ Fin (n G)) ((G ⊗ G).left.presheaf.stalk (z₀ G))
      ((G ⊗ G).hom.KaehlerStalk (z₀ G)) :=
  basisOfTopLeSpanOfCardEqFinrank (family₀ G) (top_le_span_family₀ G)
    (by rw [finrank_eq₂, Fintype.card_sum, Fintype.card_fin])

lemma basis₀_apply (i : Fin (n G) ⊕ Fin (n G)) : basis₀ G i = family₀ G i :=
  congrFun (coe_basisOfTopLeSpanOfCardEqFinrank (family₀ G) _ _) i

lemma left_comp_eq_id {X Y : Over (Spec (.of k))} {f : X ⟶ Y} {g : Y ⟶ X} (e : f ≫ g = 𝟙 X) :
    f.left ≫ g.left = 𝟙 X.left := by
  rw [← Over.comp_left, e]; rfl

lemma ι₂_stalkMap_mul (f : G.left.presheaf.stalk (genericPoint G.left)) :
    ((ι₂ G).left.stalkMap (genericPoint G.left)).hom
      (((fst G G * snd G G).left.stalkMapOfSpecializes (specializes_of_eq (mul_z₀ G))).hom f) =
      f :=
  Scheme.Hom.stalkMap_stalkMapOfSpecializes_of_comp_eq_id _ _ (left_comp_eq_id (ι₂_mul G)) _ f

/-- The translate of a differential `ω` of the function field to the origin, in coordinates:
the coordinates of `μ^* ω` at `z₀` along the first factor, reduced along `ι₂`. -/
noncomputable def θ : G.hom.KaehlerStalk (genericPoint G.left) →ₗ[G.left.presheaf.stalk
    (genericPoint G.left)] (Fin (n G) → G.left.presheaf.stalk (genericPoint G.left)) where
  toFun ω l := ((ι₂ G).left.stalkMap (genericPoint G.left)).hom ((basis₀ G).repr
    (Over.kaehlerStalkMap (fst G G * snd G G) (specializes_of_eq (mul_z₀ G)) ω) (Sum.inl l))
  map_add' ω ω' := by
    ext l
    simp only [map_add, FunLike.coe_add, Pi.add_apply]
  map_smul' f ω := by
    ext l
    simp only [LinearMap.map_smulₛₗ, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      map_mul, ι₂_stalkMap_mul, RingHom.id_apply]

/-- The coordinates along the first factor at `z₀`, reduced along `ι₂`. -/
noncomputable def red (v : (G ⊗ G).hom.KaehlerStalk (z₀ G)) :
    Fin (n G) → G.left.presheaf.stalk (genericPoint G.left) :=
  fun l ↦ ((ι₂ G).left.stalkMap (genericPoint G.left)).hom ((basis₀ G).repr v (Sum.inl l))

lemma θ_apply (ω : G.hom.KaehlerStalk (genericPoint G.left)) :
    θ G ω = red G (Over.kaehlerStalkMap (fst G G * snd G G) (specializes_of_eq (mul_z₀ G)) ω) :=
  rfl

lemma red_add (v w) : red G (v + w) = red G v + red G w := by
  ext l; simp [red]

lemma red_smul (c : (G ⊗ G).left.presheaf.stalk (z₀ G)) (v) :
    red G (c • v) = ((ι₂ G).left.stalkMap (genericPoint G.left)).hom c • red G v := by
  ext l; simp [red]

lemma red_basis₀_inr (i : Fin (n G)) : red G (basis₀ G (Sum.inr i)) = 0 := by
  ext l; simp [red]

lemma red_basis₀_inl (i : Fin (n G)) : red G (basis₀ G (Sum.inl i)) = Pi.single i 1 := by
  ext l; simp [red, Finsupp.single_apply, Pi.single_apply, eq_comm]

/-- The diagonal point `(ξ, ξ)`. -/
noncomputable abbrev zΔ : (G ⊗ G).left := (lift (𝟙 G) (𝟙 G)).left (genericPoint G.left)

lemma fst_zΔ : (fst G G).left (zΔ G) = genericPoint G.left := left_apply_of_comp_eq (lift_fst _ _) _

lemma snd_zΔ : (snd G G).left (zΔ G) = genericPoint G.left := left_apply_of_comp_eq (lift_snd _ _) _

lemma shear_z₀ : (shear G).left (z₀ G) = zΔ G := left_apply_of_comp_eq (ι₂_shear G) _

lemma shear_pull_fst (ω : G.hom.KaehlerStalk (genericPoint G.left)) :
    Over.kaehlerStalkMap (shear G) (specializes_of_eq (shear_z₀ G))
      (Over.kaehlerStalkMap (fst G G) (specializes_of_eq (fst_zΔ G)) ω) =
      Over.kaehlerStalkMap (fst G G * snd G G) (specializes_of_eq (mul_z₀ G)) ω :=
  (Over.kaehlerStalkMap_comp_of_eq (shear G) (fst G G) _ (shear_fst G) _ _ _ ω).symm

lemma shear_pull_snd (ω : G.hom.KaehlerStalk (genericPoint G.left)) :
    Over.kaehlerStalkMap (shear G) (specializes_of_eq (shear_z₀ G))
      (Over.kaehlerStalkMap (snd G G) (specializes_of_eq (snd_zΔ G)) ω) =
      Over.kaehlerStalkMap (snd G G) (specializes_of_eq (snd_z₀ G)) ω :=
  (Over.kaehlerStalkMap_comp_of_eq (shear G) (snd G G) _ (shear_snd G) _ _ _ ω).symm

lemma top_le_span_shear :
    ⊤ ≤ Submodule.span ((G ⊗ G).left.presheaf.stalk (z₀ G)) (Set.range (Sum.elim
      (Over.kaehlerStalkMap (fst G G * snd G G) (specializes_of_eq (mul_z₀ G)) ∘
        basisAt G (genericPoint G.left))
      (Over.kaehlerStalkMap (snd G G) (specializes_of_eq (snd_z₀ G)) ∘
        basisAt G (genericPoint G.left)))) := by
  have hΔ := Scheme.Hom.top_le_span_kaehlerStalkMap G.hom G.hom (G ⊗ G).hom (fst G G).left
    (snd G G).left (Over.w _) (Over.w _) (zΔ G)
    (essGenerates_stalkMap_pullback G.hom G.hom (zΔ G))
    (specializes_of_eq (fst_zΔ G)) (specializes_of_eq (fst_zΔ G).symm)
    (specializes_of_eq (snd_zΔ G)) (specializes_of_eq (snd_zΔ G).symm)
    (basisAt G (genericPoint G.left)) (basisAt G (genericPoint G.left))
  have : IsIso (shear G).left := (Over.forget _).map_isIso (shear G)
  have hs := Scheme.Hom.kaehlerStalkMap_surjective _ _ (shear G).left (Over.w _)
    (specializes_of_eq (shear_z₀ G))
    (Scheme.Hom.surjective_stalkMapOfSpecializes _ _ (specializes_of_eq (shear_z₀ G).symm))
  rintro v -
  obtain ⟨w, rfl⟩ := hs v
  have hw : w ∈ Submodule.span _ _ := hΔ trivial
  induction hw using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i | i, rfl⟩
    · refine Submodule.subset_span ⟨Sum.inl i, ?_⟩
      simp only [Sum.elim_inl, Function.comp_apply]
      exact (shear_pull_fst G _).symm
    · refine Submodule.subset_span ⟨Sum.inr i, ?_⟩
      simp only [Sum.elim_inr, Function.comp_apply]
      exact (shear_pull_snd G _).symm
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [LinearMap.map_smulₛₗ]; exact Submodule.smul_mem _ _ hx

lemma θ_surjective : Function.Surjective (θ G) := by
  have key : ∀ v, red G v ∈ LinearMap.range (θ G) := by
    intro v
    have hv : v ∈ Submodule.span _ _ := top_le_span_shear G trivial
    induction hv using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i | i, rfl⟩
      · exact ⟨_, (θ_apply G _).symm⟩
      · have := basis₀_apply G (Sum.inr i)
        simp only [family₀, Sum.elim_inr] at this
        rw [Sum.elim_inr, ← this, red_basis₀_inr]
        exact zero_mem _
    | zero => exact ⟨0, by rw [map_zero]; ext l; simp [red]⟩
    | add x y _ _ hx hy => rw [red_add]; exact add_mem hx hy
    | smul c x _ hx => rw [red_smul]; exact Submodule.smul_mem _ _ hx
  rw [← LinearMap.range_eq_top, eq_top_iff, ← (Pi.basisFun _ (Fin (n G))).span_eq,
    Submodule.span_le]
  rintro _ ⟨l, rfl⟩
  rw [Pi.basisFun_apply, ← red_basis₀_inl]
  exact key _

end InvariantDifferential

end AlgebraicGeometry
