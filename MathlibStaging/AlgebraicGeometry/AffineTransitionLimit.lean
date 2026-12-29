/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import MathlibStaging.Algebra.Category.Ring.FinitePresentation

/-!
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)

/-!
### Base change of a cofiltered limit

For `f : X ⟶ Dᵢ`, the base change `X ×_{Dᵢ} lim Dⱼ` is the limit of the `X ×_{Dᵢ} Dⱼ` for `j ≤ i`
(`AlgebraicGeometry.isLimitPullbackCone`). Schemes over `lim Dⱼ` of this form are said to have the
*model* `X` at the stage `i`.
-/

section pullback

variable {i : I} {X : Scheme.{u}} (f : X ⟶ D.obj i)

/-- Given a diagram `{ Dⱼ }` of schemes and `f : X ⟶ Dᵢ`, this is the diagram of base changes
`{ X ×_{Dᵢ} Dⱼ }_{j ≤ i}`. -/
@[simps obj] noncomputable
def pullbackDiagram : Over i ⥤ Scheme.{u} where
  obj j := pullback f (D.map j.hom)
  map {j k} g := pullback.map _ _ _ _ (𝟙 X) (D.map g.left) (𝟙 _) (by simp)
    (by simp [← D.map_comp, Over.w g])
  map_id j := pullback.hom_ext (by simp) (by simp)
  map_comp g g' := pullback.hom_ext (by simp) (by simp)

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma pullbackDiagram_map_fst {j k : Over i} (g : j ⟶ k) :
    (pullbackDiagram D f).map g ≫ pullback.fst f (D.map k.hom) = pullback.fst _ _ :=
  pullback.lift_fst _ _ _ |>.trans (Category.comp_id _)

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma pullbackDiagram_map_snd {j k : Over i} (g : j ⟶ k) :
    (pullbackDiagram D f).map g ≫ pullback.snd f (D.map k.hom) =
      pullback.snd _ _ ≫ D.map g.left :=
  pullback.lift_snd _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The projections `X ×_{Dᵢ} Dⱼ ⟶ Dⱼ`. -/
@[simps] noncomputable
def pullbackDiagramSnd : pullbackDiagram D f ⟶ Over.forget i ⋙ D where
  app j := pullback.snd _ _
  naturality _ _ g := by simp

set_option backward.isDefEq.respectTransparency false in
/-- The structure morphisms `X ×_{Dᵢ} Dⱼ ⟶ Dᵢ`. -/
@[simps] noncomputable
def pullbackDiagramToBase : pullbackDiagram D f ⟶ (Functor.const _).obj (D.obj i) where
  app j := pullback.fst _ _ ≫ f
  naturality _ _ g := by simp

set_option backward.isDefEq.respectTransparency false in
/-- The cone `X ×_{Dᵢ} lim Dⱼ` over the diagram `{ X ×_{Dᵢ} Dⱼ }_{j ≤ i}`. It is limiting if the
`Dⱼ` are cofiltered (`AlgebraicGeometry.isLimitPullbackCone`). -/
@[simps pt] noncomputable
def pullbackCone : Cone (pullbackDiagram D f) where
  pt := pullback f (c.π.app i)
  π.app j := pullback.map _ _ _ _ (𝟙 X) (c.π.app j.left) (𝟙 _) (by simp) (by simp)
  π.naturality j k g := pullback.hom_ext (by simp) (by simp)

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma pullbackCone_π_app_fst (j : Over i) :
    (pullbackCone D c f).π.app j ≫ pullback.fst f (D.map j.hom) = pullback.fst _ _ :=
  pullback.lift_fst _ _ _ |>.trans (Category.comp_id _)

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma pullbackCone_π_app_snd (j : Over i) :
    (pullbackCone D c f).π.app j ≫ pullback.snd f (D.map j.hom) =
      pullback.snd _ _ ≫ c.π.app j.left :=
  pullback.lift_snd _ _ _

attribute [local instance] CategoryTheory.isConnected_of_hasTerminal

set_option backward.isDefEq.respectTransparency false in
/-- Base change commutes with cofiltered limits of schemes: `X ×_{Dᵢ} lim Dⱼ` is the limit of the
`X ×_{Dᵢ} Dⱼ`. -/
noncomputable
def isLimitPullbackCone [IsCofiltered I] : IsLimit (pullbackCone D c f) :=
  isLimitOfIsPullbackOfIsConnected (pullbackDiagramSnd D f) _ _
    { hom := pullback.snd _ _, w j := by simp }
    (fun j ↦ by
      refine IsPullback.of_right ?_ (by simp) (IsPullback.of_hasPullback f (D.map j.hom))
      simpa using IsPullback.of_hasPullback f (c.π.app i))
    ((Functor.Initial.isLimitWhiskerEquiv (Over.forget i) c).symm hc)

instance [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] {j k : Over i} (g : j ⟶ k) :
    IsAffineHom ((pullbackDiagram D f).map g) :=
  MorphismProperty.pullbackMap (P := isAffineHom) (inferInstanceAs (IsAffineHom (𝟙 X)))
    (inferInstanceAs (IsAffineHom (D.map g.left))) (by simp) (by simp [← D.map_comp, Over.w g])

instance [∀ i, CompactSpace (D.obj i)] [QuasiCompact f] (j : Over i) :
    CompactSpace ((pullbackDiagram D f).obj j) :=
  inferInstanceAs (CompactSpace ↑(pullback f (D.map j.hom)))

set_option backward.isDefEq.respectTransparency false in
instance [∀ i, QuasiSeparatedSpace (D.obj i)] [QuasiSeparated f] (j : Over i) :
    QuasiSeparatedSpace ((pullbackDiagram D f).obj j) :=
  quasiSeparatedSpace_of_quasiSeparated (pullback.snd f (D.map j.hom))

set_option backward.isDefEq.respectTransparency false in
/-- The `Dⱼ`-morphism `X ×_{Dᵢ} Dⱼ ⟶ X' ×_{Dᵢ} Dⱼ` induced by a `Dᵢ`-morphism
`X ×_{Dᵢ} Dⱼ ⟶ X'`. -/
noncomputable def pullbackDiagramLift {X' : Scheme.{u}} (f' : X' ⟶ D.obj i) {j : Over i}
    (b : (pullbackDiagram D f).obj j ⟶ X') (hb : b ≫ f' = pullback.fst _ _ ≫ f) :
    (pullbackDiagram D f).obj j ⟶ (pullbackDiagram D f').obj j :=
  pullback.lift b (pullback.snd _ _) (by rw [hb, pullback.condition])

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma pullbackDiagramLift_fst {X' : Scheme.{u}} (f' : X' ⟶ D.obj i) {j : Over i}
    (b : (pullbackDiagram D f).obj j ⟶ X') (hb : b ≫ f' = pullback.fst _ _ ≫ f) :
    pullbackDiagramLift D f f' b hb ≫ pullback.fst f' (D.map j.hom) = b :=
  pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma pullbackDiagramLift_snd {X' : Scheme.{u}} (f' : X' ⟶ D.obj i) {j : Over i}
    (b : (pullbackDiagram D f).obj j ⟶ X') (hb : b ≫ f' = pullback.fst _ _ ≫ f) :
    pullbackDiagramLift D f f' b hb ≫ pullback.snd f' (D.map j.hom) = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

variable [IsCofiltered I] [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
  [∀ i, CompactSpace (D.obj i)]

include hc in
/-- **Equality of morphisms descends to a finite stage** (EGA IV, 8.8.2 (i)). Let `{ Dⱼ }` be a
cofiltered diagram of quasi-compact schemes with affine transition maps, `X ⟶ Dᵢ` quasi-compact
and `Y ⟶ Dᵢ` locally of finite type. If two `Dᵢ`-morphisms `X ×_{Dᵢ} Dⱼ ⟶ Y` agree on
`X ×_{Dᵢ} lim Dⱼ`, they agree on `X ×_{Dᵢ} Dₖ` for some `k ≤ j`. -/
lemma Scheme.exists_map_comp_eq_of_isLimit [QuasiCompact f] {Y : Scheme.{u}} (g : Y ⟶ D.obj i)
    [LocallyOfFiniteType g] {j : Over i} (b₁ b₂ : (pullbackDiagram D f).obj j ⟶ Y)
    (hb₁ : b₁ ≫ g = pullback.fst _ _ ≫ f) (hb₂ : b₂ ≫ g = pullback.fst _ _ ≫ f)
    (e : (pullbackCone D c f).π.app j ≫ b₁ = (pullbackCone D c f).π.app j ≫ b₂) :
    ∃ (k : Over i) (h : k ⟶ j),
      (pullbackDiagram D f).map h ≫ b₁ = (pullbackDiagram D f).map h ≫ b₂ :=
  Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType _ (pullbackDiagramToBase D f) g _
    (isLimitPullbackCone D c hc f) b₁ b₂ hb₁.symm hb₂.symm e

variable [∀ i, QuasiSeparatedSpace (D.obj i)]

set_option backward.isDefEq.respectTransparency false in
include hc in
/-- **Morphisms descend to a finite stage** (EGA IV, 8.8.2 (i)). Let `{ Dⱼ }` be a cofiltered
diagram of qcqs schemes with affine transition maps, `X ⟶ Dᵢ` qcqs and `Y ⟶ Dᵢ` locally of finite
presentation. Then every `Dᵢ`-morphism `X ×_{Dᵢ} lim Dⱼ ⟶ Y` factors through `X ×_{Dᵢ} Dⱼ` for
some `j ≤ i`. -/
lemma Scheme.exists_hom_of_isLimit [QuasiCompact f] [QuasiSeparated f] {Y : Scheme.{u}}
    (g : Y ⟶ D.obj i) [LocallyOfFinitePresentation g] (a : pullback f (c.π.app i) ⟶ Y)
    (ha : a ≫ g = pullback.fst _ _ ≫ f) :
    ∃ (j : Over i) (b : (pullbackDiagram D f).obj j ⟶ Y),
      b ≫ g = pullback.fst _ _ ≫ f ∧ (pullbackCone D c f).π.app j ≫ b = a := by
  obtain ⟨j, b, hb, hb'⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation _
    (pullbackDiagramToBase D f) g _ (isLimitPullbackCone D c hc f) a (by ext j; simp [ha])
  exact ⟨j, b, by simpa using hb', hb⟩

set_option backward.isDefEq.respectTransparency false in
include hc in
/-- **Isomorphisms of models descend to a finite stage** (EGA IV, 8.8.2 (i)). Let `{ Dⱼ }` be a
cofiltered diagram of qcqs schemes with affine transition maps and `X ⟶ Dᵢ`, `X' ⟶ Dᵢ` of finite
presentation. Then every isomorphism `X ×_{Dᵢ} lim Dⱼ ≅ X' ×_{Dᵢ} lim Dⱼ` over `lim Dⱼ` is the base
change of an isomorphism `X ×_{Dᵢ} Dⱼ ≅ X' ×_{Dᵢ} Dⱼ` over `Dⱼ` for some `j ≤ i`. -/
lemma Scheme.exists_iso_of_isLimit [QuasiCompact f] [QuasiSeparated f]
    [LocallyOfFinitePresentation f] {X' : Scheme.{u}} (f' : X' ⟶ D.obj i) [QuasiCompact f']
    [QuasiSeparated f'] [LocallyOfFinitePresentation f']
    (e : pullback f (c.π.app i) ≅ pullback f' (c.π.app i))
    (he : e.hom ≫ pullback.snd _ _ = pullback.snd _ _) :
    ∃ (j : Over i) (e' : (pullbackDiagram D f).obj j ≅ (pullbackDiagram D f').obj j),
      e'.hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧
        (pullbackCone D c f).π.app j ≫ e'.hom = e.hom ≫ (pullbackCone D c f').π.app j := by
  have he' : e.inv ≫ pullback.snd _ _ = pullback.snd _ _ := by rw [← he, e.inv_hom_id_assoc]
  -- Descend `e` and `e⁻¹`, composed with the first projections, to a common stage `k`.
  obtain ⟨k₁, b, hb, hb'⟩ := Scheme.exists_hom_of_isLimit D c hc f f' (e.hom ≫ pullback.fst _ _)
    (by rw [Category.assoc, pullback.condition, reassoc_of% he, ← pullback.condition])
  obtain ⟨k₂, b', hb₂, hb₂'⟩ := Scheme.exists_hom_of_isLimit D c hc f' f
    (e.inv ≫ pullback.fst _ _)
    (by rw [Category.assoc, pullback.condition, reassoc_of% he', ← pullback.condition])
  obtain ⟨k, m₁, m₂, -⟩ := IsCofilteredOrEmpty.cone_objs k₁ k₂
  let β := (pullbackDiagram D f).map m₁ ≫ b
  let β' := (pullbackDiagram D f').map m₂ ≫ b'
  have hβ : β ≫ f' = pullback.fst _ _ ≫ f := by simp [β, hb]
  have hβ' : β' ≫ f = pullback.fst _ _ ≫ f' := by simp [β', hb₂]
  have hcβ : (pullbackCone D c f).π.app k ≫ β = e.hom ≫ pullback.fst _ _ := by
    rw [← hb', ← (pullbackCone D c f).w m₁, Category.assoc]
  have hcβ' : (pullbackCone D c f').π.app k ≫ β' = e.inv ≫ pullback.fst _ _ := by
    rw [← hb₂', ← (pullbackCone D c f').w m₂, Category.assoc]
  -- The induced morphisms `φ` and `ψ` are inverse to each other at some stage `l ≤ k`.
  let φ := pullbackDiagramLift D f f' β hβ
  let ψ := pullbackDiagramLift D f' f β' hβ'
  have hφ : (pullbackCone D c f).π.app k ≫ φ = e.hom ≫ (pullbackCone D c f').π.app k :=
    pullback.hom_ext (by simp [φ, hcβ]) (by simp [φ, reassoc_of% he])
  have hψ : (pullbackCone D c f').π.app k ≫ ψ = e.inv ≫ (pullbackCone D c f).π.app k :=
    pullback.hom_ext (by simp [ψ, hcβ']) (by simp [ψ, reassoc_of% he'])
  obtain ⟨l₁, n₁, hn₁⟩ := Scheme.exists_map_comp_eq_of_isLimit D c hc f f
    (φ ≫ ψ ≫ pullback.fst _ _) (pullback.fst _ _) (by simp [φ, ψ, hβ', hβ]) rfl
    (by rw [reassoc_of% hφ, reassoc_of% hψ, e.hom_inv_id_assoc])
  obtain ⟨l₂, n₂, hn₂⟩ := Scheme.exists_map_comp_eq_of_isLimit D c hc f' f'
    (ψ ≫ φ ≫ pullback.fst _ _) (pullback.fst _ _) (by simp [φ, ψ, hβ', hβ]) rfl
    (by rw [reassoc_of% hψ, reassoc_of% hφ, e.inv_hom_id_assoc])
  obtain ⟨l₀, p₁, p₂, -⟩ := IsCofilteredOrEmpty.cone_objs l₁ l₂
  obtain ⟨l, q, hq⟩ := IsCofilteredOrEmpty.cone_maps (p₁ ≫ n₁) (p₂ ≫ n₂)
  let n := q ≫ p₁ ≫ n₁
  have hn₁' : (pullbackDiagram D f).map n ≫ φ ≫ ψ ≫ pullback.fst _ _ =
      (pullbackDiagram D f).map n ≫ pullback.fst _ _ := by
    simp only [n, Functor.map_comp, Category.assoc, hn₁]
  have hn₂' : (pullbackDiagram D f').map n ≫ ψ ≫ φ ≫ pullback.fst _ _ =
      (pullbackDiagram D f').map n ≫ pullback.fst _ _ := by
    simp only [n, hq, Functor.map_comp, Category.assoc, hn₂]
  let φ' := pullbackDiagramLift D f f' ((pullbackDiagram D f).map n ≫ β) (by simp [hβ])
  let ψ' := pullbackDiagramLift D f' f ((pullbackDiagram D f').map n ≫ β') (by simp [hβ'])
  have hφ' : φ' ≫ (pullbackDiagram D f').map n = (pullbackDiagram D f).map n ≫ φ :=
    pullback.hom_ext (by simp [φ', φ]) (by simp [φ', φ])
  have hψ' : ψ' ≫ (pullbackDiagram D f).map n = (pullbackDiagram D f').map n ≫ ψ :=
    pullback.hom_ext (by simp [ψ', ψ]) (by simp [ψ', ψ])
  refine ⟨l, ⟨φ', ψ', pullback.hom_ext ?_ (by simp [φ', ψ']),
    pullback.hom_ext ?_ (by simp [φ', ψ'])⟩, by simp [φ'], pullback.hom_ext ?_ ?_⟩
  · calc (φ' ≫ ψ') ≫ pullback.fst _ _
        = φ' ≫ ψ' ≫ (pullbackDiagram D f).map n ≫ pullback.fst _ _ := by simp
      _ = (pullbackDiagram D f).map n ≫ φ ≫ ψ ≫ pullback.fst _ _ := by
        rw [reassoc_of% hψ', reassoc_of% hφ']
      _ = 𝟙 _ ≫ pullback.fst _ _ := by rw [hn₁']; simp
  · calc (ψ' ≫ φ') ≫ pullback.fst _ _
        = ψ' ≫ φ' ≫ (pullbackDiagram D f').map n ≫ pullback.fst _ _ := by simp
      _ = (pullbackDiagram D f').map n ≫ ψ ≫ φ ≫ pullback.fst _ _ := by
        rw [reassoc_of% hφ', reassoc_of% hψ']
      _ = 𝟙 _ ≫ pullback.fst _ _ := by rw [hn₂']; simp
  · simp only [Category.assoc, φ', pullbackDiagramLift_fst, pullbackCone_π_app_fst]
    rw [(pullbackCone D c f).w_assoc n, hcβ]
  · simp [φ', reassoc_of% he]

end pullback

/-!
### Models of affine schemes of finite presentation
-/

section affine

variable [IsCofiltered I] [∀ i, IsAffine (D.obj i)]

include hc in
/-- **Affine schemes of finite presentation descend to a finite stage** (EGA IV, 8.8.2 (ii), affine
case). Let `{ Dᵢ }` be a cofiltered diagram of affine schemes. Then every affine scheme `Y` of
finite presentation over `lim Dᵢ` is the base change of an affine scheme `X` of finite
presentation over some `Dᵢ`. For the uniqueness of the model, see
`AlgebraicGeometry.Scheme.exists_iso_of_isLimit`. -/
lemma Scheme.exists_isPullback_of_isAffine_of_isLimit {Y : Scheme.{u}} [IsAffine Y] (g : Y ⟶ c.pt)
    [LocallyOfFinitePresentation g] :
    ∃ (i : I) (X : Scheme.{u}) (f : X ⟶ D.obj i) (h : Y ⟶ X),
      IsAffine X ∧ LocallyOfFinitePresentation f ∧ IsPullback h g f (c.π.app i) := by
  have : IsAffine c.pt := isAffine_of_isLimit _ hc
  obtain ⟨hΓ⟩ := nonempty_isColimit_Γ_mapCocone D c hc
  have hg : g.appTop.hom.FinitePresentation :=
    (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFinitePresentation)).mp ‹_›
  obtain ⟨⟨i⟩, S, fᵢ, gS, hfᵢ, hpush⟩ :=
    CommRingCat.exists_isPushout_of_isColimit_of_finitePresentation hΓ g.appTop hg
  obtain ⟨fᵢ, rfl⟩ : ∃ f' : Γ(D.obj i, ⊤) ⟶ S, f' = fᵢ := ⟨fᵢ, rfl⟩
  have : LocallyOfFinitePresentation (Spec.map fᵢ) := HasRingHomProperty.Spec_iff.mpr hfᵢ
  refine ⟨i, Spec S, Spec.map fᵢ ≫ (D.obj i).isoSpec.inv, Y.isoSpec.hom ≫ Spec.map gS,
    inferInstance, inferInstance, ?_⟩
  refine (isPullback_SpecMap_of_isPushout _ _ _ _ hpush).of_iso Y.isoSpec.symm (Iso.refl _)
    c.pt.isoSpec.symm (D.obj i).isoSpec.symm (by simp) ?_ (by simp) ?_
  · simp [Scheme.isoSpec_inv_naturality]
  · simp [Scheme.isoSpec_inv_naturality]

end affine

end AlgebraicGeometry
