/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import MathlibStaging.Algebra.Category.Ring.FinitePresentation
public import MathlibStaging.AlgebraicGeometry.Gluing
public import MathlibStaging.AlgebraicGeometry.Morphisms.QuasiSeparated
public import MathlibStaging.CategoryTheory.Comma.Over.Pullback

/-!
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)

-- Base change of a cofiltered limit: for `f : X ⟶ Dᵢ`, the base change `X ×_{Dᵢ} lim Dⱼ` is the
-- limit of the `X ×_{Dᵢ} Dⱼ` for `j ≤ i` (`AlgebraicGeometry.isLimitBaseChangeCone`); `X` is a
-- *model* of `X ×_{Dᵢ} lim Dⱼ` at the stage `i`.

section pullback

variable {i : I} {X : Scheme.{u}} (f : X ⟶ D.obj i)

/-- Given a diagram `{ Dⱼ }` of schemes and `f : X ⟶ Dᵢ`, this is the diagram of base changes
`{ X ×_{Dᵢ} Dⱼ }_{j ≤ i}`. -/
@[simps obj] noncomputable
def baseChangeDiagram : Over i ⥤ Scheme.{u} where
  obj j := pullback f (D.map j.hom)
  map {j k} g := pullback.map _ _ _ _ (𝟙 X) (D.map g.left) (𝟙 _) (by simp)
    (by simp [← D.map_comp, Over.w g])
  map_id j := pullback.hom_ext (by simp) (by simp)
  map_comp g g' := pullback.hom_ext (by simp) (by simp)

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma baseChangeDiagram_map_fst {j k : Over i} (g : j ⟶ k) :
    (baseChangeDiagram D f).map g ≫ pullback.fst f (D.map k.hom) = pullback.fst _ _ :=
  pullback.lift_fst _ _ _ |>.trans (Category.comp_id _)

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma baseChangeDiagram_map_snd {j k : Over i} (g : j ⟶ k) :
    (baseChangeDiagram D f).map g ≫ pullback.snd f (D.map k.hom) =
      pullback.snd _ _ ≫ D.map g.left :=
  pullback.lift_snd _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The projections `X ×_{Dᵢ} Dⱼ ⟶ Dⱼ`. -/
@[simps] noncomputable
def baseChangeDiagramSnd : baseChangeDiagram D f ⟶ Over.forget i ⋙ D where
  app j := pullback.snd _ _
  naturality _ _ g := by simp

/-- The structure morphisms `X ×_{Dᵢ} Dⱼ ⟶ Dᵢ`. -/
@[simps] noncomputable
def baseChangeDiagramToBase : baseChangeDiagram D f ⟶ (Functor.const _).obj (D.obj i) where
  app j := pullback.fst _ _ ≫ f
  naturality _ _ g := by simp

set_option backward.isDefEq.respectTransparency false in
/-- The cone `X ×_{Dᵢ} lim Dⱼ` over the diagram `{ X ×_{Dᵢ} Dⱼ }_{j ≤ i}`. It is limiting if the
`Dⱼ` are cofiltered (`AlgebraicGeometry.isLimitBaseChangeCone`). -/
@[simps pt] noncomputable
def baseChangeCone : Cone (baseChangeDiagram D f) where
  pt := pullback f (c.π.app i)
  π.app j := pullback.map _ _ _ _ (𝟙 X) (c.π.app j.left) (𝟙 _) (by simp) (by simp)
  π.naturality j k g := pullback.hom_ext (by simp) (by simp)

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma baseChangeCone_π_app_fst (j : Over i) :
    (baseChangeCone D c f).π.app j ≫ pullback.fst f (D.map j.hom) = pullback.fst _ _ :=
  pullback.lift_fst _ _ _ |>.trans (Category.comp_id _)

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma baseChangeCone_π_app_snd (j : Over i) :
    (baseChangeCone D c f).π.app j ≫ pullback.snd f (D.map j.hom) =
      pullback.snd _ _ ≫ c.π.app j.left :=
  pullback.lift_snd _ _ _

attribute [local instance] CategoryTheory.isConnected_of_hasTerminal

set_option backward.isDefEq.respectTransparency false in
/-- Base change commutes with cofiltered limits of schemes: `X ×_{Dᵢ} lim Dⱼ` is the limit of the
`X ×_{Dᵢ} Dⱼ`. -/
noncomputable
def isLimitBaseChangeCone [IsCofiltered I] : IsLimit (baseChangeCone D c f) :=
  isLimitOfIsPullbackOfIsConnected (baseChangeDiagramSnd D f) _ _
    { hom := pullback.snd _ _, w j := by simp }
    (fun j ↦ by
      refine IsPullback.of_right ?_ (by simp) (IsPullback.of_hasPullback f (D.map j.hom))
      simpa using IsPullback.of_hasPullback f (c.π.app i))
    ((Functor.Initial.isLimitWhiskerEquiv (Over.forget i) c).symm hc)

instance [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] {j k : Over i} (g : j ⟶ k) :
    IsAffineHom ((baseChangeDiagram D f).map g) :=
  MorphismProperty.pullbackMap (P := isAffineHom) (inferInstanceAs (IsAffineHom (𝟙 X)))
    (inferInstanceAs (IsAffineHom (D.map g.left))) (by simp) (by simp [← D.map_comp, Over.w g])

instance [∀ i, CompactSpace (D.obj i)] [QuasiCompact f] (j : Over i) :
    CompactSpace ((baseChangeDiagram D f).obj j) :=
  inferInstanceAs (CompactSpace ↑(pullback f (D.map j.hom)))

set_option backward.isDefEq.respectTransparency false in
instance [∀ i, QuasiSeparatedSpace (D.obj i)] [QuasiSeparated f] (j : Over i) :
    QuasiSeparatedSpace ((baseChangeDiagram D f).obj j) :=
  quasiSeparatedSpace_of_quasiSeparated (pullback.snd f (D.map j.hom))

set_option backward.isDefEq.respectTransparency false in
/-- The `Dⱼ`-morphism `X ×_{Dᵢ} Dⱼ ⟶ X' ×_{Dᵢ} Dⱼ` induced by a `Dᵢ`-morphism
`X ×_{Dᵢ} Dⱼ ⟶ X'`. -/
noncomputable def baseChangeDiagramLift {X' : Scheme.{u}} (f' : X' ⟶ D.obj i) {j : Over i}
    (b : (baseChangeDiagram D f).obj j ⟶ X') (hb : b ≫ f' = pullback.fst _ _ ≫ f) :
    (baseChangeDiagram D f).obj j ⟶ (baseChangeDiagram D f').obj j :=
  pullback.lift b (pullback.snd _ _) (by rw [hb, pullback.condition])

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma baseChangeDiagramLift_fst {X' : Scheme.{u}} (f' : X' ⟶ D.obj i) {j : Over i}
    (b : (baseChangeDiagram D f).obj j ⟶ X') (hb : b ≫ f' = pullback.fst _ _ ≫ f) :
    baseChangeDiagramLift D f f' b hb ≫ pullback.fst f' (D.map j.hom) = b :=
  pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma baseChangeDiagramLift_snd {X' : Scheme.{u}} (f' : X' ⟶ D.obj i) {j : Over i}
    (b : (baseChangeDiagram D f).obj j ⟶ X') (hb : b ≫ f' = pullback.fst _ _ ≫ f) :
    baseChangeDiagramLift D f f' b hb ≫ pullback.snd f' (D.map j.hom) = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

@[reassoc]
lemma baseChangeDiagram_map_fst_mk {j : Over i} {k : I} {g : k ⟶ i} (n : j ⟶ Over.mk g) :
    (baseChangeDiagram D f).map n ≫ pullback.fst f (D.map g) = pullback.fst _ _ :=
  baseChangeDiagram_map_fst D f n

@[reassoc]
lemma baseChangeCone_π_app_mk_fst {j : I} (g : j ⟶ i) :
    (baseChangeCone D c f).π.app (Over.mk g) ≫ pullback.fst f (D.map g) = pullback.fst _ _ :=
  baseChangeCone_π_app_fst D c f (Over.mk g)

@[reassoc]
lemma baseChangeCone_π_app_mk_snd {j : I} (g : j ⟶ i) :
    (baseChangeCone D c f).π.app (Over.mk g) ≫ pullback.snd f (D.map g) =
      pullback.snd _ _ ≫ c.π.app j :=
  baseChangeCone_π_app_snd D c f (Over.mk g)

@[reassoc]
lemma baseChangeDiagramLift_fst_mk {X' : Scheme.{u}} (f' : X' ⟶ D.obj i) {j : I} {g : j ⟶ i}
    (b : (baseChangeDiagram D f).obj (Over.mk g) ⟶ X') (hb : b ≫ f' = pullback.fst _ _ ≫ f) :
    baseChangeDiagramLift D f f' b hb ≫ pullback.fst f' (D.map g) = b :=
  baseChangeDiagramLift_fst D f f' b hb

@[reassoc]
lemma baseChangeDiagramLift_snd_mk {X' : Scheme.{u}} (f' : X' ⟶ D.obj i) {j : I} {g : j ⟶ i}
    (b : (baseChangeDiagram D f).obj (Over.mk g) ⟶ X') (hb : b ≫ f' = pullback.fst _ _ ≫ f) :
    baseChangeDiagramLift D f f' b hb ≫ pullback.snd f' (D.map g) = pullback.snd _ _ :=
  baseChangeDiagramLift_snd D f f' b hb

variable [IsCofiltered I] [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
  [∀ i, CompactSpace (D.obj i)]

include hc in
/-- **Equality of morphisms descends to a finite stage** (EGA IV, 8.8.2 (i)). Let `{ Dⱼ }` be a
cofiltered diagram of quasi-compact schemes with affine transition maps, `X ⟶ Dᵢ` quasi-compact
and `Y ⟶ Dᵢ` locally of finite type. If two `Dᵢ`-morphisms `X ×_{Dᵢ} Dⱼ ⟶ Y` agree on
`X ×_{Dᵢ} lim Dⱼ`, they agree on `X ×_{Dᵢ} Dₖ` for some `k ≤ j`. -/
lemma Scheme.exists_map_comp_eq_of_isLimit [QuasiCompact f] {Y : Scheme.{u}} (g : Y ⟶ D.obj i)
    [LocallyOfFiniteType g] {j : Over i} (b₁ b₂ : (baseChangeDiagram D f).obj j ⟶ Y)
    (hb₁ : b₁ ≫ g = pullback.fst _ _ ≫ f) (hb₂ : b₂ ≫ g = pullback.fst _ _ ≫ f)
    (e : (baseChangeCone D c f).π.app j ≫ b₁ = (baseChangeCone D c f).π.app j ≫ b₂) :
    ∃ (k : Over i) (h : k ⟶ j),
      (baseChangeDiagram D f).map h ≫ b₁ = (baseChangeDiagram D f).map h ≫ b₂ :=
  Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType _ (baseChangeDiagramToBase D f) g _
    (isLimitBaseChangeCone D c hc f) b₁ b₂ hb₁.symm hb₂.symm e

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
    ∃ (j : Over i) (b : (baseChangeDiagram D f).obj j ⟶ Y),
      b ≫ g = pullback.fst _ _ ≫ f ∧ (baseChangeCone D c f).π.app j ≫ b = a := by
  obtain ⟨j, b, hb, hb'⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation _
    (baseChangeDiagramToBase D f) g _ (isLimitBaseChangeCone D c hc f) a (by ext j; simp [ha])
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
    ∃ (j : Over i) (e' : (baseChangeDiagram D f).obj j ≅ (baseChangeDiagram D f').obj j),
      e'.hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧
        (baseChangeCone D c f).π.app j ≫ e'.hom = e.hom ≫ (baseChangeCone D c f').π.app j := by
  have he' : e.inv ≫ pullback.snd _ _ = pullback.snd _ _ := by rw [← he, e.inv_hom_id_assoc]
  -- Descend `e` and `e⁻¹`, composed with the first projections, to a common stage `k`.
  obtain ⟨k₁, b, hb, hb'⟩ := Scheme.exists_hom_of_isLimit D c hc f f' (e.hom ≫ pullback.fst _ _)
    (by rw [Category.assoc, pullback.condition, reassoc_of% he, ← pullback.condition])
  obtain ⟨k₂, b', hb₂, hb₂'⟩ := Scheme.exists_hom_of_isLimit D c hc f' f
    (e.inv ≫ pullback.fst _ _)
    (by rw [Category.assoc, pullback.condition, reassoc_of% he', ← pullback.condition])
  obtain ⟨k, m₁, m₂, -⟩ := IsCofilteredOrEmpty.cone_objs k₁ k₂
  let β := (baseChangeDiagram D f).map m₁ ≫ b
  let β' := (baseChangeDiagram D f').map m₂ ≫ b'
  have hβ : β ≫ f' = pullback.fst _ _ ≫ f := by simp [β, hb]
  have hβ' : β' ≫ f = pullback.fst _ _ ≫ f' := by simp [β', hb₂]
  have hcβ : (baseChangeCone D c f).π.app k ≫ β = e.hom ≫ pullback.fst _ _ := by
    rw [← hb', ← (baseChangeCone D c f).w m₁, Category.assoc]
  have hcβ' : (baseChangeCone D c f').π.app k ≫ β' = e.inv ≫ pullback.fst _ _ := by
    rw [← hb₂', ← (baseChangeCone D c f').w m₂, Category.assoc]
  -- The induced morphisms `φ` and `ψ` are inverse to each other at some stage `l ≤ k`.
  let φ := baseChangeDiagramLift D f f' β hβ
  let ψ := baseChangeDiagramLift D f' f β' hβ'
  have hφ : (baseChangeCone D c f).π.app k ≫ φ = e.hom ≫ (baseChangeCone D c f').π.app k :=
    pullback.hom_ext (by simp [φ, hcβ]) (by simp [φ, reassoc_of% he])
  have hψ : (baseChangeCone D c f').π.app k ≫ ψ = e.inv ≫ (baseChangeCone D c f).π.app k :=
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
  have hn₁' : (baseChangeDiagram D f).map n ≫ φ ≫ ψ ≫ pullback.fst _ _ =
      (baseChangeDiagram D f).map n ≫ pullback.fst _ _ := by
    simp only [n, Functor.map_comp, Category.assoc, hn₁]
  have hn₂' : (baseChangeDiagram D f').map n ≫ ψ ≫ φ ≫ pullback.fst _ _ =
      (baseChangeDiagram D f').map n ≫ pullback.fst _ _ := by
    simp only [n, hq, Functor.map_comp, Category.assoc, hn₂]
  let φ' := baseChangeDiagramLift D f f' ((baseChangeDiagram D f).map n ≫ β) (by simp [hβ])
  let ψ' := baseChangeDiagramLift D f' f ((baseChangeDiagram D f').map n ≫ β') (by simp [hβ'])
  have hφ' : φ' ≫ (baseChangeDiagram D f').map n = (baseChangeDiagram D f).map n ≫ φ :=
    pullback.hom_ext (by simp [φ', φ]) (by simp [φ', φ])
  have hψ' : ψ' ≫ (baseChangeDiagram D f).map n = (baseChangeDiagram D f').map n ≫ ψ :=
    pullback.hom_ext (by simp [ψ', ψ]) (by simp [ψ', ψ])
  refine ⟨l, ⟨φ', ψ', pullback.hom_ext ?_ (by simp [φ', ψ']),
    pullback.hom_ext ?_ (by simp [φ', ψ'])⟩, by simp [φ'], pullback.hom_ext ?_ ?_⟩
  · calc (φ' ≫ ψ') ≫ pullback.fst _ _
        = φ' ≫ ψ' ≫ (baseChangeDiagram D f).map n ≫ pullback.fst _ _ := by simp
      _ = (baseChangeDiagram D f).map n ≫ φ ≫ ψ ≫ pullback.fst _ _ := by
        rw [reassoc_of% hψ', reassoc_of% hφ']
      _ = 𝟙 _ ≫ pullback.fst _ _ := by rw [hn₁']; simp
  · calc (ψ' ≫ φ') ≫ pullback.fst _ _
        = ψ' ≫ φ' ≫ (baseChangeDiagram D f').map n ≫ pullback.fst _ _ := by simp
      _ = (baseChangeDiagram D f').map n ≫ ψ ≫ φ ≫ pullback.fst _ _ := by
        rw [reassoc_of% hφ', reassoc_of% hψ']
      _ = 𝟙 _ ≫ pullback.fst _ _ := by rw [hn₂']; simp
  · simp only [Category.assoc, φ', baseChangeDiagramLift_fst, baseChangeCone_π_app_fst]
    rw [(baseChangeCone D c f).w_assoc n, hcβ]
  · simp [φ', reassoc_of% he]

end pullback

-- Models of affine schemes of finite presentation.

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

-- Models of schemes of finite presentation over a cofiltered limit.

section model

variable {D}

/-- A *model* at the stage `i` of a scheme `Y` over `lim Dⱼ`: a quasi-compact and quasi-separated
scheme `X` of finite presentation over `Dᵢ` together with a morphism `Y ⟶ X` exhibiting `Y` as the
base change `X ×_{Dᵢ} lim Dⱼ`. -/
structure Scheme.LimitModel {Y : Scheme.{u}} (a : Y ⟶ c.pt) (i : I) where
  /-- The model. -/
  X : Scheme.{u}
  /-- The structure morphism of the model. -/
  f : X ⟶ D.obj i
  /-- The projection from `Y` to the model. -/
  h : Y ⟶ X
  isPullback : IsPullback h a f (c.π.app i)
  quasiCompact : QuasiCompact f := by infer_instance
  quasiSeparated : QuasiSeparated f := by infer_instance
  locallyOfFinitePresentation : LocallyOfFinitePresentation f := by infer_instance

namespace Scheme.LimitModel

attribute [instance] quasiCompact quasiSeparated locallyOfFinitePresentation

variable {c} {Y : Scheme.{u}} {a : Y ⟶ c.pt} {i : I} (M : LimitModel c a i)

@[reassoc]
lemma w : M.h ≫ M.f = a ≫ c.π.app i := M.isPullback.w

/-- A model of `Y` is a model of every scheme isomorphic to `Y` over `lim Dⱼ`. -/
@[simps] noncomputable
def ofIso {Y' : Scheme.{u}} {a' : Y' ⟶ c.pt} (e : Y' ≅ Y) (he : e.hom ≫ a = a') :
    LimitModel c a' i where
  X := M.X
  f := M.f
  h := e.hom ≫ M.h
  isPullback := M.isPullback.of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp)
    (by simp [← he]) (by simp) (by simp)

/-- The model at a later stage `j ⟶ i`: the base change along `Dⱼ ⟶ Dᵢ`. -/
@[simps X f] noncomputable
def map {j : I} (g : j ⟶ i) : LimitModel c a j where
  X := pullback M.f (D.map g)
  f := pullback.snd _ _
  h := pullback.lift M.h (a ≫ c.π.app j) (by rw [M.w, Category.assoc, c.w])
  isPullback := IsPullback.of_right (by simpa [c.w] using M.isPullback) (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback _ _)

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma map_h_fst {j : I} (g : j ⟶ i) : (M.map g).h ≫ pullback.fst _ _ = M.h :=
  pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma map_h_snd {j : I} (g : j ⟶ i) : (M.map g).h ≫ pullback.snd _ _ = a ≫ c.π.app j :=
  pullback.lift_snd _ _ _

set_option backward.isDefEq.respectTransparency false in
lemma map_h_eq {j : I} (g : j ⟶ i) :
    (M.map g).h = M.isPullback.isoPullback.hom ≫ (baseChangeCone D c M.f).π.app (Over.mk g) :=
  pullback.hom_ext (by simp [baseChangeCone_π_app_mk_fst])
    (by simp [baseChangeCone_π_app_mk_snd])

set_option backward.isDefEq.respectTransparency false in
lemma map_h_preimage {j : I} (g : j ⟶ i) (V : M.X.Opens) :
    (M.map g).h ⁻¹ᵁ (pullback.fst M.f (D.map g) ⁻¹ᵁ V) = M.h ⁻¹ᵁ V := by
  rw [← Scheme.Hom.comp_preimage, map_h_fst]

set_option backward.isDefEq.respectTransparency false in
/-- A quasi-compact open of the model pulls back to a quasi-compact open at a later stage. -/
lemma isCompact_fst_preimage [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] {j : I} (g : j ⟶ i)
    {V : M.X.Opens} (hV : IsCompact (V : Set M.X)) :
    IsCompact ((pullback.fst M.f (D.map g) ⁻¹ᵁ V : (M.map g).X.Opens) : Set (M.map g).X) :=
  QuasiCompact.isCompact_preimage (f := pullback.fst M.f (D.map g)) _ V.isOpen hV

variable [∀ i, QuasiSeparatedSpace (D.obj i)]

/-- The restriction of a model to a quasi-compact open `V` of the model: a model of the preimage
of `V`. -/
@[simps X f h] noncomputable
def restrict (V : M.X.Opens) (hV : IsCompact (V : Set M.X)) :
    LimitModel c ((M.h ⁻¹ᵁ V).ι ≫ a) i where
  X := V
  f := V.ι ≫ M.f
  h := M.h ∣_ V
  isPullback := (isPullback_morphismRestrict M.h V).paste_vert M.isPullback
  quasiCompact :=
    have := quasiSeparatedSpace_of_quasiSeparated M.f
    have : CompactSpace V := isCompact_iff_compactSpace.mp hV
    inferInstance

section cofiltered

variable [IsCofiltered I] [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]

omit [∀ i, QuasiSeparatedSpace (D.obj i)] in
set_option backward.isDefEq.respectTransparency false in
include hc in
/-- A quasi-compact open of `Y` is the preimage of a quasi-compact open of the model at a later
stage. -/
lemma exists_map_preimage_eq (O : Y.Opens) (hO : IsCompact (O : Set Y)) :
    ∃ (j : I) (g : j ⟶ i) (V : (M.map g).X.Opens),
      IsCompact (V : Set (M.map g).X) ∧ (M.map g).h ⁻¹ᵁ V = O := by
  let e := M.isPullback.isoPullback
  obtain ⟨k, V, hV, hVO⟩ := AlgebraicGeometry.exists_preimage_eq (baseChangeDiagram D M.f)
    (baseChangeCone D c M.f) (isLimitBaseChangeCone D c hc M.f) (e.inv ⁻¹ᵁ O)
    (QuasiCompact.isCompact_preimage _ O.isOpen hO)
  obtain ⟨j, g, rfl⟩ : ∃ (j : I) (g : j ⟶ i), k = Over.mk g := ⟨_, _, rfl⟩
  refine ⟨j, g, V, hV, ?_⟩
  rw [map_h_eq, Scheme.Hom.comp_preimage, hVO, ← Scheme.Hom.comp_preimage, Iso.hom_inv_id,
    Scheme.Hom.id_preimage]

variable [∀ i, CompactSpace (D.obj i)]

set_option backward.isDefEq.respectTransparency false in
include hc in
/-- Two models at the same stage become isomorphic at a later stage. -/
lemma exists_iso (M' : LimitModel c a i) :
    ∃ (j : I) (g : j ⟶ i) (e : (M.map g).X ≅ (M'.map g).X),
      e.hom ≫ (M'.map g).f = (M.map g).f ∧ (M.map g).h ≫ e.hom = (M'.map g).h := by
  obtain ⟨k, e, he, he'⟩ := Scheme.exists_iso_of_isLimit D c hc M.f M'.f
    (M.isPullback.isoPullback.symm ≪≫ M'.isPullback.isoPullback) (by simp)
  obtain ⟨j, g, rfl⟩ : ∃ (j : I) (g : j ⟶ i), k = Over.mk g := ⟨_, _, rfl⟩
  refine ⟨j, g, e, he, ?_⟩
  rw [map_h_eq, map_h_eq, Category.assoc, he']
  simp

set_option backward.isDefEq.respectTransparency false in
include hc in
/-- **Gluing of models.** Let `Y` over `lim Dⱼ` be covered by two opens `W` and `U` with
quasi-compact intersection. If `W` and `U` have models at the stage `i`, then `Y` has a model at
some stage: the pushout of the models of `W` and `U` along descended models of `W ∩ U`. -/
lemma exists_of_sup_eq_top {W U : Y.Opens} (hWU : W ⊔ U = ⊤)
    (hWU' : IsCompact ((W : Set Y) ∩ U)) (M₁ : LimitModel c (W.ι ≫ a) i)
    (M₂ : LimitModel c (U.ι ≫ a) i) : ∃ j, Nonempty (LimitModel c a j) := by
  -- Descend `W ∩ U` to quasi-compact opens `V₁` and `V₂` of the models at a stage `k`.
  have hO₁ : IsCompact ((W.ι ⁻¹ᵁ U : W.toScheme.Opens) : Set W) := by
    have : ((W.ι ⁻¹ᵁ U : W.toScheme.Opens) : Set W) = W.ι ⁻¹' ((W : Set Y) ∩ U) := by
      ext x
      simp
    rw [this, W.ι.isOpenEmbedding.isInducing.isCompact_preimage_iff (by simp)]
    exact hWU'
  have hO₂ : IsCompact ((U.ι ⁻¹ᵁ W : U.toScheme.Opens) : Set U) := by
    have : ((U.ι ⁻¹ᵁ W : U.toScheme.Opens) : Set U) = U.ι ⁻¹' ((U : Set Y) ∩ W) := by
      ext x
      simp
    rw [this, U.ι.isOpenEmbedding.isInducing.isCompact_preimage_iff (by simp), Set.inter_comm]
    exact hWU'
  obtain ⟨k₁, g₁, V₁, hV₁, hV₁'⟩ := M₁.exists_map_preimage_eq hc _ hO₁
  obtain ⟨k₂, g₂, V₂, hV₂, hV₂'⟩ := M₂.exists_map_preimage_eq hc _ hO₂
  obtain ⟨k, m₁, m₂, -⟩ := IsCofilteredOrEmpty.cone_objs k₁ k₂
  set N₁ := (M₁.map g₁).map m₁
  set N₂ := (M₂.map g₂).map m₂
  set V₁' : N₁.X.Opens := pullback.fst (M₁.map g₁).f (D.map m₁) ⁻¹ᵁ V₁
  set V₂' : N₂.X.Opens := pullback.fst (M₂.map g₂).f (D.map m₂) ⁻¹ᵁ V₂
  have hN₁ : N₁.h ⁻¹ᵁ V₁' = W.ι ⁻¹ᵁ U := (map_h_preimage _ _ _).trans hV₁'
  have hN₂ : N₂.h ⁻¹ᵁ V₂' = U.ι ⁻¹ᵁ W := (map_h_preimage _ _ _).trans hV₂'
  have hcV₁' : IsCompact (V₁' : Set N₁.X) := isCompact_fst_preimage _ _ hV₁
  have hcV₂' : IsCompact (V₂' : Set N₂.X) := isCompact_fst_preimage _ _ hV₂
  -- Both restrictions are models of `W ∩ U`, so they become isomorphic at a stage `l`.
  have hr₁ : Set.range (Y.homOfLE (inf_le_left : W ⊓ U ≤ W)) = Set.range (N₁.h ⁻¹ᵁ V₁').ι := by
    rw [← Scheme.Hom.coe_opensRange, ← Scheme.Hom.coe_opensRange, Scheme.opensRange_homOfLE,
      Scheme.Opens.opensRange_ι, hN₁]
    ext x
    simp
  have hr₂ : Set.range (Y.homOfLE (inf_le_right : W ⊓ U ≤ U)) = Set.range (N₂.h ⁻¹ᵁ V₂').ι := by
    rw [← Scheme.Hom.coe_opensRange, ← Scheme.Hom.coe_opensRange, Scheme.opensRange_homOfLE,
      Scheme.Opens.opensRange_ι, hN₂]
    ext x
    simp
  let θ₁ := IsOpenImmersion.isoOfRangeEq _ _ hr₁
  let θ₂ := IsOpenImmersion.isoOfRangeEq _ _ hr₂
  have hθ₁ : θ₁.hom ≫ (N₁.h ⁻¹ᵁ V₁').ι = Y.homOfLE inf_le_left :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hθ₂ : θ₂.hom ≫ (N₂.h ⁻¹ᵁ V₂').ι = Y.homOfLE inf_le_right :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  let R₁ := (N₁.restrict V₁' hcV₁').ofIso (a' := (W ⊓ U).ι ≫ a) θ₁
    (by rw [reassoc_of% hθ₁, Scheme.homOfLE_ι_assoc])
  let R₂ := (N₂.restrict V₂' hcV₂').ofIso (a' := (W ⊓ U).ι ≫ a) θ₂
    (by rw [reassoc_of% hθ₂, Scheme.homOfLE_ι_assoc])
  obtain ⟨l, n, e, he₁, he₂⟩ := R₁.exists_iso hc R₂
  -- Glue the models of `W` and `U` at the stage `l` along `e`.
  set P₁ := N₁.map n
  set P₂ := N₂.map n
  set V₁'' : P₁.X.Opens := pullback.fst N₁.f (D.map n) ⁻¹ᵁ V₁'
  set V₂'' : P₂.X.Opens := pullback.fst N₂.f (D.map n) ⁻¹ᵁ V₂'
  have hP₁ : P₁.h ⁻¹ᵁ V₁'' = W.ι ⁻¹ᵁ U := (map_h_preimage _ _ _).trans hN₁
  have hP₂ : P₂.h ⁻¹ᵁ V₂'' = U.ι ⁻¹ᵁ W := (map_h_preimage _ _ _).trans hN₂
  have sq₁ := (isPullback_morphismRestrict (pullback.fst N₁.f (D.map n)) V₁').paste_vert
    (IsPullback.of_hasPullback _ _)
  have sq₂ := (isPullback_morphismRestrict (pullback.fst N₂.f (D.map n)) V₂').paste_vert
    (IsPullback.of_hasPullback _ _)
  let ψ₁ := (IsPullback.of_hasPullback R₁.f (D.map n)).isoIsPullback _ _ sq₁
  let ψ₂ := (IsPullback.of_hasPullback R₂.f (D.map n)).isoIsPullback _ _ sq₂
  have hψ₁ : ψ₁.inv ≫ pullback.snd R₁.f (D.map n) = V₁''.ι ≫ P₁.f :=
    IsPullback.isoIsPullback_inv_snd _ _ _ _
  have hψ₂ : ψ₂.hom ≫ V₂''.ι ≫ P₂.f = pullback.snd R₂.f (D.map n) :=
    (Category.assoc _ _ _).symm.trans
      (IsPullback.isoIsPullback_hom_snd _ _ (IsPullback.of_hasPullback R₂.f (D.map n)) sq₂)
  have C₁ : Y.homOfLE inf_le_left ≫ P₁.h = (R₁.map n).h ≫ ψ₁.hom ≫ V₁''.ι := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, Category.assoc, map_h_fst, ← morphismRestrict_ι,
        IsPullback.isoIsPullback_hom_fst_assoc, map_h_fst_assoc]
      simp [R₁, reassoc_of% hθ₁]
    · rw [Category.assoc, Category.assoc, Category.assoc, map_h_snd,
        IsPullback.isoIsPullback_hom_snd, map_h_snd]
      simp
  have C₂ : Y.homOfLE inf_le_right ≫ P₂.h = (R₂.map n).h ≫ ψ₂.hom ≫ V₂''.ι := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, Category.assoc, map_h_fst, ← morphismRestrict_ι,
        IsPullback.isoIsPullback_hom_fst_assoc, map_h_fst_assoc]
      simp [R₂, reassoc_of% hθ₂]
    · rw [Category.assoc, Category.assoc, Category.assoc, map_h_snd,
        IsPullback.isoIsPullback_hom_snd, map_h_snd]
      simp
  let u₁ := V₁''.ι
  let u₂ := ψ₁.inv ≫ e.hom ≫ ψ₂.hom ≫ V₂''.ι
  have hs : u₁ ≫ P₁.f = u₂ ≫ P₂.f := by
    simp only [u₁, u₂, Category.assoc]
    rw [hψ₂]
    exact (congrArg (ψ₁.inv ≫ ·) he₁).trans hψ₁ |>.symm
  let s := pushout.desc P₁.f P₂.f hs
  have key : pullback.fst W.ι U.ι ≫ P₁.h ≫ pushout.inl u₁ u₂ =
      pullback.snd W.ι U.ι ≫ P₂.h ≫ pushout.inr u₁ u₂ := by
    rw [← cancel_epi (isPullback_opens_inf W U).isoPullback.hom,
      IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc]
    calc _ = (R₁.map n).h ≫ ψ₁.hom ≫ u₁ ≫ pushout.inl u₁ u₂ := by rw [reassoc_of% C₁]
      _ = (R₁.map n).h ≫ ψ₁.hom ≫ u₂ ≫ pushout.inr u₁ u₂ := by rw [pushout.condition]
      _ = _ := by simp [u₂, reassoc_of% he₂, reassoc_of% C₂]
  let Ω : WalkingPair → Y.Opens := fun | .left => W | .right => U
  let 𝒪 := Y.openCoverOfIsOpenCover Ω
    (top_le_iff.mp (hWU.ge.trans (sup_le (le_iSup Ω .left) (le_iSup Ω .right))))
  let φ : ∀ j, 𝒪.X j ⟶ pushout u₁ u₂ :=
    fun | .left => P₁.h ≫ pushout.inl u₁ u₂ | .right => P₂.h ≫ pushout.inr u₁ u₂
  have hφ (x y : WalkingPair) :
      pullback.fst (𝒪.f x) (𝒪.f y) ≫ φ x = pullback.snd (𝒪.f x) (𝒪.f y) ≫ φ y := by
    rcases x with (_ | _) <;> rcases y with (_ | _)
    · rw [Limits.fst_eq_snd_of_mono_eq]
    · exact key
    · rw [← cancel_epi (pullbackSymmetry _ _).hom, pullbackSymmetry_hom_comp_fst_assoc,
        pullbackSymmetry_hom_comp_snd_assoc]
      exact key.symm
    · rw [Limits.fst_eq_snd_of_mono_eq]
  let h := 𝒪.glueMorphisms φ hφ
  have hhW : W.ι ≫ h = P₁.h ≫ pushout.inl u₁ u₂ := 𝒪.ι_glueMorphisms φ hφ .left
  have hhU : U.ι ≫ h = P₂.h ≫ pushout.inr u₁ u₂ := 𝒪.ι_glueMorphisms φ hφ .right
  have hhW' (y : W) : h y = pushout.inl u₁ u₂ (P₁.h y) := by
    rw [← Scheme.Hom.comp_apply, ← hhW, Scheme.Hom.comp_apply, Scheme.Opens.ι_apply]
  have hhU' (y : U) : h y = pushout.inr u₁ u₂ (P₂.h y) := by
    rw [← Scheme.Hom.comp_apply, ← hhU, Scheme.Hom.comp_apply, Scheme.Opens.ι_apply]
  -- `W` and `U` are the preimages of the two models in the pushout.
  have hu₂ (v : V₁'') : u₂ v ∈ V₂'' := by
    simp only [u₂, Scheme.Hom.comp_apply]
    exact (ψ₂.hom (e.hom (ψ₁.inv v))).property
  have pre₁ : h ⁻¹ᵁ (pushout.inl u₁ u₂).opensRange = W.ι.opensRange := by
    rw [Scheme.Opens.opensRange_ι]
    ext y
    simp only [SetLike.mem_coe, Scheme.Hom.mem_preimage, Scheme.Hom.mem_opensRange]
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hy ↦ ⟨P₁.h ⟨y, hy⟩, (hhW' ⟨y, hy⟩).symm⟩⟩
    rcases TopologicalSpace.Opens.mem_sup.mp (hWU.ge (Set.mem_univ y)) with hy | hy
    · exact hy
    obtain ⟨v, -, hv⟩ := Scheme.exists_eq_of_pushout_inl_eq_inr u₁ u₂ (hx.trans (hhU' ⟨y, hy⟩))
    have : (⟨y, hy⟩ : U) ∈ P₂.h ⁻¹ᵁ V₂'' := (Scheme.Hom.mem_preimage _).mpr (hv ▸ hu₂ v)
    rw [hP₂, Scheme.Hom.mem_preimage] at this
    exact this
  have pre₂ : h ⁻¹ᵁ (pushout.inr u₁ u₂).opensRange = U.ι.opensRange := by
    rw [Scheme.Opens.opensRange_ι]
    ext y
    simp only [SetLike.mem_coe, Scheme.Hom.mem_preimage, Scheme.Hom.mem_opensRange]
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hy ↦ ⟨P₂.h ⟨y, hy⟩, (hhU' ⟨y, hy⟩).symm⟩⟩
    rcases TopologicalSpace.Opens.mem_sup.mp (hWU.ge (Set.mem_univ y)) with hy | hy
    · obtain ⟨v, hv, -⟩ :=
        Scheme.exists_eq_of_pushout_inl_eq_inr u₁ u₂ ((hhW' ⟨y, hy⟩).symm.trans hx.symm)
      have : (⟨y, hy⟩ : W) ∈ P₁.h ⁻¹ᵁ V₁'' := (Scheme.Hom.mem_preimage _).mpr (hv ▸ (v.property))
      rw [hP₁, Scheme.Hom.mem_preimage] at this
      exact this
    · exact hy
  have sqW := IsOpenImmersion.isPullback _ _ _ _ hhW pre₁
  have sqU := IsOpenImmersion.isPullback _ _ _ _ hhU pre₂
  -- The pushout is a quasi-compact and quasi-separated model of finite presentation.
  let 𝒱 := Scheme.pushoutOpenCover u₁ u₂
  have : CompactSpace P₁.X := QuasiCompact.compactSpace_of_compactSpace P₁.f
  have : CompactSpace P₂.X := QuasiCompact.compactSpace_of_compactSpace P₂.f
  have : QuasiSeparatedSpace P₁.X := quasiSeparatedSpace_of_quasiSeparated P₁.f
  have : QuasiSeparatedSpace P₂.X := quasiSeparatedSpace_of_quasiSeparated P₂.f
  have : CompactSpace V₁'' := isCompact_iff_compactSpace.mp (isCompact_fst_preimage _ _ hcV₁')
  have : CompactSpace ↥(pushout u₁ u₂ : Scheme.{u}) :=
    @Scheme.OpenCover.compactSpace _ 𝒱 (inferInstanceAs (Finite WalkingPair))
      (by rintro (_ | _) <;> assumption)
  have : QuasiSeparatedSpace ↥(pushout u₁ u₂ : Scheme.{u}) := by
    refine Scheme.quasiSeparatedSpace_of_sup_eq_top
      (U := (pushout.inl u₁ u₂).opensRange) (V := (pushout.inr u₁ u₂).opensRange) ?_ ?_ ?_ ?_
    · refine top_le_iff.mp fun p _ ↦ ?_
      rcases Scheme.pushout_inl_or_inr u₁ u₂ p with ⟨y, rfl⟩ | ⟨z, rfl⟩
      · exact TopologicalSpace.Opens.mem_sup.mpr (.inl ⟨y, rfl⟩)
      · exact TopologicalSpace.Opens.mem_sup.mpr (.inr ⟨z, rfl⟩)
    · rw [Scheme.Hom.coe_opensRange, ← Set.image_univ]
      exact (pushout.inl u₁ u₂).isOpenEmbedding.isQuasiSeparated_iff.mp isQuasiSeparated_univ
    · rw [Scheme.Hom.coe_opensRange, ← Set.image_univ]
      exact (pushout.inr u₁ u₂).isOpenEmbedding.isQuasiSeparated_iff.mp isQuasiSeparated_univ
    · rw [Scheme.Hom.coe_opensRange, Scheme.Hom.coe_opensRange,
        Scheme.range_pushout_inl_inter_range_pushout_inr]
      exact isCompact_range (u₁ ≫ pushout.inl u₁ u₂).continuous
  have : LocallyOfFinitePresentation s := by
    refine IsZariskiLocalAtSource.of_openCover 𝒱 ?_
    rintro (_ | _)
    · simp only [𝒱, Scheme.pushoutOpenCover_f_left, s, pushout.inl_desc]
      infer_instance
    · simp only [𝒱, Scheme.pushoutOpenCover_f_right, s, pushout.inr_desc]
      infer_instance
  refine ⟨l, ⟨pushout u₁ u₂, s, h, ?_, inferInstance, inferInstance, inferInstance⟩⟩
  refine Scheme.isPullback_of_openCover h a s (c.π.app l) 𝒱 ?_
  rintro (_ | _)
  · exact P₁.isPullback.of_iso sqW.flip.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [Scheme.Cover.pullbackHom, 𝒱])
      (by rw [Iso.refl_hom, Category.comp_id]; exact (sqW.flip.isoPullback_hom_fst_assoc a).symm)
      (by simp [s, 𝒱]) (by simp)
  · exact P₂.isPullback.of_iso sqU.flip.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [Scheme.Cover.pullbackHom, 𝒱])
      (by rw [Iso.refl_hom, Category.comp_id]; exact (sqU.flip.isoPullback_hom_fst_assoc a).symm)
      (by simp [s, 𝒱]) (by simp)

include hc in
/-- If two opens of `Y` with quasi-compact intersection have models, then so does their union. -/
lemma exists_sup {W U : Y.Opens} (hWU : IsCompact ((W : Set Y) ∩ U)) {i₁ i₂ : I}
    (M₁ : LimitModel c (W.ι ≫ a) i₁) (M₂ : LimitModel c (U.ι ≫ a) i₂) :
    ∃ j, Nonempty (LimitModel c ((W ⊔ U).ι ≫ a) j) := by
  obtain ⟨k, m₁, m₂, -⟩ := IsCofilteredOrEmpty.cone_objs i₁ i₂
  set T := W ⊔ U
  have hr {V : Y.Opens} (hV : V ≤ T) : Set.range ((T.ι ⁻¹ᵁ V).ι ≫ T.ι) = Set.range V.ι := by
    rw [← Scheme.Hom.coe_opensRange, ← Scheme.Hom.coe_opensRange, Scheme.Hom.opensRange_comp,
      Scheme.Opens.opensRange_ι, Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι, inf_eq_right.mpr hV]
  let e₁ := IsOpenImmersion.isoOfRangeEq _ _ (hr (le_sup_left : W ≤ T))
  let e₂ := IsOpenImmersion.isoOfRangeEq _ _ (hr (le_sup_right : U ≤ T))
  refine exists_of_sup_eq_top hc (W := T.ι ⁻¹ᵁ W) (U := T.ι ⁻¹ᵁ U) ?_ ?_
    ((M₁.map m₁).ofIso e₁ (by rw [IsOpenImmersion.isoOfRangeEq_hom_fac_assoc, Category.assoc]))
    ((M₂.map m₂).ofIso e₂ (by rw [IsOpenImmersion.isoOfRangeEq_hom_fac_assoc, Category.assoc]))
  · rw [← Scheme.Hom.preimage_sup, Scheme.Opens.ι_preimage_self]
  · have : ((T.ι ⁻¹ᵁ W : T.toScheme.Opens) : Set T) ∩ (T.ι ⁻¹ᵁ U : T.toScheme.Opens) =
        T.ι ⁻¹' ((W : Set Y) ∩ U) := rfl
    rw [this, T.ι.isOpenEmbedding.isInducing.isCompact_preimage_iff]
    · exact hWU
    · rw [Scheme.Opens.range_ι]
      exact Set.inter_subset_left.trans (le_sup_left : W ≤ T)

omit [IsCofiltered I] [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] [∀ i, CompactSpace (D.obj i)]
  in
/-- The empty open of `Y` has a model at every stage. -/
lemma nonempty_bot (i : I) : Nonempty (LimitModel c ((⊥ : Y.Opens).ι ≫ a) i) := by
  let M : LimitModel c (𝟙 c.pt) i := ⟨D.obj i, 𝟙 _, c.π.app i, .id_vert _, inferInstance,
    inferInstance, inferInstance⟩
  have : IsEmpty (⊥ : Y.Opens) := ⟨fun x ↦ x.property⟩
  have : IsEmpty (c.π.app i ⁻¹ᵁ ⊥ : c.pt.Opens) := ⟨fun x ↦ x.property⟩
  exact ⟨(M.restrict ⊥ isCompact_empty).ofIso
    (isInitialOfIsEmpty.uniqueUpToIso isInitialOfIsEmpty) (isInitialOfIsEmpty.hom_ext _ _)⟩

omit [∀ i, CompactSpace (D.obj i)] in
set_option backward.isDefEq.respectTransparency false in
include hc in
/-- An affine open of `Y` lying over an affine open of some `Dᵢ` has a model. -/
lemma exists_of_isAffineOpen {g : Y ⟶ c.pt} [LocallyOfFinitePresentation g] {U : Y.Opens}
    (hU : IsAffineOpen U) {V : (D.obj i).Opens} (hV : IsAffineOpen V)
    (hUV : U ≤ g ⁻¹ᵁ c.π.app i ⁻¹ᵁ V) : ∃ j, Nonempty (LimitModel c (U.ι ≫ g) j) := by
  have (j : Over i) : IsAffine ((opensDiagram D i V).obj j) := hV.preimage _
  have : IsAffine U := hU
  obtain ⟨j, X, f, h, hX, hf, H⟩ := Scheme.exists_isPullback_of_isAffine_of_isLimit
    (opensDiagram D i V) (opensCone D c i V) (isLimitOpensCone D c hc i V) (g.resLE _ U hUV)
  have H' : IsPullback ((opensCone D c i V).π.app j) (c.π.app i ⁻¹ᵁ V).ι
      (D.map j.hom ⁻¹ᵁ V).ι (c.π.app j.left) := by
    refine IsOpenImmersion.isPullback _ _ _ _ (Scheme.Hom.resLE_comp_ι _ _).symm ?_
    rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι, ← Scheme.Hom.comp_preimage, c.w]
  have := H.paste_vert H'
  rw [Scheme.Hom.resLE_comp_ι] at this
  exact ⟨j.left, ⟨X, f ≫ (D.map j.hom ⁻¹ᵁ V).ι, h, this, inferInstance, inferInstance,
    inferInstance⟩⟩

variable [QuasiSeparatedSpace Y]

include hc in
/-- Every quasi-compact open of a qcqs scheme `Y` of finite presentation over `lim Dⱼ` has a
model. -/
lemma exists_of_isCompact {g : Y ⟶ c.pt} [LocallyOfFinitePresentation g] {W : Y.Opens}
    (hW : IsCompact (W : Set Y)) : ∃ j, Nonempty (LimitModel c (W.ι ≫ g) j) := by
  obtain ⟨i₀⟩ := IsCofiltered.nonempty (C := I)
  -- The affine opens lying over affine opens of some `Dᵢ` form a basis of `Y`.
  let B : Set Y.Opens := { U | IsAffineOpen U ∧
    ∃ (i : I) (V : (D.obj i).Opens), IsAffineOpen V ∧ U ≤ g ⁻¹ᵁ c.π.app i ⁻¹ᵁ V }
  have hB : TopologicalSpace.Opens.IsBasis B := by
    refine TopologicalSpace.Opens.isBasis_iff_nbhd.mpr fun {N y} hy ↦ ?_
    obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ := (D.obj i₀).isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (c.π.app i₀ (g y))) isOpen_univ
    obtain ⟨_, ⟨U, hU, rfl⟩, hyU, hUN⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
      (show y ∈ N ⊓ g ⁻¹ᵁ c.π.app i₀ ⁻¹ᵁ V from ⟨hy, hyV⟩) (N ⊓ _).isOpen
    exact ⟨U, ⟨hU, i₀, V, hV, hUN.trans inf_le_right⟩, hyU, hUN.trans inf_le_left⟩
  obtain ⟨s, hsB, hs, rfl⟩ := hB.exists_finite_of_isCompact hW
  -- Glue the models of the finitely many basic opens.
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    rw [sSup_empty]
    exact ⟨i₀, nonempty_bot i₀⟩
  | @insert U s _ hs ih =>
    obtain ⟨hU, i, V, hV, hUV⟩ := hsB (Set.mem_insert_self _ _)
    have hs' : IsCompact ((sSup s : Y.Opens) : Set Y) := by
      simpa using hs.isCompact_biUnion fun U hU ↦ (hsB (Set.mem_insert_of_mem _ hU)).1.isCompact
    obtain ⟨j₁, ⟨M₁⟩⟩ := exists_of_isAffineOpen hc hU hV hUV
    obtain ⟨j₂, ⟨M₂⟩⟩ := ih ((Set.subset_insert _ _).trans hsB) hs'
    rw [sSup_insert]
    exact exists_sup hc (hU.isCompact.inter_of_isOpen hs' U.isOpen (sSup s).isOpen) M₁ M₂

include hc in
/-- A qcqs scheme of finite presentation over `lim Dⱼ` has a model at some stage. -/
lemma exists_nonempty [CompactSpace Y] (g : Y ⟶ c.pt) [LocallyOfFinitePresentation g] :
    ∃ i, Nonempty (LimitModel c g i) := by
  obtain ⟨i, ⟨M⟩⟩ := exists_of_isCompact hc (g := g) (W := ⊤) isCompact_univ
  exact ⟨i, ⟨M.ofIso Y.topIso.symm (by simp)⟩⟩

end cofiltered

end Scheme.LimitModel

variable [IsCofiltered I] [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]

include hc in
/-- A cofiltered limit of quasi-separated schemes with affine transition maps is quasi-separated. -/
lemma Scheme.quasiSeparatedSpace_of_isLimit [∀ i, QuasiSeparatedSpace (D.obj i)] :
    QuasiSeparatedSpace c.pt := by
  obtain ⟨i⟩ := IsCofiltered.nonempty (C := I)
  have := isAffineHom_π_app _ _ hc
  exact quasiSeparatedSpace_of_quasiSeparated (c.π.app i)

variable [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]

include hc in
/-- **Schemes of finite presentation descend to a finite stage** (EGA IV, 8.8.2 (ii)). Let `{ Dᵢ }`
be a cofiltered diagram of qcqs schemes with affine transition maps. Then every qcqs scheme `Y` of
finite presentation over `lim Dᵢ` is the base change of a qcqs scheme `X` of finite presentation
over some `Dᵢ`. The model is unique up to isomorphism at a finite stage, by
`AlgebraicGeometry.Scheme.exists_iso_of_isLimit`. -/
theorem Scheme.exists_isPullback_of_isLimit {Y : Scheme.{u}} (g : Y ⟶ c.pt) [QuasiCompact g]
    [QuasiSeparated g] [LocallyOfFinitePresentation g] :
    ∃ (i : I) (X : Scheme.{u}) (f : X ⟶ D.obj i) (h : Y ⟶ X), QuasiCompact f ∧
      QuasiSeparated f ∧ LocallyOfFinitePresentation f ∧ IsPullback h g f (c.π.app i) := by
  have := Scheme.compactSpace_of_isLimit D c hc
  have := Scheme.quasiSeparatedSpace_of_isLimit c hc
  have := QuasiCompact.compactSpace_of_compactSpace g
  have := quasiSeparatedSpace_of_quasiSeparated g
  obtain ⟨i, ⟨M⟩⟩ := Scheme.LimitModel.exists_nonempty hc g
  exact ⟨i, M.X, M.f, M.h, inferInstance, inferInstance, inferInstance, M.isPullback⟩

end model

-- Properties holding from some stage on.

/-- A property of the morphisms `k ⟶ i` holds *eventually* if it holds for all `m ≫ g` with
`m : k ⟶ j`, for some `g : j ⟶ i`. -/
abbrev EventuallyAt (i : I) (P : ∀ ⦃k : I⦄, (k ⟶ i) → Prop) : Prop :=
  ∃ (j : I) (g : j ⟶ i), ∀ (k : I) (m : k ⟶ j), P (m ≫ g)

namespace EventuallyAt

variable {i : I} {P Q : ∀ ⦃k : I⦄, (k ⟶ i) → Prop}

lemma exists_of (h : EventuallyAt i P) : ∃ (j : I) (g : j ⟶ i), P g := by
  obtain ⟨j, g, hg⟩ := h
  exact ⟨j, g, Category.id_comp g ▸ hg j (𝟙 j)⟩

lemma and [IsCofiltered I] (hP : EventuallyAt i P) (hQ : EventuallyAt i Q) :
    EventuallyAt i fun _ g ↦ P g ∧ Q g := by
  obtain ⟨j₁, g₁, h₁⟩ := hP
  obtain ⟨j₂, g₂, h₂⟩ := hQ
  obtain ⟨j₀, m₁, m₂, -⟩ := IsCofilteredOrEmpty.cone_objs j₁ j₂
  obtain ⟨j, n, hn⟩ := IsCofilteredOrEmpty.cone_maps (m₁ ≫ g₁) (m₂ ≫ g₂)
  refine ⟨j, n ≫ m₁ ≫ g₁, fun k m ↦ ⟨?_, ?_⟩⟩
  · simpa using h₁ k (m ≫ n ≫ m₁)
  · rw [hn]
    simpa using h₂ k (m ≫ n ≫ m₂)

end EventuallyAt

-- Descent of morphisms and their equalities, in terms of `Over.pullback`.

section Over

variable {D} {i j : I}

/-- The base change from `Dᵢ` to `lim Dₖ` is the base change from `Dᵢ` to `Dⱼ` followed by the
one from `Dⱼ` to `lim Dₖ`, for `j ⟶ i`. -/
noncomputable abbrev Over.pullbackπIso (g : j ⟶ i) :
    Over.pullback (D.map g) ⋙ Over.pullback (X := c.pt) (c.π.app j) ≅
      Over.pullback (X := c.pt) (c.π.app i) :=
  Over.pullbackCompIso _ _ _ (c.w g)

variable [IsCofiltered I] [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
  [∀ i, CompactSpace (D.obj i)]

set_option backward.isDefEq.respectTransparency false in
include hc in
/-- **Equalities of morphisms descend to a finite stage**, for `Over.pullback`: two morphisms
`X ⟶ Y` over `Dᵢ`, with `X` quasi-compact and `Y` locally of finite type, that agree after base
change to `lim Dₖ` agree after base change to every `Dₖ` from some stage on. -/
lemma Over.exists_pullback_map_eq_of_isLimit {X Y : Over (D.obj i)} [QuasiCompact X.hom]
    [LocallyOfFiniteType Y.hom] {φ ψ : X ⟶ Y}
    (h : (Over.pullback (X := c.pt) (c.π.app i)).map φ =
      (Over.pullback (X := c.pt) (c.π.app i)).map ψ) :
    EventuallyAt i fun _ g ↦ (Over.pullback (D.map g)).map φ = (Over.pullback (D.map g)).map ψ := by
  have h' : pullback.fst X.hom (c.π.app i) ≫ φ.left = pullback.fst X.hom (c.π.app i) ≫ ψ.left := by
    simpa using congr(($h).left ≫ pullback.fst Y.hom (c.π.app i))
  obtain ⟨k, n, hn⟩ := Scheme.exists_map_comp_eq_of_isLimit D c hc X.hom Y.hom
    (j := Over.mk (𝟙 i)) (pullback.fst _ _ ≫ φ.left) (pullback.fst _ _ ≫ ψ.left)
    (by simp [pullback.condition]) (by simp [pullback.condition])
    (by rw [baseChangeCone_π_app_fst_assoc, baseChangeCone_π_app_fst_assoc, h'])
  refine ⟨k.left, k.hom, fun l m ↦ Over.OverMorphism.ext (pullback.hom_ext ?_ (by simp))⟩
  have := congr((baseChangeDiagram D X.hom).map
    (Over.homMk m rfl : Over.mk (m ≫ k.hom) ⟶ k) ≫ $hn)
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, baseChangeDiagram_map_fst_assoc,
    baseChangeDiagram_map_fst_assoc] at this
  simpa using this

variable [∀ i, QuasiSeparatedSpace (D.obj i)]

set_option backward.isDefEq.respectTransparency false in
include hc in
/-- **Morphisms descend to a finite stage**, for `Over.pullback`: every morphism between the base
changes to `lim Dₖ` of `X` and `Y` over `Dᵢ`, with `X` qcqs and `Y` locally of finite
presentation, is the base change of a morphism between the base changes to `Dₖ`, from some stage
on. -/
lemma Over.exists_pullback_map_comp_eq_of_isLimit {X Y : Over (D.obj i)} [QuasiCompact X.hom]
    [QuasiSeparated X.hom] [LocallyOfFinitePresentation Y.hom]
    (φ : (Over.pullback (X := c.pt) (c.π.app i)).obj X ⟶
      (Over.pullback (X := c.pt) (c.π.app i)).obj Y) :
    EventuallyAt i fun k g ↦
      ∃ ψ : (Over.pullback (D.map g)).obj X ⟶ (Over.pullback (D.map g)).obj Y,
        (Over.pullback (X := c.pt) (c.π.app k)).map ψ ≫ (Over.pullbackπIso c g).hom.app Y =
          (Over.pullbackπIso c g).hom.app X ≫ φ := by
  have hφ : φ.left ≫ pullback.snd Y.hom (c.π.app i) = pullback.snd X.hom (c.π.app i) := Over.w φ
  obtain ⟨k, b, hb, hb'⟩ := Scheme.exists_hom_of_isLimit D c hc X.hom Y.hom
    (φ.left ≫ pullback.fst _ _) (by simp [pullback.condition, reassoc_of% hφ])
  refine ⟨k.left, k.hom, fun l m ↦ ?_⟩
  let n : Over.mk (m ≫ k.hom) ⟶ k := Over.homMk m rfl
  let b' := (baseChangeDiagram D X.hom).map n ≫ b
  have hb'' : b' ≫ Y.hom = pullback.fst _ _ ≫ X.hom := by simp [b', hb]
  refine ⟨Over.homMk (baseChangeDiagramLift D X.hom Y.hom b' hb'')
    (baseChangeDiagramLift_snd D X.hom Y.hom b' hb''), ?_⟩
  have e : pullback.fst ((Over.pullback (D.map (m ≫ k.hom))).obj X).hom (c.π.app l) =
      ((Over.pullbackπIso c (m ≫ k.hom)).hom.app X).left ≫
        (baseChangeCone D c X.hom).π.app (Over.mk (m ≫ k.hom)) :=
    pullback.hom_ext (by simp [baseChangeCone_π_app_mk_fst])
      (by simp [baseChangeCone_π_app_mk_snd, pullback.condition])
  refine Over.OverMorphism.ext (pullback.hom_ext ?_ (by simp [hφ]))
  have := (baseChangeCone D c X.hom).w n
  simp only [Over.comp_left, Category.assoc, Over.pullbackCompIso_hom_app_left_fst,
    Over.pullback_map_left, pullback.lift_fst_assoc, Over.homMk_left,
    baseChangeDiagramLift_fst_mk, b']
  rw [e, Category.assoc, reassoc_of% this, hb']

end Over

end AlgebraicGeometry
