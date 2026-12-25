/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.AlgebraicGeometry.Group.Abelian
public import Mathlib.AlgebraicGeometry.Group.Smooth
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import MathlibStaging.AlgebraicGeometry.Birational.RationalMap
public import MathlibStaging.AlgebraicGeometry.Geometrically.Integral

/-!
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace AlgebraicGeometry

universe u

variable {K : Type u} [Field K]

/-- An abelian variety over a field `K`: a group scheme over `Spec K` whose structure morphism is
proper and geometrically integral. Such a group scheme is automatically commutative
(`AlgebraicGeometry.isCommMonObj_of_isProper_of_geometricallyIntegral`) and smooth
(`AlgebraicGeometry.smooth_of_grpObj`). -/
class IsAbelianVariety (G : Over (Spec (.of K))) [GrpObj G] : Prop where
  isProper : IsProper G.hom := by infer_instance
  geometricallyIntegral : GeometricallyIntegral G.hom := by infer_instance

namespace IsAbelianVariety

attribute [instance] isProper geometricallyIntegral

variable (G : Over (Spec (.of K))) [GrpObj G] [IsAbelianVariety G]

/-- An abelian variety is commutative. -/
instance isCommMonObj : IsCommMonObj G :=
  isCommMonObj_of_isProper_of_geometricallyIntegral G

/-- An abelian variety is smooth over its base field. -/
instance smooth : Smooth G.hom :=
  -- `smooth_of_grpObj` asks for a group structure on `Over.mk G.hom`, which is definitionally
  -- equal to `G` (by eta for structures), so the instance on `G` can be reused as is.
  have : GrpObj (Over.mk G.hom) := ‹GrpObj G›
  smooth_of_grpObj G.hom

/-- The underlying scheme of an abelian variety is integral. -/
instance isIntegral : IsIntegral G.left :=
  GeometricallyIntegral.isIntegral_of_subsingleton G.hom

/-- The underlying scheme of an abelian variety is separated. -/
instance isSeparated : G.left.IsSeparated where
  isSeparated_terminal_from := by
    rw [terminal.hom_ext (terminal.from _) (G.hom ≫ terminal.from _)]
    infer_instance

/-- The base change of an abelian variety along a morphism `Spec L ⟶ Spec K` of spectra of fields
is an abelian variety. -/
lemma pullback {L : Type u} [Field L] (f : Spec (.of L) ⟶ Spec (.of K)) :
    letI : GrpObj ((Over.pullback f).obj G) := Functor.grpObjObj
    IsAbelianVariety ((Over.pullback f).obj G) := by
  let : GrpObj ((Over.pullback f).obj G) := Functor.grpObjObj
  exact { isProper := by dsimp; infer_instance
          geometricallyIntegral := by dsimp; infer_instance }

/-- Being an abelian variety only depends on the isomorphism class of the underlying `K`-scheme. -/
lemma of_iso {G' : Over (Spec (.of K))} [GrpObj G'] (e : G ≅ G') : IsAbelianVariety G' := by
  have h : e.inv.left ≫ G.hom = G'.hom := Over.w e.inv
  exact { isProper := h ▸ inferInstance
          geometricallyIntegral := h ▸ (MorphismProperty.cancel_left_of_respectsIso
            AlgebraicGeometry.geometricallyIntegral e.inv.left G.hom).mpr inferInstance }

/-- The trivial group scheme `Spec K` is an abelian variety. -/
instance tensorUnit : IsAbelianVariety (𝟙_ (Over (Spec (.of K)))) where
  isProper := inferInstanceAs (IsProper (𝟙 _))
  geometricallyIntegral := inferInstanceAs (GeometricallyIntegral (𝟙 _))

variable (H : Over (Spec (.of K))) [GrpObj H] [IsAbelianVariety H]

/-- The product of two abelian varieties, with the product group structure, is an abelian
variety. -/
instance tensorObj : IsAbelianVariety (G ⊗ H) where
  isProper := by dsimp; infer_instance
  geometricallyIntegral := GeometricallyIntegral.comp (pullback.fst G.hom H.hom) G.hom

end IsAbelianVariety

section Albanese

open MonObj

variable {A B : Over (Spec (.of K))} [GrpObj A] [GrpObj B]

/-- A morphism `h : A ⟶ B` of group schemes over `K` is a *translated homomorphism* if it is a
homomorphism of group schemes followed by a translation by a `K`-point of `B`, i.e.
`h = φ * b` in the group `A ⟶ B` for a homomorphism `φ` and a constant morphism `b`.
These are the morphisms with respect to which the Albanese map is universal. -/
def IsTranslatedHom (h : A ⟶ B) : Prop :=
  ∃ (φ : A ⟶ B) (_ : IsMonHom φ) (b : 𝟙_ (Over (Spec (.of K))) ⟶ B), h = φ * (toUnit A ≫ b)

/-- Translation `x ↦ x * b` by a `K`-point `b` of a group scheme `B`, as an isomorphism. -/
@[simps]
noncomputable def translationIso (b : 𝟙_ (Over (Spec (.of K))) ⟶ B) : B ≅ B where
  hom := 𝟙 B * (toUnit B ≫ b)
  inv := 𝟙 B * (toUnit B ≫ b⁻¹)
  hom_inv_id := by
    rw [comp_mul, Category.comp_id, ← Category.assoc, toUnit_unique (_ ≫ toUnit B) (toUnit B),
      _root_.mul_assoc, ← comp_mul, _root_.mul_inv_cancel, comp_one, _root_.mul_one]
  inv_hom_id := by
    rw [comp_mul, Category.comp_id, ← Category.assoc, toUnit_unique (_ ≫ toUnit B) (toUnit B),
      _root_.mul_assoc, ← comp_mul, _root_.inv_mul_cancel, comp_one, _root_.mul_one]

/-- Homomorphisms commute with translations. -/
lemma translationIso_hom_comp (q : A ⟶ B) [IsMonHom q] (c : 𝟙_ (Over (Spec (.of K))) ⟶ A) :
    (translationIso c).hom ≫ q = q ≫ (translationIso (c ≫ q)).hom := by
  rw [translationIso_hom, translationIso_hom, MonObj.mul_comp, comp_mul, Category.id_comp,
    Category.comp_id, Category.assoc, ← Category.assoc q, toUnit_unique (q ≫ toUnit B)]

/-- Translating a `K`-point `p` by `b` gives `p * b`. -/
lemma comp_translationIso_hom (p b : 𝟙_ (Over (Spec (.of K))) ⟶ A) :
    p ≫ (translationIso b).hom = p * b := by
  rw [translationIso_hom, comp_mul, Category.comp_id, ← Category.assoc,
    toUnit_unique (p ≫ toUnit A) (𝟙 _), Category.id_comp]

namespace IsTranslatedHom

lemma of_isMonHom (φ : A ⟶ B) [IsMonHom φ] : IsTranslatedHom φ :=
  ⟨φ, inferInstance, η[B], (mul_one φ).symm⟩

variable (A) in
lemma id : IsTranslatedHom (𝟙 A) :=
  of_isMonHom _

/-- Constant morphisms are translated homomorphisms. -/
lemma const (b : 𝟙_ (Over (Spec (.of K))) ⟶ B) : IsTranslatedHom (toUnit A ≫ b) :=
  ⟨1, by rw [Hom.one_def]; infer_instance, b, (_root_.one_mul _).symm⟩

variable {C : Over (Spec (.of K))} [GrpObj C]

/-- Translated homomorphisms are closed under composition: if `h = φ * b` and `k = ψ * c`, then
`h ≫ k = (φ ≫ ψ) * (toUnit A ≫ (b ≫ ψ * c))`. -/
lemma comp {h : A ⟶ B} {k : B ⟶ C} (hh : IsTranslatedHom h) (hk : IsTranslatedHom k) :
    IsTranslatedHom (h ≫ k) := by
  obtain ⟨φ, _, b, rfl⟩ := hh
  obtain ⟨ψ, _, c, rfl⟩ := hk
  refine ⟨φ ≫ ψ, inferInstance, b ≫ ψ * c, ?_⟩
  simp [MonObj.comp_mul, MonObj.mul_comp, _root_.mul_assoc]

/-- The inverse of an isomorphism that is a translated homomorphism is a translated homomorphism:
if `e = φ * b`, then `φ` is an isomorphism and `e⁻¹ = φ⁻¹ * (b⁻¹ ≫ φ⁻¹)`. -/
lemma inv (e : A ≅ B) (he : IsTranslatedHom e.hom) : IsTranslatedHom e.inv := by
  obtain ⟨φ, _, b, hφ⟩ := he
  have hφ' : φ = e.hom * (toUnit A ≫ b⁻¹) := by
    rw [hφ, _root_.mul_assoc, ← comp_mul, _root_.mul_inv_cancel, comp_one, _root_.mul_one]
  obtain ⟨f, rfl, hf⟩ : ∃ f : A ≅ B, f.hom = φ ∧ f.inv = (𝟙 B * (toUnit B ≫ b)) ≫ e.inv :=
    ⟨{  hom := φ
        inv := (𝟙 B * (toUnit B ≫ b)) ≫ e.inv
        hom_inv_id := by simp [← Category.assoc, comp_mul, ← hφ]
        inv_hom_id := by simp [hφ', comp_mul, GrpObj.comp_inv, _root_.mul_assoc] }, rfl, rfl⟩
  refine ⟨f.inv, inferInstance, b⁻¹ ≫ f.inv, ?_⟩
  have : f.inv * (toUnit B ≫ b⁻¹ ≫ f.inv) = (𝟙 B * (toUnit B ≫ b⁻¹)) ≫ f.inv := by
    rw [mul_comp, Category.id_comp, Category.assoc]
  rw [this, hf]
  simp [← Category.assoc, comp_mul, GrpObj.comp_inv, _root_.mul_assoc]

/-- Translations are translated homomorphisms. -/
lemma translationIso_hom (b : 𝟙_ (Over (Spec (.of K))) ⟶ B) :
    IsTranslatedHom (translationIso b).hom :=
  ⟨𝟙 B, inferInstance, b, rfl⟩

lemma fst : IsTranslatedHom (fst A B) :=
  of_isMonHom _

lemma snd : IsTranslatedHom (snd A B) :=
  of_isMonHom _

/-- A morphism into a product of group schemes is a translated homomorphism if both of its
components are. -/
lemma lift {h : A ⟶ B} {k : A ⟶ C} (hh : IsTranslatedHom h) (hk : IsTranslatedHom k) :
    IsTranslatedHom (lift h k) := by
  obtain ⟨φ, _, b, rfl⟩ := hh
  obtain ⟨ψ, _, c, rfl⟩ := hk
  refine ⟨CartesianMonoidalCategory.lift φ ψ, inferInstance, CartesianMonoidalCategory.lift b c,
    ?_⟩
  ext <;> simp [MonObj.mul_comp]

end IsTranslatedHom

/-- A rational map `α : X ⤏ A` from a `K`-scheme `X` to `A` is an *Albanese map* if `A` is an
abelian variety, `α` is a `K`-rational map, and every `K`-rational map `g : X ⤏ B` to an abelian
variety `B` factors as `g = h ∘ α` for a unique translated homomorphism `h : A ⟶ B`
(Serre, *Morphismes universels et variétés d'Albanese*, exposé 10, §1 and §3).

This is the right notion only over an algebraically closed field `K`, or more generally when `X`
has a `K`-point. Over a general field the universal object is a torsor under the Albanese variety
(`Alb¹`): for example, a genus one curve without rational points has no Albanese map in this
sense. The existence theorem should therefore be stated with `[IsAlgClosed K]`. -/
structure IsAlbaneseMap (X A : Over (Spec (.of K))) [GrpObj A] (α : X.left.RationalMap A.left) :
    Prop where
  isAbelianVariety : IsAbelianVariety A
  isOver : α.IsOver X.hom A.hom
  existsUnique (B : Over (Spec (.of K))) [GrpObj B] [IsAbelianVariety B]
    (g : X.left.RationalMap B.left) [g.IsOver X.hom B.hom] :
    ∃! h : A ⟶ B, IsTranslatedHom h ∧ α.compHom h.left = g

namespace IsAlbaneseMap

variable {X : Over (Spec (.of K))} {α : X.left.RationalMap A.left} (hα : IsAlbaneseMap X A α)
include hα

section desc

variable (B : Over (Spec (.of K))) [GrpObj B] [IsAbelianVariety B] (g : X.left.RationalMap B.left)
  [g.IsOver X.hom B.hom]

/-- The translated homomorphism through which a rational map to an abelian variety factors. -/
noncomputable def desc : A ⟶ B :=
  (hα.existsUnique B g).exists.choose

lemma isTranslatedHom_desc : IsTranslatedHom (hα.desc B g) :=
  (hα.existsUnique B g).exists.choose_spec.1

@[simp]
lemma compHom_desc : α.compHom (hα.desc B g).left = g :=
  (hα.existsUnique B g).exists.choose_spec.2

variable {B g} in
lemma eq_desc {h : A ⟶ B} (hh : IsTranslatedHom h) (hg : α.compHom h.left = g) :
    h = hα.desc B g :=
  (hα.existsUnique B g).unique ⟨hh, hg⟩ ⟨hα.isTranslatedHom_desc B g, hα.compHom_desc B g⟩

end desc

/-- Translated homomorphisms out of the target of an Albanese map are determined by their
composition with the Albanese map. -/
lemma hom_ext {B : Over (Spec (.of K))} [GrpObj B] [IsAbelianVariety B] {h k : A ⟶ B}
    (hh : IsTranslatedHom h) (hk : IsTranslatedHom k)
    (e : α.compHom h.left = α.compHom k.left) : h = k := by
  have := hα.isAbelianVariety
  have := hα.isOver
  have := hα.isOver.compHom (Over.w h)
  exact (hα.eq_desc hh rfl).trans (hα.eq_desc hk e.symm).symm

variable {A' : Over (Spec (.of K))} [GrpObj A'] {α' : X.left.RationalMap A'.left}
  (hα' : IsAlbaneseMap X A' α')
include hα'

/-- Albanese maps are unique up to unique isomorphism: the isomorphism between the targets of two
Albanese maps of the same `K`-scheme. -/
noncomputable def iso : A ≅ A' :=
  have := hα.isAbelianVariety
  have := hα'.isAbelianVariety
  have := hα.isOver
  have := hα'.isOver
  { hom := hα.desc A' α'
    inv := hα'.desc A α
    hom_inv_id := hα.hom_ext ((hα.isTranslatedHom_desc _ _).comp (hα'.isTranslatedHom_desc _ _))
      (.id A) (by simp [← Scheme.RationalMap.compHom_compHom])
    inv_hom_id := hα'.hom_ext ((hα'.isTranslatedHom_desc _ _).comp (hα.isTranslatedHom_desc _ _))
      (.id A') (by simp [← Scheme.RationalMap.compHom_compHom]) }

lemma isTranslatedHom_iso_hom : IsTranslatedHom (hα.iso hα').hom :=
  have := hα'.isAbelianVariety
  have := hα'.isOver
  hα.isTranslatedHom_desc _ _

lemma isTranslatedHom_iso_inv : IsTranslatedHom (hα.iso hα').inv :=
  (hα.isTranslatedHom_iso_hom hα').inv _

@[simp]
lemma compHom_iso_hom : α.compHom (hα.iso hα').hom.left = α' :=
  have := hα'.isAbelianVariety
  have := hα'.isOver
  hα.compHom_desc _ _

@[simp]
lemma compHom_iso_inv : α'.compHom (hα.iso hα').inv.left = α :=
  hα'.compHom_iso_hom hα

/-- Albanese maps are unique up to unique isomorphism. -/
lemma existsUnique_iso :
    ∃! e : A ≅ A', IsTranslatedHom e.hom ∧ α.compHom e.hom.left = α' := by
  refine ⟨hα.iso hα', ⟨hα.isTranslatedHom_iso_hom hα', hα.compHom_iso_hom hα'⟩, ?_⟩
  rintro e ⟨he, he'⟩
  ext1
  have := hα'.isAbelianVariety
  have := hα'.isOver
  exact hα.eq_desc he he'

end IsAlbaneseMap

/-- An Albanese map composed with an isomorphism of group schemes that is a translated
homomorphism is again an Albanese map. -/
lemma IsAlbaneseMap.of_iso {X : Over (Spec (.of K))} {α : X.left.RationalMap A.left}
    (hα : IsAlbaneseMap X A α) (e : A ≅ B) (he : IsTranslatedHom e.hom) :
    IsAlbaneseMap X B (α.compHom e.hom.left) := by
  have := hα.isAbelianVariety
  have := hα.isOver
  refine ⟨.of_iso A e, hα.isOver.compHom (Over.w e.hom), fun C _ _ g _ ↦ ?_⟩
  refine ⟨e.inv ≫ hα.desc C g, ⟨(he.inv e).comp (hα.isTranslatedHom_desc C g), ?_⟩, ?_⟩
  · simp [← Over.comp_left_assoc]
  · rintro h ⟨hh, hg⟩
    rw [Iso.eq_inv_comp]
    exact hα.eq_desc (he.comp hh) (by simpa using hg)

/-- A `K`-morphism `α : X ⟶ A` is an *Albanese morphism* if `A` is an abelian variety and every
`K`-morphism `g : X ⟶ B` to an abelian variety `B` factors as `g = α ≫ h` for a unique translated
homomorphism `h : A ⟶ B`. This is the analogue of `IsAlbaneseMap` for morphisms in place of
rational maps; like `IsAlbaneseMap`, it is the right notion over an algebraically closed field. -/
structure IsAlbaneseHom {X : Over (Spec (.of K))} (α : X ⟶ A) : Prop where
  isAbelianVariety : IsAbelianVariety A
  existsUnique (B : Over (Spec (.of K))) [GrpObj B] [IsAbelianVariety B] (g : X ⟶ B) :
    ∃! h : A ⟶ B, IsTranslatedHom h ∧ α ≫ h = g

end Albanese

end AlgebraicGeometry
