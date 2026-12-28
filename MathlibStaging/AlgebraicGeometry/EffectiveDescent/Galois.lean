/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.FieldTheory.Galois.Descent
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
public import Mathlib.AlgebraicGeometry.Cover.Directed
public import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# Galois descent of schemes

Let `L/K` be a finite Galois extension with Galois group `G` (`IsGaloisGroup G K L`). A
*semilinear action* of `G` on a scheme `X` over `Spec L`
(`AlgebraicGeometry.Scheme.SemilinearAction`) is a family of morphisms `act g : X ⟶ X` over
`Spec g : Spec L ⟶ Spec L` with `act 1 = 𝟙` and `act (g * h) = act g ≫ act h`. For example, `G`
acts on the base change `Y ×[Spec K] Spec L` of a `K`-scheme `Y` through the second factor
(`AlgebraicGeometry.Scheme.SemilinearAction.baseChange`).

## Main results

* `AlgebraicGeometry.Scheme.SemilinearAction.isPullback_toAffineDescent`: **Galois descent of
  affine schemes.** If `X` is affine, `G` acts on `Γ(X, ⊤)` by semilinear ring automorphisms and
  `X` is the base change of `Spec Γ(X, ⊤)^G` along `Spec L ⟶ Spec K`.
* `AlgebraicGeometry.Scheme.SemilinearAction.IsEquivariant.affineDescentMap`,
  `AlgebraicGeometry.Scheme.SemilinearAction.IsEquivariant.isPullback_affineDescentMap`:
  an equivariant morphism of affine schemes descends, and the square formed by it and its descent
  is a pullback square; equivariant open immersions descend to open immersions.
* `AlgebraicGeometry.Scheme.SemilinearAction.isPullback_toDescent`: **Galois descent of
  schemes.** Suppose that `X` is covered by stable affine opens and that the intersection of two
  stable affine opens is affine (`AlgebraicGeometry.Scheme.SemilinearAction.HasStableAffineCover`,
  e.g. for separated `X` covered by stable affine opens). The descents `Spec Γ(U, ⊤)^G` of the
  stable affine opens `U` form a locally directed diagram of open immersions; its colimit
  `ρ.descent K` is a `K`-scheme whose base change along `Spec L ⟶ Spec K` is `X`, and the action of
  `g` on `X` is the base change of `Spec g` (`act g ≫ ρ.toDescent K = ρ.toDescent K`).
* `AlgebraicGeometry.Scheme.SemilinearAction.exists_openCover_eq_comp_act`: two morphisms
  `a b : Z ⟶ X` with the same composite to `ρ.descent K` differ, locally on `Z`, by the action
  (this is `X ×[ρ.descent K] X ≅ ∐_G X`, from `L ⊗[K] L ≅ (G → L)`). Hence `G`-invariant
  morphisms out of `X` factor through the fpqc covering `ρ.toDescent K`
  (`AlgebraicGeometry.Scheme.SemilinearAction.descDescent`).
* `AlgebraicGeometry.Scheme.SemilinearAction.isEquivariantEquiv`: **Galois descent of
  morphisms.** Equivariant morphisms `Y ⟶ X` correspond to morphisms
  `ρ'.descent K ⟶ ρ.descent K` over `Spec K`
  (`AlgebraicGeometry.Scheme.SemilinearAction.IsEquivariant.descentMap`, a pullback square by
  `AlgebraicGeometry.Scheme.SemilinearAction.IsEquivariant.isPullback_descentMap`).
* `AlgebraicGeometry.Scheme.SemilinearAction.isIso_descentToBaseChange`: **uniqueness.** The
  descent of `Y ×[Spec K] Spec L`, with the action on the second factor, is `Y`.
* `AlgebraicGeometry.Scheme.SemilinearAction.descentToSpec_of_descendsAlong`: properties of
  morphisms satisfying fpqc descent (smooth, étale, universally closed, ...) descend from
  `X ⟶ Spec L` to `ρ.descent K ⟶ Spec K`.

## Implementation notes

The ring of global sections with its `L`-algebra structure and its `G`-action is the type
synonym `AlgebraicGeometry.Scheme.SemilinearAction.Sections`. There is a single instance
`Algebra K ρ.Sections` for every `K` with `Algebra K L`, so that the instance for `K = L` agrees
with the `L`-algebra structure.

The base change of `ρ.descent K` is identified with `X` by comparing two colimits: `X` is the
colimit of its stable affine opens (`AlgebraicGeometry.Scheme.SemilinearAction.stableAffineCover`
is locally directed), and the base change of `ρ.descent K` is the colimit of the base changes of
the pieces (`AlgebraicGeometry.Scheme.SemilinearAction.pullbackCover`), which are the stable
affine opens by the affine case.

The descent of morphisms takes `G` in the universe of the schemes (as for `Gal(L/K)`), since it
uses the cover of `Spec (G → L)` by copies of `Spec L`.

## TODO

* Package descent as an equivalence between `K`-schemes (whose base change has a stable affine
  cover) and `L`-schemes with a semilinear action satisfying `HasStableAffineCover`, and compare
  with mathlib's `CategoryTheory.Pseudofunctor.DescentData`.
* Descent of properties that mathlib does not yet know to satisfy fpqc descent, e.g. separated
  and proper morphisms, and of group object structures (via descent of morphisms).
-/

@[expose] public section

universe u

open CategoryTheory Limits TensorProduct

namespace AlgebraicGeometry

/-- A *semilinear action* of a group `G` acting on a commutative ring `L` on a scheme `X` over
`Spec L` (with structure morphism `p`): morphisms `act g : X ⟶ X` lying over
`Spec g : Spec L ⟶ Spec L`, with `act 1 = 𝟙` and `act (g * h) = act g ≫ act h`.

The order convention is forced by `Spec (g * h) = Spec g ≫ Spec h` (`Spec` is contravariant): `act`
is a right action on `X` in diagrammatic order, and `g • s = (act g)^* s` is a left action on the
sections of `X`. For `X = Spec (L ⊗[K] A)` and `act g = Spec (g ⊗ id)` this is the action of `G`
on the left factor. -/
structure Scheme.SemilinearAction (G : Type*) [Group G] {L : Type u} [CommRing L]
    [MulSemiringAction G L] {X : Scheme.{u}} (p : X ⟶ Spec (.of L)) where
  /-- The morphism `X ⟶ X` attached to `g : G`. -/
  act : G → (X ⟶ X)
  act_one : act 1 = 𝟙 X
  act_mul (g h : G) : act (g * h) = act g ≫ act h
  act_comp (g : G) :
    act g ≫ p = p ≫ Spec.map (CommRingCat.ofHom (MulSemiringAction.toRingHom G L g))

/-- A morphism `p : X ⟶ Spec R` is `X ⟶ Spec Γ(X, ⊤) ⟶ Spec R`, for the ring map
`R ≅ Γ(Spec R, ⊤) ⟶ Γ(X, ⊤)` induced by `p`. -/
lemma Scheme.toSpecΓ_SpecMap_ΓSpecIso_inv_comp_appTop {X : Scheme.{u}} {R : CommRingCat.{u}}
    (p : X ⟶ Spec R) : X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso R).inv ≫ p.appTop) = p := by
  rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality,
    Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

namespace Scheme.SemilinearAction

variable {G : Type*} [Group G] {L : Type u} [CommRing L] [MulSemiringAction G L]
  {X : Scheme.{u}} {p : X ⟶ Spec (.of L)} (ρ : X.SemilinearAction G p)

attribute [reassoc] act_comp

@[reassoc (attr := simp)]
lemma act_inv_hom (g : G) : ρ.act g⁻¹ ≫ ρ.act g = 𝟙 X := by
  rw [← ρ.act_mul, inv_mul_cancel, ρ.act_one]

@[reassoc (attr := simp)]
lemma act_hom_inv (g : G) : ρ.act g ≫ ρ.act g⁻¹ = 𝟙 X := by
  rw [← ρ.act_mul, mul_inv_cancel, ρ.act_one]

/-- The automorphism of `X` attached to `g : G`. -/
@[simps]
def actIso (g : G) : X ≅ X where
  hom := ρ.act g
  inv := ρ.act g⁻¹

instance (g : G) : IsIso (ρ.act g) :=
  (ρ.actIso g).isIso_hom

/-- An open `U` of `X` is *stable* if `act g ⁻¹ U = U` for all `g`. -/
def IsStable (U : X.Opens) : Prop :=
  ∀ g : G, ρ.act g ⁻¹ᵁ U = U

variable {ρ} in
lemma IsStable.inf {U V : X.Opens} (hU : ρ.IsStable U) (hV : ρ.IsStable V) :
    ρ.IsStable (U ⊓ V) := fun g ↦ by
  rw [Scheme.Hom.preimage_inf, hU g, hV g]

lemma isStable_top : ρ.IsStable ⊤ := fun _ ↦ rfl

variable {ρ} in
lemma IsStable.act_mem_iff {U : X.Opens} (hU : ρ.IsStable U) (g : G) (x : X) :
    ρ.act g x ∈ U ↔ x ∈ U := by
  conv_rhs => rw [← hU g]
  rfl

section restrict

variable {U : X.Opens} (hU : ρ.IsStable U)

/-- The restriction of `act g` to a stable open `U`. -/
noncomputable def restrictAct (g : G) : U.toScheme ⟶ U.toScheme :=
  IsOpenImmersion.lift U.ι (U.ι ≫ ρ.act g) (by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact (hU.act_mem_iff g (U.ι x)).2 x.property)

@[reassoc (attr := simp)]
lemma restrictAct_ι (g : G) : ρ.restrictAct hU g ≫ U.ι = U.ι ≫ ρ.act g :=
  IsOpenImmersion.lift_fac _ _ _

/-- The restriction of a semilinear action to a stable open. -/
noncomputable def restrict : U.toScheme.SemilinearAction G (U.ι ≫ p) where
  act := ρ.restrictAct hU
  act_one := by rw [← cancel_mono U.ι]; simp [ρ.act_one]
  act_mul g h := by rw [← cancel_mono U.ι]; simp [ρ.act_mul]
  act_comp g := by simp [ρ.act_comp]

@[simp]
lemma restrict_act (g : G) : (ρ.restrict hU).act g = ρ.restrictAct hU g :=
  rfl

end restrict

section Examples

variable (G L) in
/-- The action of `G` on `Spec L` itself, by `Spec g`. -/
@[simps]
noncomputable def spec : (Spec (.of L)).SemilinearAction G (𝟙 _) where
  act g := Spec.map (CommRingCat.ofHom (MulSemiringAction.toRingHom G L g))
  act_one := by
    rw [← Spec.map_id]
    congr 1
    ext x
    exact one_smul G x
  act_mul g h := by
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact mul_smul g h x
  act_comp g := by simp

variable (G) in
/-- The semilinear action of `G` on the base change `Y ×[Spec K] Spec L` of a scheme `Y` over
`Spec K`, through the second factor. -/
noncomputable def baseChange {K : Type u} [CommRing K] [Algebra K L] [SMulCommClass G K L]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (.of K)) :
    (pullback f (Spec.map (CommRingCat.ofHom (algebraMap K L)))).SemilinearAction G
      (pullback.snd _ _) where
  act g := pullback.map _ _ _ _ (𝟙 _) ((spec G L).act g) (𝟙 _) (by simp) (by
    rw [Category.comp_id, spec_act, ← Spec.map_comp]
    congr 2
    ext x
    exact (smul_algebraMap (A := L) g x).symm)
  act_one := by
    have h := (spec G L).act_one
    rw [spec_act] at h
    apply pullback.hom_ext <;> simp [h]
  act_mul g h := by
    have h' := (spec G L).act_mul g h
    rw [spec_act, spec_act, spec_act] at h'
    apply pullback.hom_ext <;> simp [h']
  act_comp g := by simp

@[simp]
lemma baseChange_act {K : Type u} [CommRing K] [Algebra K L] [SMulCommClass G K L]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (.of K)) (g : G) :
    (baseChange G f).act g = pullback.map _ _ _ _ (𝟙 _) ((spec G L).act g) (𝟙 _) (by simp)
      (by
        rw [Category.comp_id, spec_act, ← Spec.map_comp]
        congr 2
        ext x
        exact (smul_algebraMap (A := L) g x).symm) :=
  rfl

end Examples

section Sections

/-- The ring of global sections of `X`, as an `L`-algebra via `p`, with the action of `G` by
`g • s = (act g)^* s`. -/
@[nolint unusedArguments]
def Sections (_ : X.SemilinearAction G p) : Type u := Γ(X, ⊤)

noncomputable instance : CommRing ρ.Sections := inferInstanceAs (CommRing Γ(X, ⊤))

/-- The ring map `L → Γ(X, ⊤)` induced by `p`. -/
noncomputable def algebraMapSections : L →+* ρ.Sections :=
  ((Scheme.ΓSpecIso (.of L)).inv ≫ p.appTop).hom

/-- The sections of `X` are an algebra over `L`, and over every `K` with `Algebra K L`. This is a
single instance (rather than one for `L` and one for `K`), so that the instance for `K = L` is
the instance for `L`. -/
noncomputable instance (K : Type*) [CommRing K] [Algebra K L] : Algebra K ρ.Sections :=
  (ρ.algebraMapSections.comp (algebraMap K L)).toAlgebra

lemma algebraMap_sections_apply (x : L) :
    algebraMap L ρ.Sections x = ((Scheme.ΓSpecIso (.of L)).inv ≫ p.appTop) x :=
  rfl

lemma act_one_appTop_apply (s : Γ(X, ⊤)) : (ρ.act 1).appTop s = s := by
  rw [ρ.act_one, Scheme.Hom.id_appTop, CommRingCat.id_apply]

lemma act_mul_appTop_apply (g h : G) (s : Γ(X, ⊤)) :
    (ρ.act (g * h)).appTop s = (ρ.act g).appTop ((ρ.act h).appTop s) := by
  rw [ρ.act_mul, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

lemma act_appTop_algebraMap_apply (g : G) (x : L) :
    (ρ.act g).appTop (((Scheme.ΓSpecIso (.of L)).inv ≫ p.appTop) x) =
      ((Scheme.ΓSpecIso (.of L)).inv ≫ p.appTop) (g • x) := by
  rw [← CommRingCat.comp_apply, Category.assoc, ← Scheme.Hom.comp_appTop, ρ.act_comp,
    Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
    Category.assoc, CommRingCat.comp_apply]
  rfl

noncomputable instance : MulSemiringAction G ρ.Sections where
  smul g s := (ρ.act g).appTop s
  one_smul := ρ.act_one_appTop_apply
  mul_smul := ρ.act_mul_appTop_apply
  smul_zero g := map_zero (ρ.act g).appTop.hom
  smul_add g := map_add (ρ.act g).appTop.hom
  smul_one g := map_one (ρ.act g).appTop.hom
  smul_mul g := map_mul (ρ.act g).appTop.hom

lemma smul_def (g : G) (s : ρ.Sections) : g • s = (ρ.act g).appTop s :=
  rfl

lemma smul_algebraMap_sections (g : G) (x : L) :
    g • algebraMap L ρ.Sections x = algebraMap L ρ.Sections (g • x) :=
  ρ.act_appTop_algebraMap_apply g x

instance : SMulDistribClass G L ρ.Sections where
  smul_distrib_smul g x s := by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul', smul_algebraMap_sections]


variable (K : Type*) [CommRing K] [Algebra K L]

instance : IsScalarTower K L ρ.Sections :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

instance [SMulCommClass G K L] : SMulCommClass G K ρ.Sections where
  smul_comm g k s := by
    rw [← algebraMap_smul L k s, smul_distrib_smul, _root_.smul_algebraMap, algebraMap_smul]

end Sections

section Equivariant

variable {Y : Scheme.{u}} {p' : Y ⟶ Spec (.of L)} (ρ' : Y.SemilinearAction G p')

/-- A morphism `f : Y ⟶ X` over `Spec L` is *equivariant* for semilinear actions on `Y` and `X`
if `act g ≫ f = f ≫ act g` for all `g`. -/
structure IsEquivariant (f : Y ⟶ X) : Prop where
  comp : f ≫ p = p'
  act_comp (g : G) : ρ'.act g ≫ f = f ≫ ρ.act g

lemma isEquivariant_id : ρ.IsEquivariant ρ (𝟙 X) :=
  ⟨by simp, fun g ↦ by simp⟩

variable {ρ ρ'}

lemma IsEquivariant.comp' {Z : Scheme.{u}} {p'' : Z ⟶ Spec (.of L)}
    {ρ'' : Z.SemilinearAction G p''} {f : Y ⟶ X} {f' : Z ⟶ Y} (hf : ρ.IsEquivariant ρ' f)
    (hf' : ρ'.IsEquivariant ρ'' f') : ρ.IsEquivariant ρ'' (f' ≫ f) :=
  ⟨by rw [Category.assoc, hf.comp, hf'.comp], fun g ↦ by
    rw [reassoc_of% hf'.act_comp, hf.act_comp, Category.assoc]⟩

lemma IsEquivariant.appTop_algebraMap_apply {f : Y ⟶ X} (hf : ρ.IsEquivariant ρ' f) (x : L) :
    f.appTop (((Scheme.ΓSpecIso (.of L)).inv ≫ p.appTop) x) =
      ((Scheme.ΓSpecIso (.of L)).inv ≫ p'.appTop) x := by
  rw [← hf.comp, Scheme.Hom.comp_appTop, ← Category.assoc, CommRingCat.comp_apply]
  rfl

lemma IsEquivariant.appTop_act_apply {f : Y ⟶ X} (hf : ρ.IsEquivariant ρ' f) (g : G)
    (s : Γ(X, ⊤)) : f.appTop ((ρ.act g).appTop s) = (ρ'.act g).appTop (f.appTop s) := by
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    ← Scheme.Hom.comp_appTop, hf.act_comp]

/-- The `L`-algebra map on sections induced by an equivariant morphism. -/
noncomputable def IsEquivariant.sectionsMap {f : Y ⟶ X} (hf : ρ.IsEquivariant ρ' f) :
    ρ.Sections →ₐ[L] ρ'.Sections where
  toRingHom := f.appTop.hom
  commutes' := hf.appTop_algebraMap_apply

lemma IsEquivariant.sectionsMap_apply {f : Y ⟶ X} (hf : ρ.IsEquivariant ρ' f) (s : ρ.Sections) :
    hf.sectionsMap s = f.appTop s :=
  rfl

lemma IsEquivariant.sectionsMap_smul {f : Y ⟶ X} (hf : ρ.IsEquivariant ρ' f) (g : G)
    (s : ρ.Sections) : hf.sectionsMap (g • s) = g • hf.sectionsMap s :=
  hf.appTop_act_apply g s

/-- The restriction to a stable open is equivariant for the inclusion. -/
lemma isEquivariant_ι {U : X.Opens} (hU : ρ.IsStable U) : ρ.IsEquivariant (ρ.restrict hU) U.ι :=
  ⟨rfl, fun g ↦ by simp⟩

lemma isEquivariant_homOfLE {U V : X.Opens} (hU : ρ.IsStable U) (hV : ρ.IsStable V) (h : V ≤ U) :
    (ρ.restrict hU).IsEquivariant (ρ.restrict hV) (X.homOfLE h) :=
  ⟨by simp, fun g ↦ by rw [← cancel_mono U.ι]; simp⟩

end Equivariant

end Scheme.SemilinearAction

/-! ### Galois descent of affine schemes -/

namespace Scheme.SemilinearAction

variable {G : Type*} [Group G] (K : Type u) {L : Type u} [Field K] [Field L] [Algebra K L]
  [MulSemiringAction G L] [IsGaloisGroup G K L]
  {X : Scheme.{u}} {p : X ⟶ Spec (.of L)} (ρ : X.SemilinearAction G p)

/-- The `K`-algebra `Γ(X, ⊤)^G` of invariant global sections. -/
noncomputable abbrev descentRing : CommRingCat.{u} :=
  .of (FixedPoints.subalgebra K ρ.Sections G)

/-- The affine scheme `Spec Γ(X, ⊤)^G` over `Spec K`. For affine `X` this is the descent of `X`
(`AlgebraicGeometry.Scheme.SemilinearAction.isPullback_toAffineDescent`). -/
noncomputable abbrev affineDescent : Scheme.{u} :=
  Spec (ρ.descentRing K)

/-- The structure morphism `Spec Γ(X, ⊤)^G ⟶ Spec K`. -/
noncomputable def affineDescentToSpec : ρ.affineDescent K ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (FixedPoints.subalgebra K ρ.Sections G)))

/-- The inclusion `Γ(X, ⊤)^G ⟶ Γ(X, ⊤)`. -/
noncomputable def descentRingι : ρ.descentRing K ⟶ Γ(X, ⊤) :=
  CommRingCat.ofHom (algebraMap (FixedPoints.subalgebra K ρ.Sections G) ρ.Sections)

lemma descentRingι_apply (a : ρ.descentRing K) : ρ.descentRingι K a = (a : ρ.Sections) :=
  rfl

/-- The morphism `X ⟶ Spec Γ(X, ⊤)^G`. -/
noncomputable def toAffineDescent : X ⟶ ρ.affineDescent K :=
  X.toSpecΓ ≫ Spec.map (ρ.descentRingι K)

lemma descentRingι_algebraMap :
    CommRingCat.ofHom (algebraMap K (FixedPoints.subalgebra K ρ.Sections G)) ≫
        ρ.descentRingι K =
      CommRingCat.ofHom (algebraMap K L) ≫ (Scheme.ΓSpecIso (.of L)).inv ≫ p.appTop := by
  ext x
  exact (IsScalarTower.algebraMap_apply K (FixedPoints.subalgebra K ρ.Sections G)
    ρ.Sections x).symm

@[reassoc (attr := simp)]
lemma toAffineDescent_affineDescentToSpec :
    ρ.toAffineDescent K ≫ ρ.affineDescentToSpec K =
      p ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
  rw [toAffineDescent, affineDescentToSpec, Category.assoc, ← Spec.map_comp,
    descentRingι_algebraMap, Spec.map_comp, ← Category.assoc,
    Scheme.toSpecΓ_SpecMap_ΓSpecIso_inv_comp_appTop]

/-- `act g ≫ (X ⟶ Spec Γ(X, ⊤)^G) = X ⟶ Spec Γ(X, ⊤)^G`. -/
@[reassoc (attr := simp)]
lemma act_toAffineDescent (g : G) : ρ.act g ≫ ρ.toAffineDescent K = ρ.toAffineDescent K := by
  rw [toAffineDescent, Scheme.toSpecΓ_naturality_assoc, ← Spec.map_comp]
  congr 2
  ext a
  rw [CommRingCat.comp_apply, descentRingι_apply]
  exact FixedPoints.mem_subalgebra.1 a.property g

lemma surjective_flat_quasiCompact_SpecMap_algebraMap :
    (surjective ⊓ flat ⊓ quasiCompact) (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
  have h := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap K L))).2
    (RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance)
  exact ⟨⟨h.2, h.1⟩, inferInstance⟩

variable [Finite G] [IsAffine X]

/-- **Galois descent of affine schemes.** An affine scheme `X` over `Spec L` with a semilinear
action of the Galois group `G` of `L/K` is the base change of `Spec Γ(X, ⊤)^G` along
`Spec L ⟶ Spec K`. -/
theorem isPullback_toAffineDescent :
    IsPullback (ρ.toAffineDescent K) p (ρ.affineDescentToSpec K)
      (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
  have := IsGaloisGroup.isPushout_fixedPoints G (K := K) (L := L) ρ.Sections
  have h := isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout K L (FixedPoints.subalgebra K ρ.Sections G) ρ.Sections)
  have h' : IsPullback (Spec.map ((Scheme.ΓSpecIso (.of L)).inv ≫ p.appTop))
      (Spec.map (ρ.descentRingι K)) (Spec.map (CommRingCat.ofHom (algebraMap K L)))
      (ρ.affineDescentToSpec K) := h
  have h₁ : IsPullback X.toSpecΓ p (Spec.map ((Scheme.ΓSpecIso (.of L)).inv ≫ p.appTop))
      (𝟙 _) :=
    IsPullback.of_horiz_isIso
      ⟨by rw [Category.comp_id, Scheme.toSpecΓ_SpecMap_ΓSpecIso_inv_comp_appTop]⟩
  have := h₁.paste_horiz h'.flip
  rwa [Category.id_comp] at this

lemma toAffineDescent_prop : (surjective ⊓ flat ⊓ quasiCompact) (ρ.toAffineDescent K) := by
  have h := (ρ.isPullback_toAffineDescent K).flip
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact MorphismProperty.of_isPullback (P := surjective) h
      (surjective_flat_quasiCompact_SpecMap_algebraMap K).1.1
  · exact MorphismProperty.of_isPullback (P := flat) h
      (surjective_flat_quasiCompact_SpecMap_algebraMap K).1.2
  · exact MorphismProperty.of_isPullback (P := quasiCompact) h
      (surjective_flat_quasiCompact_SpecMap_algebraMap K).2

instance : Surjective (ρ.toAffineDescent K) := (ρ.toAffineDescent_prop K).1.1

instance : Flat (ρ.toAffineDescent K) := (ρ.toAffineDescent_prop K).1.2

instance : QuasiCompact (ρ.toAffineDescent K) := (ρ.toAffineDescent_prop K).2

end Scheme.SemilinearAction

/-! ### Descent of equivariant morphisms of affine schemes -/

namespace Scheme.SemilinearAction.IsEquivariant

variable {G : Type*} [Group G] (K : Type u) {L : Type u} [Field K] [Field L] [Algebra K L]
  [MulSemiringAction G L] [IsGaloisGroup G K L]
  {X Y : Scheme.{u}} {p : X ⟶ Spec (.of L)} {p' : Y ⟶ Spec (.of L)}
  {ρ : X.SemilinearAction G p} {ρ' : Y.SemilinearAction G p'} {f : Y ⟶ X}
  (hf : ρ.IsEquivariant ρ' f)

/-- The `K`-algebra map `Γ(X, ⊤)^G → Γ(Y, ⊤)^G` induced by an equivariant morphism. -/
noncomputable def descentRingMap : ρ.descentRing K ⟶ ρ'.descentRing K :=
  CommRingCat.ofHom (FixedPoints.subalgebraMap G (hf.sectionsMap.restrictScalars K)
    hf.sectionsMap_smul).toRingHom

/-- The morphism `Spec Γ(Y, ⊤)^G ⟶ Spec Γ(X, ⊤)^G` induced by an equivariant morphism. -/
noncomputable def affineDescentMap : ρ'.affineDescent K ⟶ ρ.affineDescent K :=
  Spec.map (hf.descentRingMap K)

@[reassoc (attr := simp)]
lemma affineDescentMap_affineDescentToSpec :
    hf.affineDescentMap K ≫ ρ.affineDescentToSpec K = ρ'.affineDescentToSpec K := by
  rw [affineDescentMap, affineDescentToSpec, affineDescentToSpec, ← Spec.map_comp]
  congr 1
  ext x
  exact (hf.sectionsMap.restrictScalars K).commutes x

@[reassoc (attr := simp)]
lemma toAffineDescent_affineDescentMap :
    ρ'.toAffineDescent K ≫ hf.affineDescentMap K = f ≫ ρ.toAffineDescent K := by
  rw [toAffineDescent, toAffineDescent, Scheme.toSpecΓ_naturality_assoc, Category.assoc,
    affineDescentMap, ← Spec.map_comp, ← Spec.map_comp]
  congr 2

lemma affineDescentMap_id :
    (Scheme.SemilinearAction.isEquivariant_id ρ).affineDescentMap K = 𝟙 _ := by
  rw [affineDescentMap, ← Spec.map_id]
  congr 1

lemma affineDescentMap_comp {Z : Scheme.{u}} {p'' : Z ⟶ Spec (.of L)}
    {ρ'' : Z.SemilinearAction G p''} {f' : Z ⟶ Y} (hf' : ρ'.IsEquivariant ρ'' f') :
    (hf.comp' hf').affineDescentMap K = hf'.affineDescentMap K ≫ hf.affineDescentMap K := by
  rw [affineDescentMap, affineDescentMap, affineDescentMap, ← Spec.map_comp]
  congr 1

lemma affineDescentMap_eq_id {f : X ⟶ X} (hf : ρ.IsEquivariant ρ f) (h : f = 𝟙 X) :
    hf.affineDescentMap K = 𝟙 _ := by
  subst h
  exact affineDescentMap_id K

lemma affineDescentMap_eq_comp {Z : Scheme.{u}} {p'' : Z ⟶ Spec (.of L)}
    {ρ'' : Z.SemilinearAction G p''} {f' : Z ⟶ Y} {f'' : Z ⟶ X} (hf' : ρ'.IsEquivariant ρ'' f')
    (hf'' : ρ.IsEquivariant ρ'' f'') (h : f'' = f' ≫ f) :
    hf''.affineDescentMap K = hf'.affineDescentMap K ≫ hf.affineDescentMap K := by
  subst h
  exact affineDescentMap_comp K hf hf'

variable [Finite G] [IsAffine X] [IsAffine Y]

/-- For an equivariant morphism `f : Y ⟶ X` of affine schemes, the square formed by `f` and its
descent is a pullback square. -/
theorem isPullback_affineDescentMap :
    IsPullback (ρ'.toAffineDescent K) f (hf.affineDescentMap K) (ρ.toAffineDescent K) := by
  refine IsPullback.of_bot (v₂₁ := p) (v₂₂ := ρ.affineDescentToSpec K)
    (h₃₁ := Spec.map (CommRingCat.ofHom (algebraMap K L))) ?_ (by simp)
    (ρ.isPullback_toAffineDescent K)
  rw [hf.comp, affineDescentMap_affineDescentToSpec]
  exact ρ'.isPullback_toAffineDescent K

/-- **Descent of equivariant open immersions of affine schemes.** -/
instance [IsOpenImmersion f] : IsOpenImmersion (hf.affineDescentMap K) :=
  MorphismProperty.of_isPullback_of_descendsAlong (P := @IsOpenImmersion)
    (Q := surjective ⊓ flat ⊓ quasiCompact) (hf.isPullback_affineDescentMap K).flip
    (ρ.toAffineDescent_prop K) inferInstance

end Scheme.SemilinearAction.IsEquivariant

/-! ### The cover of a colimit of a locally directed diagram is locally directed -/

namespace Scheme.IsLocallyDirected

variable {J : Type*} [Category* J] (F : J ⥤ Scheme.{u})
  [hF : ∀ {i j} (f : i ⟶ j), IsOpenImmersion (F.map f)]
  [(F ⋙ Scheme.forget).IsLocallyDirected] [Quiver.IsThin J] [Small.{u} J]


instance categoryOpenCoverI₀ : Category (openCover F).I₀ := inferInstanceAs (Category J)

/-- The open cover of the colimit of a locally directed diagram of open immersions by the
components is locally directed, with the transition maps of the diagram. -/
noncomputable instance locallyDirectedOpenCover : Scheme.Cover.LocallyDirected (openCover F) where
  trans h := F.map h
  trans_id := F.map_id
  trans_comp := F.map_comp
  w h := colimit.w F h
  directed {i j} x := by
    have hx := congr($(pullback.condition (f := (openCover F).f i) (g := (openCover F).f j)) x)
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hx
    obtain ⟨k, fi, fj, z, hi, -⟩ := (ι_eq_ι_iff F).1 hx
    refine ⟨k, fi, fj, z, ?_⟩
    apply (pullback.fst ((openCover F).f i) ((openCover F).f j)).isOpenEmbedding.injective
    have w : F.map fi ≫ (openCover F).f i = F.map fj ≫ (openCover F).f j :=
      (colimit.w F fi).trans (colimit.w F fj).symm
    exact congr($(pullback.lift_fst _ _ w) z).trans hi
  property_trans h := hF h

lemma openCover_trans {i j : J} (h : i ⟶ j) : Scheme.Cover.trans (openCover F) h = F.map h :=
  rfl

end Scheme.IsLocallyDirected

/-! ### Gluing the descents of stable affine opens -/

namespace Scheme.SemilinearAction

variable {G : Type*} [Group G] {L : Type u} [CommRing L] [MulSemiringAction G L]
  {X : Scheme.{u}} {p : X ⟶ Spec (.of L)} (ρ : X.SemilinearAction G p)

/-- The stable affine opens of `X`, ordered by inclusion. -/
abbrev StableAffineOpens : Type u :=
  {U : X.Opens // IsAffineOpen U ∧ ρ.IsStable U}

/-- The hypothesis of Galois descent of schemes: `X` is covered by stable affine opens, and the
intersection of two stable affine opens is affine (for example, if `X` is separated, see
`AlgebraicGeometry.Scheme.SemilinearAction.HasStableAffineCover.of_isAffineHom_diagonal`). -/
class HasStableAffineCover : Prop where
  exists_mem (x : X) : ∃ U : ρ.StableAffineOpens, x ∈ U.val
  isAffineOpen_inf (U V : ρ.StableAffineOpens) : IsAffineOpen (U.val ⊓ V.val)

lemma HasStableAffineCover.of_isAffineHom_diagonal [IsAffineHom (pullback.diagonal p)]
    (h : ∀ x : X, ∃ U : ρ.StableAffineOpens, x ∈ U.val) : ρ.HasStableAffineCover where
  exists_mem := h
  isAffineOpen_inf U V := isAffineHom_diagonal_iff.mp ‹_› ⊤ (isAffineOpen_top _) U.val (by simp)
    V.val (by simp) U.property.1 V.property.1

variable [ρ.HasStableAffineCover]

lemma StableAffineOpens.isAffineOpen {ρ : X.SemilinearAction G p} (U : ρ.StableAffineOpens) :
    IsAffineOpen U.val :=
  U.property.1

lemma StableAffineOpens.isStable {ρ : X.SemilinearAction G p} (U : ρ.StableAffineOpens) :
    ρ.IsStable U.val :=
  U.property.2

/-- The intersection of two stable affine opens. -/
def stableAffineInf (U V : ρ.StableAffineOpens) : ρ.StableAffineOpens :=
  ⟨U.val ⊓ V.val, HasStableAffineCover.isAffineOpen_inf U V, U.isStable.inf V.isStable⟩

lemma stableAffineInf_le_left (U V : ρ.StableAffineOpens) : ρ.stableAffineInf U V ≤ U :=
  inf_le_left (a := U.val)

lemma stableAffineInf_le_right (U V : ρ.StableAffineOpens) : ρ.stableAffineInf U V ≤ V :=
  inf_le_right (a := U.val)

lemma coe_stableAffineInf_le_left (U V : ρ.StableAffineOpens) :
    (ρ.stableAffineInf U V).val ≤ U.val :=
  inf_le_left (a := U.val)

lemma coe_stableAffineInf_le_right (U V : ρ.StableAffineOpens) :
    (ρ.stableAffineInf U V).val ≤ V.val :=
  inf_le_right (a := U.val)

/-- The open cover of `X` by its stable affine opens. -/
@[simps I₀ X f]
noncomputable def stableAffineCover : X.OpenCover where
  I₀ := ρ.StableAffineOpens
  X U := U.val
  f U := U.val.ι
  mem₀ := by
    rw [presieve₀_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_, inferInstance⟩
    obtain ⟨U, hx⟩ := HasStableAffineCover.exists_mem (ρ := ρ) x
    exact ⟨U, by simpa using hx⟩


instance : Preorder ρ.stableAffineCover.I₀ := inferInstanceAs (Preorder ρ.StableAffineOpens)

noncomputable instance : Scheme.Cover.LocallyDirected ρ.stableAffineCover where
  trans {U V} h := X.homOfLE (leOfHom h : U.val ≤ V.val)
  trans_id U := X.homOfLE_rfl U.val
  trans_comp h h' := (X.homOfLE_homOfLE _ _).symm
  w h := X.homOfLE_ι _
  property_trans h := inferInstanceAs (IsOpenImmersion (X.homOfLE _))
  directed {U V} x := by
    have hx : (pullback.fst U.val.ι V.val.ι ≫ U.val.ι) x ∈ U.val ⊓ V.val := by
      refine ⟨?_, ?_⟩
      · exact (pullback.fst U.val.ι V.val.ι x).property
      · rw [pullback.condition]
        exact (pullback.snd U.val.ι V.val.ι x).property
    refine ⟨ρ.stableAffineInf U V, homOfLE (ρ.stableAffineInf_le_left U V),
      homOfLE (ρ.stableAffineInf_le_right U V), ⟨_, hx⟩, ?_⟩
    apply (pullback.fst U.val.ι V.val.ι ≫ U.val.ι).isOpenEmbedding.injective
    have w : X.homOfLE (ρ.coe_stableAffineInf_le_left U V) ≫ U.val.ι =
        X.homOfLE (ρ.coe_stableAffineInf_le_right U V) ≫ V.val.ι := by
      simp
    have h := congr($(pullback.lift_fst_assoc _ _ w U.val.ι)
      (⟨_, hx⟩ : (ρ.stableAffineInf U V).val.toScheme))
    rw [X.homOfLE_ι] at h
    exact h

lemma stableAffineCover_trans {U V : ρ.StableAffineOpens} (h : U ⟶ V) :
    Scheme.Cover.trans ρ.stableAffineCover h = X.homOfLE (leOfHom h : U.val ≤ V.val) :=
  rfl

end Scheme.SemilinearAction

namespace Scheme.SemilinearAction

variable {G : Type*} [Group G] (K : Type u) {L : Type u} [Field K] [Field L] [Algebra K L]
  [MulSemiringAction G L] [IsGaloisGroup G K L] [Finite G]
  {X : Scheme.{u}} {p : X ⟶ Spec (.of L)} (ρ : X.SemilinearAction G p)

/-- The diagram of the descents `Spec Γ(U, ⊤)^G` of the stable affine opens `U` of `X`. -/
noncomputable abbrev descentFunctor : ρ.StableAffineOpens ⥤ Scheme.{u} where
  obj U := (ρ.restrict U.isStable).affineDescent K
  map {U V} h := (ρ.isEquivariant_homOfLE V.isStable U.isStable (leOfHom h)).affineDescentMap K
  map_id U := IsEquivariant.affineDescentMap_eq_id K _ (X.homOfLE_rfl U.val)
  map_comp _ _ := IsEquivariant.affineDescentMap_eq_comp K _ _ _
    (X.homOfLE_homOfLE _ _).symm

omit [Finite G] in
lemma descentFunctor_map {U V : ρ.StableAffineOpens} (h : U ⟶ V) :
    (ρ.descentFunctor K).map h =
      (ρ.isEquivariant_homOfLE V.isStable U.isStable (leOfHom h)).affineDescentMap K :=
  rfl

/-- The square formed by the inclusion of stable affine opens `U ≤ V` and their descents is a
pullback square. -/
lemma isPullback_descentFunctor_map {U V : ρ.StableAffineOpens} (h : U ⟶ V) :
    IsPullback ((ρ.restrict U.isStable).toAffineDescent K) (X.homOfLE (leOfHom h : U.val ≤ V.val))
      ((ρ.descentFunctor K).map h) ((ρ.restrict V.isStable).toAffineDescent K) :=
  have : IsAffine U.val := U.isAffineOpen
  have : IsAffine V.val := V.isAffineOpen
  IsEquivariant.isPullback_affineDescentMap K _

instance {U V : ρ.StableAffineOpens} (h : U ⟶ V) :
    IsOpenImmersion ((ρ.descentFunctor K).map h) :=
  have : IsAffine U.val := U.isAffineOpen
  have : IsAffine V.val := V.isAffineOpen
  inferInstanceAs (IsOpenImmersion (IsEquivariant.affineDescentMap K _))

variable [ρ.HasStableAffineCover]

instance : (ρ.descentFunctor K ⋙ Scheme.forget).IsLocallyDirected where
  cond {U V W} fU fV xU xV hx := by
    have : IsAffine U.val := U.isAffineOpen
    obtain ⟨u, rfl⟩ := ((ρ.restrict U.isStable).toAffineDescent K).surjective xU
    have hx' : (ρ.descentFunctor K).map fU ((ρ.restrict U.isStable).toAffineDescent K u) =
        (ρ.descentFunctor K).map fV xV := hx
    -- the image of `u` in `W` lies in `V`, by the pullback square for `V ≤ W`
    obtain ⟨z, hz₁, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := (ρ.descentFunctor K).map fV) (g := (ρ.restrict W.isStable).toAffineDescent K) xV
      (X.homOfLE (leOfHom fU : U.val ≤ W.val) u) (by
        rw [← Scheme.Hom.comp_apply, ← (ρ.isPullback_descentFunctor_map K fU).w,
          Scheme.Hom.comp_apply]
        exact hx'.symm)
    let v := (ρ.isPullback_descentFunctor_map K fV).isoPullback.inv z
    have hv₁ :
        X.homOfLE (leOfHom fV : V.val ≤ W.val) v = X.homOfLE (leOfHom fU : U.val ≤ W.val) u := by
      rw [← hz₂, ← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_snd]
    have hv₂ : (ρ.restrict V.isStable).toAffineDescent K v = xV := by
      rw [← hz₁, ← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst]
    have hvu : V.val.ι v = U.val.ι u := by
      rw [← X.homOfLE_ι (leOfHom fV : V.val ≤ W.val), Scheme.Hom.comp_apply, hv₁,
        ← Scheme.Hom.comp_apply, X.homOfLE_ι]
    have hx'' : u.val ∈ (ρ.stableAffineInf U V).val := ⟨u.property, by
      have h := v.property
      rwa [show v.val = u.val from hvu] at h⟩
    let w : (ρ.stableAffineInf U V).val.toScheme := ⟨u.val, hx''⟩
    have hwU : X.homOfLE (ρ.coe_stableAffineInf_le_left U V) w = u :=
      U.val.ι.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, X.homOfLE_ι]; rfl)
    have hwV : X.homOfLE (ρ.coe_stableAffineInf_le_right U V) w = v :=
      V.val.ι.isOpenEmbedding.injective (by
        rw [← Scheme.Hom.comp_apply, X.homOfLE_ι, hvu]; rfl)
    refine ⟨ρ.stableAffineInf U V, homOfLE (ρ.stableAffineInf_le_left U V),
      homOfLE (ρ.stableAffineInf_le_right U V),
      (ρ.restrict (ρ.stableAffineInf U V).isStable).toAffineDescent K w, ?_, ?_⟩
    · have := congr($((ρ.isPullback_descentFunctor_map K
        (homOfLE (ρ.stableAffineInf_le_left U V))).w) w)
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hwU] at this
      exact this
    · have := congr($((ρ.isPullback_descentFunctor_map K
        (homOfLE (ρ.stableAffineInf_le_right U V))).w) w)
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hwV, hv₂] at this
      exact this

/-- **Galois descent of schemes.** The descent of `X`: the colimit of the affine schemes
`Spec Γ(U, ⊤)^G` for the stable affine opens `U` of `X`. -/
noncomputable def descent : Scheme.{u} :=
  colimit (ρ.descentFunctor K)

/-- The inclusion `Spec Γ(U, ⊤)^G ⟶ ρ.descent K` of the descent of a stable affine open. -/
noncomputable def descentι (U : ρ.StableAffineOpens) :
    (ρ.restrict U.isStable).affineDescent K ⟶ ρ.descent K :=
  colimit.ι (ρ.descentFunctor K) U

instance (U : ρ.StableAffineOpens) : IsOpenImmersion (ρ.descentι K U) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (ρ.descentFunctor K) U))

@[reassoc]
lemma descentFunctor_map_descentι {U V : ρ.StableAffineOpens} (h : U ⟶ V) :
    (ρ.descentFunctor K).map h ≫ ρ.descentι K V = ρ.descentι K U :=
  colimit.w (ρ.descentFunctor K) h

/-- The structure morphism `ρ.descent K ⟶ Spec K`. -/
noncomputable def descentToSpec : ρ.descent K ⟶ Spec (.of K) :=
  colimit.desc (ρ.descentFunctor K)
    { pt := Spec (.of K)
      ι :=
        { app U := (ρ.restrict U.isStable).affineDescentToSpec K
          naturality {U V} h := by
            simp } }

@[reassoc (attr := simp)]
lemma descentι_descentToSpec (U : ρ.StableAffineOpens) :
    ρ.descentι K U ≫ ρ.descentToSpec K = (ρ.restrict U.isStable).affineDescentToSpec K :=
  colimit.ι_desc _ _

lemma homOfLE_toAffineDescent_descentι {U V : ρ.StableAffineOpens} (h : U ⟶ V) :
    X.homOfLE (leOfHom h : U.val ≤ V.val) ≫ (ρ.restrict V.isStable).toAffineDescent K ≫
        ρ.descentι K V =
      (ρ.restrict U.isStable).toAffineDescent K ≫ ρ.descentι K U := by
  rw [← (ρ.isPullback_descentFunctor_map K h).w_assoc, descentFunctor_map_descentι]

/-- The morphism `X ⟶ ρ.descent K`, glued from the `U ⟶ Spec Γ(U, ⊤)^G`. -/
noncomputable def toDescent : X ⟶ ρ.descent K :=
  ρ.stableAffineCover.glueMorphismsOfLocallyDirected
    (fun U ↦ (ρ.restrict U.isStable).toAffineDescent K ≫ ρ.descentι K U)
    fun h ↦ ρ.homOfLE_toAffineDescent_descentι K h

@[reassoc (attr := simp)]
lemma ι_toDescent (U : ρ.StableAffineOpens) :
    U.val.ι ≫ ρ.toDescent K = (ρ.restrict U.isStable).toAffineDescent K ≫ ρ.descentι K U :=
  ρ.stableAffineCover.map_glueMorphismsOfLocallyDirected _ _ U

lemma ι_act_toDescent (g : G) (U : ρ.StableAffineOpens) :
    U.val.ι ≫ ρ.act g ≫ ρ.toDescent K = U.val.ι ≫ ρ.toDescent K := by
  rw [← restrictAct_ι_assoc ρ U.isStable, ι_toDescent, ← restrict_act, act_toAffineDescent_assoc]

/-- The morphism `X ⟶ ρ.descent K` is invariant under the action. -/
@[reassoc (attr := simp)]
lemma act_toDescent (g : G) : ρ.act g ≫ ρ.toDescent K = ρ.toDescent K :=
  ρ.stableAffineCover.hom_ext _ _ fun U ↦ ρ.ι_act_toDescent K g U

lemma ι_toDescent_descentToSpec (U : ρ.StableAffineOpens) :
    U.val.ι ≫ ρ.toDescent K ≫ ρ.descentToSpec K =
      U.val.ι ≫ p ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
  rw [ι_toDescent_assoc, descentι_descentToSpec, toAffineDescent_affineDescentToSpec,
    Category.assoc]

@[reassoc (attr := simp)]
lemma toDescent_descentToSpec :
    ρ.toDescent K ≫ ρ.descentToSpec K = p ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) :=
  ρ.stableAffineCover.hom_ext _ _ fun U ↦ ρ.ι_toDescent_descentToSpec K U


/-! ### The descent of `X` is a descent: the base change of `ρ.descent K` is `X` -/

/-- The open cover of `ρ.descent K ×[Spec K] Spec L` by the base changes of the descents of the
stable affine opens. -/
noncomputable def pullbackCover :
    (pullback (ρ.descentToSpec K) (Spec.map (CommRingCat.ofHom (algebraMap K L)))).OpenCover :=
  (Scheme.IsLocallyDirected.openCover (ρ.descentFunctor K)).pullback₁ (pullback.fst _ _)

noncomputable instance : Category (ρ.pullbackCover K).I₀ :=
  inferInstanceAs (Category (Scheme.IsLocallyDirected.openCover (ρ.descentFunctor K)).I₀)

noncomputable instance : Scheme.Cover.LocallyDirected (ρ.pullbackCover K) :=
  inferInstanceAs (Scheme.Cover.LocallyDirected
    ((Scheme.IsLocallyDirected.openCover (ρ.descentFunctor K)).pullback₁ (pullback.fst _ _)))

lemma isPullback_pullback_descentι (U : ρ.StableAffineOpens) :
    IsPullback (pullback.snd (pullback.fst (ρ.descentToSpec K)
        (Spec.map (CommRingCat.ofHom (algebraMap K L)))) (ρ.descentι K U))
      (pullback.fst (pullback.fst (ρ.descentToSpec K)
        (Spec.map (CommRingCat.ofHom (algebraMap K L)))) (ρ.descentι K U) ≫ pullback.snd _ _)
      ((ρ.restrict U.isStable).affineDescentToSpec K)
      (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
  have := (IsPullback.of_hasPullback (pullback.fst (ρ.descentToSpec K)
    (Spec.map (CommRingCat.ofHom (algebraMap K L)))) (ρ.descentι K U)).flip.paste_vert
      (IsPullback.of_hasPullback (ρ.descentToSpec K)
        (Spec.map (CommRingCat.ofHom (algebraMap K L))))
  rwa [descentι_descentToSpec] at this

/-- A stable affine open `U` of `X` is the base change of its descent: the identification of `U`
with the corresponding component of `ρ.pullbackCover K`. -/
noncomputable def pullbackIso (U : ρ.StableAffineOpens) :
    U.val.toScheme ≅ pullback (pullback.fst (ρ.descentToSpec K)
      (Spec.map (CommRingCat.ofHom (algebraMap K L)))) (ρ.descentι K U) :=
  have : IsAffine U.val := U.isAffineOpen
  ((ρ.restrict U.isStable).isPullback_toAffineDescent K).isoIsPullback _ _
    (ρ.isPullback_pullback_descentι K U)

@[reassoc (attr := simp)]
lemma pullbackIso_hom_snd (U : ρ.StableAffineOpens) :
    (ρ.pullbackIso K U).hom ≫ pullback.snd _ _ = (ρ.restrict U.isStable).toAffineDescent K :=
  have : IsAffine U.val := U.isAffineOpen
  IsPullback.isoIsPullback_hom_fst _ _ _ _

@[reassoc (attr := simp)]
lemma pullbackIso_hom_fst_snd (U : ρ.StableAffineOpens) :
    (ρ.pullbackIso K U).hom ≫ pullback.fst _ _ ≫ pullback.snd _ _ = U.val.ι ≫ p :=
  have : IsAffine U.val := U.isAffineOpen
  IsPullback.isoIsPullback_hom_snd _ _ _ _

@[reassoc]
lemma pullbackIso_hom_fst (U : ρ.StableAffineOpens) :
    (ρ.pullbackIso K U).hom ≫ pullback.fst _ _ =
      U.val.ι ≫ pullback.lift (ρ.toDescent K) p (ρ.toDescent_descentToSpec K) := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.condition, pullbackIso_hom_snd_assoc, Category.assoc,
      pullback.lift_fst, ι_toDescent]
  · rw [Category.assoc, pullbackIso_hom_fst_snd, Category.assoc, pullback.lift_snd]

lemma pullbackCover_trans_fst {U V : ρ.StableAffineOpens} (h : U ⟶ V) :
    Scheme.Cover.trans (ρ.pullbackCover K) h ≫
        pullback.fst (pullback.fst (ρ.descentToSpec K)
          (Spec.map (CommRingCat.ofHom (algebraMap K L)))) (ρ.descentι K V) =
      pullback.fst _ (ρ.descentι K U) :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)

lemma pullbackCover_trans_snd {U V : ρ.StableAffineOpens} (h : U ⟶ V) :
    Scheme.Cover.trans (ρ.pullbackCover K) h ≫
        pullback.snd (pullback.fst (ρ.descentToSpec K)
          (Spec.map (CommRingCat.ofHom (algebraMap K L)))) (ρ.descentι K V) =
      pullback.snd _ (ρ.descentι K U) ≫ (ρ.descentFunctor K).map h :=
  pullback.lift_snd _ _ _

lemma homOfLE_pullbackIso_hom {U V : ρ.StableAffineOpens} (h : U ⟶ V) :
    X.homOfLE (leOfHom h : U.val ≤ V.val) ≫ (ρ.pullbackIso K V).hom =
      (ρ.pullbackIso K U).hom ≫ Scheme.Cover.trans (ρ.pullbackCover K) h := by
  apply pullback.hom_ext
  · have h₁ : X.homOfLE (leOfHom h : U.val ≤ V.val) ≫ (ρ.pullbackIso K V).hom ≫ pullback.fst _ _ =
        (ρ.pullbackIso K U).hom ≫ pullback.fst _ _ := by
      rw [pullbackIso_hom_fst, pullbackIso_hom_fst, X.homOfLE_ι_assoc]
    exact h₁.trans ((Category.assoc _ _ _).trans
      (congrArg ((ρ.pullbackIso K U).hom ≫ ·) (ρ.pullbackCover_trans_fst K h))).symm
  · have h₁ : X.homOfLE (leOfHom h : U.val ≤ V.val) ≫ (ρ.pullbackIso K V).hom ≫ pullback.snd _ _ =
        (ρ.pullbackIso K U).hom ≫ pullback.snd _ _ ≫ (ρ.descentFunctor K).map h := by
      rw [pullbackIso_hom_snd, pullbackIso_hom_snd_assoc, (ρ.isPullback_descentFunctor_map K h).w]
    exact h₁.trans ((Category.assoc _ _ _).trans
      (congrArg ((ρ.pullbackIso K U).hom ≫ ·) (ρ.pullbackCover_trans_snd K h))).symm

/-- The comparison map `X ⟶ ρ.descent K ×[Spec K] Spec L` is an isomorphism. -/
instance isIso_lift_toDescent :
    IsIso (pullback.lift (ρ.toDescent K) p (ρ.toDescent_descentToSpec K)) := by
  let α : ρ.stableAffineCover.functorOfLocallyDirected ≅
      (ρ.pullbackCover K).functorOfLocallyDirected :=
    NatIso.ofComponents (fun U ↦ ρ.pullbackIso K U) fun h ↦ ρ.homOfLE_pullbackIso_hom K h
  let h₁ := Scheme.OpenCover.isColimitCoconeOfLocallyDirected ρ.stableAffineCover
  let h₂ := Scheme.OpenCover.isColimitCoconeOfLocallyDirected (ρ.pullbackCover K)
  have : pullback.lift (ρ.toDescent K) p (ρ.toDescent_descentToSpec K) =
      (h₁.coconePointsIsoOfNatIso h₂ α).hom :=
    ρ.stableAffineCover.hom_ext _ _ fun U ↦
      ((ρ.pullbackIso_hom_fst K U).symm.trans
        (IsColimit.comp_coconePointsIsoOfNatIso_hom h₁ h₂ α U).symm)
  rw [this]
  exact (h₁.coconePointsIsoOfNatIso h₂ α).isIso_hom

/-- **Galois descent of schemes.** Let `L/K` be a finite Galois extension with Galois group `G`
and `X` a scheme over `Spec L` with a semilinear action of `G`, such that `X` is covered by stable
affine opens and the intersection of two stable affine opens is affine (e.g. `X` separated). Then
`X` is the base change of `ρ.descent K` along `Spec L ⟶ Spec K`, and the action of `g` on `X`
is the base change of `Spec g` (`AlgebraicGeometry.Scheme.SemilinearAction.act_toDescent`). -/
theorem isPullback_toDescent :
    IsPullback (ρ.toDescent K) p (ρ.descentToSpec K)
      (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
  IsPullback.of_iso_pullback ⟨ρ.toDescent_descentToSpec K⟩
    (asIso (pullback.lift (ρ.toDescent K) p (ρ.toDescent_descentToSpec K)))
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

end Scheme.SemilinearAction

namespace Scheme.SemilinearAction

variable {G : Type*} [Group G] (K : Type u) {L : Type u} [Field K] [Field L] [Algebra K L]
  [MulSemiringAction G L] [IsGaloisGroup G K L] [Finite G]
  {X : Scheme.{u}} {p : X ⟶ Spec (.of L)} (ρ : X.SemilinearAction G p) [ρ.HasStableAffineCover]

/-- **Descent of properties.** A property of morphisms satisfying fpqc descent descends from
`p : X ⟶ Spec L` to `ρ.descentToSpec K : ρ.descent K ⟶ Spec K`. Mathlib provides this for
universally closed, universally open and universally injective morphisms, isomorphisms, open
immersions and surjective morphisms (`Mathlib.AlgebraicGeometry.Morphisms.FlatDescent`), and for
morphisms locally of finite type or presentation, smooth, formally unramified and étale morphisms
(`Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent`). -/
lemma descentToSpec_of_descendsAlong (P : MorphismProperty Scheme.{u})
    [P.DescendsAlong (surjective ⊓ flat ⊓ quasiCompact)] (h : P p) : P (ρ.descentToSpec K) :=
  MorphismProperty.of_isPullback_of_descendsAlong (ρ.isPullback_toDescent K).flip
    (surjective_flat_quasiCompact_SpecMap_algebraMap K) h

/-- Conversely, a property stable under base change passes from `ρ.descentToSpec K` to `p`. -/
lemma of_descentToSpec (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    (h : P (ρ.descentToSpec K)) : P p :=
  MorphismProperty.of_isPullback (ρ.isPullback_toDescent K) h

end Scheme.SemilinearAction

/-! ### Descent of equivariant morphisms -/

/-- The open cover of `Spec (Π i, R i)` by the `Spec (R i)`, for a finite product. -/
@[simps I₀ X f]
noncomputable def Scheme.specPiOpenCover (ι : Type u) [Finite ι] (R : ι → Type u)
    [∀ i, CommRing (R i)] : (Spec (.of (Π i, R i))).OpenCover where
  I₀ := ι
  X i := Spec (.of (R i))
  f i := Spec.map (CommRingCat.ofHom (Pi.evalRingHom R i))
  mem₀ := by
    rw [presieve₀_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_, fun i ↦ inferInstance⟩
    obtain ⟨⟨i, q⟩, hq⟩ := (PrimeSpectrum.sigmaToPi_bijective R).surjective x
    exact ⟨i, q, hq⟩

namespace Scheme.SemilinearAction

variable {G : Type u} [Group G] (K : Type u) {L : Type u} [Field K] [Field L] [Algebra K L]
  [MulSemiringAction G L] [IsGaloisGroup G K L] [Finite G]
  {X : Scheme.{u}} {p : X ⟶ Spec (.of L)} (ρ : X.SemilinearAction G p) [ρ.HasStableAffineCover]

lemma toDescent_prop : (surjective ⊓ flat ⊓ quasiCompact) (ρ.toDescent K) := by
  have h := (ρ.isPullback_toDescent K).flip
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact MorphismProperty.of_isPullback (P := surjective) h
      (surjective_flat_quasiCompact_SpecMap_algebraMap K).1.1
  · exact MorphismProperty.of_isPullback (P := flat) h
      (surjective_flat_quasiCompact_SpecMap_algebraMap K).1.2
  · exact MorphismProperty.of_isPullback (P := quasiCompact) h
      (surjective_flat_quasiCompact_SpecMap_algebraMap K).2

instance : Surjective (ρ.toDescent K) := (ρ.toDescent_prop K).1.1

instance : Flat (ρ.toDescent K) := (ρ.toDescent_prop K).1.2

instance : QuasiCompact (ρ.toDescent K) := (ρ.toDescent_prop K).2

lemma includeLeft_tensorProductEquivPi_eval (g : G) :
    CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : L →+* L ⊗[K] L) ≫
        CommRingCat.ofHom (IsGaloisGroup.tensorProductEquivPi G K L : L ⊗[K] L →+* (G → L)) ≫
        CommRingCat.ofHom (Pi.evalRingHom (fun _ ↦ L) g) = 𝟙 _ := by
  ext x
  simp

lemma includeRight_tensorProductEquivPi_eval (g : G) :
    CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom : L →+* L ⊗[K] L) ≫
        CommRingCat.ofHom (IsGaloisGroup.tensorProductEquivPi G K L : L ⊗[K] L →+* (G → L)) ≫
        CommRingCat.ofHom (Pi.evalRingHom (fun _ ↦ L) g) =
      CommRingCat.ofHom (MulSemiringAction.toRingHom G L g) := by
  ext x
  simp

/-- Two morphisms `a b : Z ⟶ X` with `a ≫ ρ.toDescent K = b ≫ ρ.toDescent K` differ, locally on
`Z`, by the action of `G`. This uses `L ⊗[K] L ≅ (G → L)`. -/
theorem exists_openCover_eq_comp_act {Z : Scheme.{u}} {a b : Z ⟶ X}
    (hab : a ≫ ρ.toDescent K = b ≫ ρ.toDescent K) :
    ∃ (𝒰 : Scheme.OpenCover.{u} Z) (σ : 𝒰.I₀ → G), ∀ i, 𝒰.f i ≫ b = 𝒰.f i ≫ a ≫ ρ.act (σ i) := by
  have hc : (a ≫ p) ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) =
      (b ≫ p) ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
    rw [Category.assoc, Category.assoc, ← ρ.toDescent_descentToSpec K, reassoc_of% hab]
  let e : L ⊗[K] L ≃ₐ[L] (G → L) := IsGaloisGroup.tensorProductEquivPi G K L
  let c := pullback.lift (a ≫ p) (b ≫ p) hc ≫ (pullbackSpecIso K L L).hom
  let d : Z ⟶ Spec (.of (G → L)) :=
    c ≫ Spec.map (CommRingCat.ofHom (e.symm : (G → L) →+* L ⊗[K] L))
  have he : CommRingCat.ofHom (e : L ⊗[K] L →+* (G → L)) ≫
      CommRingCat.ofHom (e.symm : (G → L) →+* L ⊗[K] L) = 𝟙 _ :=
    CommRingCat.hom_ext (RingHom.ext fun x ↦ e.symm_apply_apply x)
  have hd : d ≫ Spec.map (CommRingCat.ofHom (e : L ⊗[K] L →+* (G → L))) = c := by
    rw [Category.assoc, ← Spec.map_comp, he, Spec.map_id, Category.comp_id]
  have ha : a ≫ p = d ≫ Spec.map (CommRingCat.ofHom (e : L ⊗[K] L →+* (G → L))) ≫
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) := by
    rw [reassoc_of% hd, Category.assoc, pullbackSpecIso_hom_fst, pullback.lift_fst]
  have hb : b ≫ p = d ≫ Spec.map (CommRingCat.ofHom (e : L ⊗[K] L →+* (G → L))) ≫
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom) := by
    rw [reassoc_of% hd, Category.assoc, pullbackSpecIso_hom_snd, pullback.lift_snd]
  suffices key : ∀ g : G,
      pullback.fst d (Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : G ↦ L) g))) ≫ b =
        pullback.fst d (Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : G ↦ L) g))) ≫ a ≫
          ρ.act g from
    ⟨(Scheme.specPiOpenCover G (fun _ ↦ L)).pullback₁ d, fun g ↦ g, key⟩
  intro g
  have hw := pullback.condition (f := d)
    (g := Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : G ↦ L) g)))
  apply (ρ.isPullback_toDescent K).hom_ext
  · simp only [Category.assoc, act_toDescent, hab]
  · rw [Category.assoc, Category.assoc, Category.assoc, ρ.act_comp, hb, reassoc_of% ha,
      reassoc_of% hw, reassoc_of% hw]
    simp only [e, ← Spec.map_comp, Category.assoc, includeRight_tensorProductEquivPi_eval,
      includeLeft_tensorProductEquivPi_eval, Category.comp_id]

/-- A morphism out of `X` that is invariant under the action of `G` takes the same value on two
morphisms `a b : Z ⟶ X` with `a ≫ ρ.toDescent K = b ≫ ρ.toDescent K`. -/
lemma comp_eq_of_comp_toDescent_eq {T : Scheme.{u}} (h : X ⟶ T) (hh : ∀ g, ρ.act g ≫ h = h)
    {Z : Scheme.{u}} {a b : Z ⟶ X} (hab : a ≫ ρ.toDescent K = b ≫ ρ.toDescent K) :
    a ≫ h = b ≫ h := by
  obtain ⟨𝒰, σ, hσ⟩ := ρ.exists_openCover_eq_comp_act K hab
  refine 𝒰.hom_ext _ _ fun i ↦ ?_
  rw [reassoc_of% hσ i, hh]

/-- **Descent of invariant morphisms.** A `G`-invariant morphism `X ⟶ T` factors uniquely through
`ρ.toDescent K : X ⟶ ρ.descent K`. -/
noncomputable def descDescent {T : Scheme.{u}} (h : X ⟶ T) (hh : ∀ g, ρ.act g ≫ h = h) :
    ρ.descent K ⟶ T :=
  EffectiveEpi.desc (ρ.toDescent K) h fun _ _ hab ↦ ρ.comp_eq_of_comp_toDescent_eq K h hh hab

@[reassoc (attr := simp)]
lemma toDescent_descDescent {T : Scheme.{u}} (h : X ⟶ T) (hh : ∀ g, ρ.act g ≫ h = h) :
    ρ.toDescent K ≫ ρ.descDescent K h hh = h :=
  EffectiveEpi.fac _ _ _

end Scheme.SemilinearAction

namespace Scheme.SemilinearAction.IsEquivariant

variable {G : Type u} [Group G] (K : Type u) {L : Type u} [Field K] [Field L] [Algebra K L]
  [MulSemiringAction G L] [IsGaloisGroup G K L] [Finite G]
  {X Y : Scheme.{u}} {p : X ⟶ Spec (.of L)} {p' : Y ⟶ Spec (.of L)}
  {ρ : X.SemilinearAction G p} {ρ' : Y.SemilinearAction G p'} [ρ.HasStableAffineCover]
  [ρ'.HasStableAffineCover] {f : Y ⟶ X} (hf : ρ.IsEquivariant ρ' f)

/-- **Galois descent of equivariant morphisms.** -/
noncomputable def descentMap : ρ'.descent K ⟶ ρ.descent K :=
  ρ'.descDescent K (f ≫ ρ.toDescent K) fun g ↦ by
    rw [reassoc_of% hf.act_comp g, act_toDescent]

@[reassoc (attr := simp)]
lemma toDescent_descentMap : ρ'.toDescent K ≫ hf.descentMap K = f ≫ ρ.toDescent K :=
  ρ'.toDescent_descDescent K _ _

@[reassoc (attr := simp)]
lemma descentMap_descentToSpec : hf.descentMap K ≫ ρ.descentToSpec K = ρ'.descentToSpec K := by
  rw [← cancel_epi (ρ'.toDescent K), toDescent_descentMap_assoc, toDescent_descentToSpec,
    toDescent_descentToSpec, reassoc_of% hf.comp]

/-- The descent of an equivariant morphism is the unique morphism compatible with `toDescent`. -/
lemma eq_descentMap {f₀ : ρ'.descent K ⟶ ρ.descent K}
    (h : ρ'.toDescent K ≫ f₀ = f ≫ ρ.toDescent K) : f₀ = hf.descentMap K := by
  rw [← cancel_epi (ρ'.toDescent K), h, toDescent_descentMap]

/-- An equivariant morphism is the base change of its descent. -/
theorem isPullback_descentMap :
    IsPullback (ρ'.toDescent K) f (hf.descentMap K) (ρ.toDescent K) := by
  refine IsPullback.of_bot (v₂₁ := p) (v₂₂ := ρ.descentToSpec K)
    (h₃₁ := Spec.map (CommRingCat.ofHom (algebraMap K L))) ?_ (by simp)
    (ρ.isPullback_toDescent K)
  rw [hf.comp, descentMap_descentToSpec]
  exact ρ'.isPullback_toDescent K

lemma descentMap_id :
    (Scheme.SemilinearAction.isEquivariant_id ρ).descentMap K = 𝟙 _ :=
  ((Scheme.SemilinearAction.isEquivariant_id ρ).eq_descentMap K (by simp)).symm

lemma descentMap_comp {Z : Scheme.{u}} {p'' : Z ⟶ Spec (.of L)}
    {ρ'' : Z.SemilinearAction G p''} [ρ''.HasStableAffineCover] {f' : Z ⟶ Y}
    (hf' : ρ'.IsEquivariant ρ'' f') :
    (hf.comp' hf').descentMap K = hf'.descentMap K ≫ hf.descentMap K :=
  ((hf.comp' hf').eq_descentMap K (by simp)).symm

end Scheme.SemilinearAction.IsEquivariant

namespace Scheme.SemilinearAction

variable {G : Type u} [Group G] (K : Type u) {L : Type u} [Field K] [Field L] [Algebra K L]
  [MulSemiringAction G L] [IsGaloisGroup G K L] [Finite G]
  {X Y : Scheme.{u}} {p : X ⟶ Spec (.of L)} {p' : Y ⟶ Spec (.of L)}
  (ρ : X.SemilinearAction G p) (ρ' : Y.SemilinearAction G p') [ρ.HasStableAffineCover]
  [ρ'.HasStableAffineCover]

/-- The base change `Y ⟶ X` of a morphism `ρ'.descent K ⟶ ρ.descent K` over `Spec K`. -/
noncomputable def baseChangeMap (f₀ : ρ'.descent K ⟶ ρ.descent K)
    (hf₀ : f₀ ≫ ρ.descentToSpec K = ρ'.descentToSpec K) : Y ⟶ X :=
  (ρ.isPullback_toDescent K).lift (ρ'.toDescent K ≫ f₀) p' (by
    rw [Category.assoc, hf₀, toDescent_descentToSpec])

@[reassoc (attr := simp)]
lemma baseChangeMap_toDescent (f₀ : ρ'.descent K ⟶ ρ.descent K)
    (hf₀ : f₀ ≫ ρ.descentToSpec K = ρ'.descentToSpec K) :
    ρ.baseChangeMap K ρ' f₀ hf₀ ≫ ρ.toDescent K = ρ'.toDescent K ≫ f₀ :=
  IsPullback.lift_fst _ _ _ _

@[reassoc (attr := simp)]
lemma baseChangeMap_comp (f₀ : ρ'.descent K ⟶ ρ.descent K)
    (hf₀ : f₀ ≫ ρ.descentToSpec K = ρ'.descentToSpec K) :
    ρ.baseChangeMap K ρ' f₀ hf₀ ≫ p = p' :=
  IsPullback.lift_snd _ _ _ _

lemma isEquivariant_baseChangeMap (f₀ : ρ'.descent K ⟶ ρ.descent K)
    (hf₀ : f₀ ≫ ρ.descentToSpec K = ρ'.descentToSpec K) :
    ρ.IsEquivariant ρ' (ρ.baseChangeMap K ρ' f₀ hf₀) where
  comp := ρ.baseChangeMap_comp K ρ' f₀ hf₀
  act_comp g := by
    apply (ρ.isPullback_toDescent K).hom_ext
    · simp
    · rw [Category.assoc, Category.assoc, ρ.act_comp, baseChangeMap_comp_assoc,
        baseChangeMap_comp, ρ'.act_comp]

/-- **Galois descent of morphisms.** Equivariant morphisms `Y ⟶ X` are in bijection with
morphisms `ρ'.descent K ⟶ ρ.descent K` over `Spec K`. -/
@[simps]
noncomputable def isEquivariantEquiv :
    {f : Y ⟶ X // ρ.IsEquivariant ρ' f} ≃
      {f₀ : ρ'.descent K ⟶ ρ.descent K // f₀ ≫ ρ.descentToSpec K = ρ'.descentToSpec K} where
  toFun f := ⟨f.property.descentMap K, f.property.descentMap_descentToSpec K⟩
  invFun f₀ := ⟨ρ.baseChangeMap K ρ' f₀.val f₀.property,
    ρ.isEquivariant_baseChangeMap K ρ' f₀.val f₀.property⟩
  left_inv f := Subtype.ext ((ρ.isPullback_toDescent K).hom_ext
    (by rw [baseChangeMap_toDescent, IsEquivariant.toDescent_descentMap])
    (by rw [baseChangeMap_comp, f.property.comp]))
  right_inv f₀ := Subtype.ext
    ((ρ.isEquivariant_baseChangeMap K ρ' f₀.val f₀.property).eq_descentMap K
      (ρ.baseChangeMap_toDescent K ρ' f₀.val f₀.property).symm).symm

section BaseChange

variable {G : Type u} [Group G] (K : Type u) {L : Type u} [Field K] [Field L] [Algebra K L]
  [MulSemiringAction G L] [IsGaloisGroup G K L] [Finite G]

omit [Finite G] in
variable (G) in
lemma baseChange_act_fst {Y : Scheme.{u}} (f : Y ⟶ Spec (.of K)) (g : G) :
    (baseChange G (L := L) f).act g ≫ pullback.fst _ _ = pullback.fst _ _ := by
  simp

variable {Y : Scheme.{u}} (f : Y ⟶ Spec (.of K)) [(baseChange G (L := L) f).HasStableAffineCover]

variable (G) in
/-- The morphism from the descent of `Y ×[Spec K] Spec L` to `Y`. It is an isomorphism
(`AlgebraicGeometry.Scheme.SemilinearAction.isIso_descentToBaseChange`): descent is unique.
-/
noncomputable def descentToBaseChange : (baseChange G (L := L) f).descent K ⟶ Y :=
  (baseChange G (L := L) f).descDescent K (pullback.fst _ _) (baseChange_act_fst G K (L := L) f)

@[reassoc (attr := simp)]
lemma toDescent_descentToBaseChange :
    (baseChange G (L := L) f).toDescent K ≫ descentToBaseChange G K (L := L) f = pullback.fst _ _ :=
  (baseChange G (L := L) f).toDescent_descDescent K _ _

@[reassoc (attr := simp)]
lemma descentToBaseChange_comp :
    descentToBaseChange G K (L := L) f ≫ f = (baseChange G (L := L) f).descentToSpec K := by
  rw [← cancel_epi ((baseChange G (L := L) f).toDescent K), toDescent_descentToBaseChange_assoc,
    toDescent_descentToSpec, pullback.condition]

/-- **Uniqueness of Galois descent.** The descent of `Y ×[Spec K] Spec L`, with the action of `G`
on the second factor, is `Y`. -/
instance isIso_descentToBaseChange : IsIso (descentToBaseChange G K (L := L) f) := by
  have h : IsPullback (𝟙 _) ((baseChange G (L := L) f).toDescent K) (pullback.fst _ _)
      (descentToBaseChange G K (L := L) f) := by
    refine IsPullback.of_right (h₁₂ := pullback.snd f (Spec.map (CommRingCat.ofHom
      (algebraMap K L)))) (v₁₃ := Spec.map (CommRingCat.ofHom (algebraMap K L))) (h₂₂ := f) ?_
      (by simp) (IsPullback.of_hasPullback _ _).flip
    rw [Category.id_comp, descentToBaseChange_comp]
    exact ((baseChange G (L := L) f).isPullback_toDescent K).flip
  have hfst : (surjective ⊓ flat ⊓ quasiCompact)
      (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap K L)))) := by
    have h' := (IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom (algebraMap K L)))).flip
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact MorphismProperty.of_isPullback (P := surjective) h'
        (surjective_flat_quasiCompact_SpecMap_algebraMap K).1.1
    · exact MorphismProperty.of_isPullback (P := flat) h'
        (surjective_flat_quasiCompact_SpecMap_algebraMap K).1.2
    · exact MorphismProperty.of_isPullback (P := quasiCompact) h'
        (surjective_flat_quasiCompact_SpecMap_algebraMap K).2
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (P := MorphismProperty.isomorphisms Scheme) (Q := surjective ⊓ flat ⊓ quasiCompact) h hfst
    (MorphismProperty.isomorphisms.infer_property _)

end BaseChange

end Scheme.SemilinearAction

end AlgebraicGeometry
