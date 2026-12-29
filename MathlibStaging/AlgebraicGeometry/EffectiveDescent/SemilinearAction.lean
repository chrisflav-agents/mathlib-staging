/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.AffineScheme
public import MathlibStaging.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Cover.Directed

/-!
# Semilinear actions on schemes

Let `G` be a group acting on a commutative ring `L`. A *semilinear action* of `G` on a scheme `X`
over `Spec L` (`AlgebraicGeometry.Scheme.SemilinearAction`) is a family of morphisms
`act g : X ⟶ X` over `Spec g : Spec L ⟶ Spec L` with `act 1 = 𝟙` and
`act (g * h) = act g ≫ act h`. For example, `G` acts on the base change `Y ×[Spec K] Spec L` of a
`K`-scheme `Y` through the second factor (`AlgebraicGeometry.Scheme.SemilinearAction.baseChange`).
This file sets up the input of Galois descent of schemes
(`MathlibStaging.AlgebraicGeometry.EffectiveDescent.Galois`).

## Main definitions and results

* `AlgebraicGeometry.Scheme.SemilinearAction.restrict`: the restriction to a stable open.
* `AlgebraicGeometry.Scheme.SemilinearAction.prod`: the diagonal action on a fibre product over
  `Spec L`.
* `AlgebraicGeometry.Scheme.SemilinearAction.Sections`: the global sections, an `L`-algebra on
  which `G` acts by semilinear ring automorphisms.
* `AlgebraicGeometry.Scheme.SemilinearAction.IsEquivariant`: equivariant morphisms.
* `AlgebraicGeometry.Scheme.SemilinearAction.HasStableAffineCover`: `X` is covered by stable
  affine opens. The stable affine opens then form a locally directed open cover
  (`AlgebraicGeometry.Scheme.SemilinearAction.stableAffineCover`), for finite `G`.
* `AlgebraicGeometry.Scheme.SemilinearAction.exists_stableAffineOpens_subset_le`: for finite
  `G`, a finite set of points whose translates lie in an open `V` of an affine open lies in a
  stable affine open contained in `V`. No separatedness is needed: the stable affine open is an
  intersection of translates of a basic open, all contained in the affine open.
* `AlgebraicGeometry.Scheme.SemilinearAction.HasStableAffineCover.of_exists_isAffineOpen`,
  `AlgebraicGeometry.Scheme.SemilinearAction.HasStableAffineCover.of_finite_subset`: if every
  orbit (e.g. if every finite set of points) lies in an affine open, then `X` has a stable affine
  cover. Base changes `Y ×[Spec K] Spec L` and affine schemes have stable affine covers.
-/

@[expose] public section

universe u

open CategoryTheory Limits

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

@[reassoc]
lemma baseChange_act_fst {K : Type u} [CommRing K] [Algebra K L] [SMulCommClass G K L]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (.of K)) (g : G) :
    (baseChange G (L := L) f).act g ≫ pullback.fst _ _ = pullback.fst _ _ := by
  simp

variable {ρ} in
/-- The diagonal semilinear action on the fibre product `X ×[Spec L] Y`. -/
noncomputable def prod {Y : Scheme.{u}} {q : Y ⟶ Spec (.of L)} (ρ' : Y.SemilinearAction G q) :
    (pullback p q).SemilinearAction G (pullback.fst p q ≫ p) where
  act g := pullback.map p q p q (ρ.act g) (ρ'.act g) ((spec G L).act g)
    (ρ.act_comp g).symm (ρ'.act_comp g).symm
  act_one := by apply pullback.hom_ext <;> simp [ρ.act_one, ρ'.act_one]
  act_mul g h := by apply pullback.hom_ext <;> simp [ρ.act_mul, ρ'.act_mul]
  act_comp g := by simp [ρ.act_comp]

@[reassoc (attr := simp)]
lemma prod_act_fst {Y : Scheme.{u}} {q : Y ⟶ Spec (.of L)} (ρ' : Y.SemilinearAction G q)
    (g : G) : (ρ.prod ρ').act g ≫ pullback.fst p q = pullback.fst p q ≫ ρ.act g :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma prod_act_snd {Y : Scheme.{u}} {q : Y ⟶ Spec (.of L)} (ρ' : Y.SemilinearAction G q)
    (g : G) : (ρ.prod ρ').act g ≫ pullback.snd p q = pullback.snd p q ≫ ρ'.act g :=
  pullback.lift_snd _ _ _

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
  comp_over : f ≫ p = p'
  act_comp (g : G) : ρ'.act g ≫ f = f ≫ ρ.act g

lemma isEquivariant_id : ρ.IsEquivariant ρ (𝟙 X) :=
  ⟨by simp, fun g ↦ by simp⟩

variable {ρ ρ'}

lemma IsEquivariant.comp {Z : Scheme.{u}} {p'' : Z ⟶ Spec (.of L)}
    {ρ'' : Z.SemilinearAction G p''} {f : Y ⟶ X} {f' : Z ⟶ Y} (hf : ρ.IsEquivariant ρ' f)
    (hf' : ρ'.IsEquivariant ρ'' f') : ρ.IsEquivariant ρ'' (f' ≫ f) :=
  ⟨by rw [Category.assoc, hf.comp_over, hf'.comp_over], fun g ↦ by
    rw [reassoc_of% hf'.act_comp, hf.act_comp, Category.assoc]⟩

lemma IsEquivariant.appTop_algebraMap_apply {f : Y ⟶ X} (hf : ρ.IsEquivariant ρ' f) (x : L) :
    f.appTop (((Scheme.ΓSpecIso (.of L)).inv ≫ p.appTop) x) =
      ((Scheme.ΓSpecIso (.of L)).inv ≫ p'.appTop) x := by
  rw [← hf.comp_over, Scheme.Hom.comp_appTop, ← Category.assoc, CommRingCat.comp_apply]
  rfl

lemma IsEquivariant.appTop_act_apply {f : Y ⟶ X} (hf : ρ.IsEquivariant ρ' f) (g : G)
    (s : Γ(X, ⊤)) : f.appTop ((ρ.act g).appTop s) = (ρ'.act g).appTop (f.appTop s) := by
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    ← Scheme.Hom.comp_appTop, hf.act_comp]

/-- The inverse of an equivariant isomorphism is equivariant. -/
lemma IsEquivariant.inv {f : Y ⟶ X} [IsIso f] (hf : ρ.IsEquivariant ρ' f) :
    ρ'.IsEquivariant ρ (inv f) :=
  ⟨by rw [IsIso.inv_comp_eq, hf.comp_over], fun g ↦ by
    rw [IsIso.eq_inv_comp, ← reassoc_of% (hf.act_comp g), IsIso.hom_inv_id, Category.comp_id]⟩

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

section StableAffineOpens

/-! ### Stable affine opens -/

lemma mem_iInf_preimage_act_iff [Finite G] {U : X.Opens} {x : X} :
    x ∈ ⨅ g, ρ.act g ⁻¹ᵁ U ↔ ∀ g, ρ.act g x ∈ U := by
  rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
  rfl

lemma act_act_apply (g h : G) (x : X) : ρ.act h (ρ.act g x) = ρ.act (g * h) x := by
  rw [ρ.act_mul, Scheme.Hom.comp_apply]

/-- The intersection `⋂_g (act g)⁻¹ U` of the translates of an open is stable. -/
lemma isStable_iInf_preimage_act [Finite G] (U : X.Opens) : ρ.IsStable (⨅ g, ρ.act g ⁻¹ᵁ U) :=
  fun h ↦ by
    ext x
    refine (ρ.mem_iInf_preimage_act_iff (x := ρ.act h x)).trans
      (Iff.trans ?_ ρ.mem_iInf_preimage_act_iff.symm)
    simp only [act_act_apply]
    exact ⟨fun H g ↦ by simpa using H (h⁻¹ * g), fun H g ↦ H _⟩

lemma iInf_preimage_act_le [Finite G] (U : X.Opens) : ⨅ g, ρ.act g ⁻¹ᵁ U ≤ U := fun x hx ↦ by
  simpa [ρ.act_one] using (ρ.mem_iInf_preimage_act_iff.1 hx) 1

/-- The stable affine opens of `X`, ordered by inclusion. -/
abbrev StableAffineOpens : Type u :=
  {U : X.Opens // IsAffineOpen U ∧ ρ.IsStable U}

lemma StableAffineOpens.isAffineOpen {ρ : X.SemilinearAction G p} (U : ρ.StableAffineOpens) :
    IsAffineOpen U.val :=
  U.property.1

lemma StableAffineOpens.isStable {ρ : X.SemilinearAction G p} (U : ρ.StableAffineOpens) :
    ρ.IsStable U.val :=
  U.property.2

/-- **Stable affine opens from orbits.** Let `s` be a finite set of points whose translates lie
in an open `V` contained in an affine open `U` (e.g. `s` stable and `s ⊆ V`). Then `s` lies in a
stable affine open contained in `V`.

The intersection `S` of the translates of `V` is a stable open containing the orbits, a basic
open `T` of `U` contains the orbits and lies in `S` (prime avoidance), and the intersection of
the translates of `T` is a stable affine open: the translates of `T` are affine opens of the
affine scheme `U`, so no separatedness is needed. -/
theorem exists_stableAffineOpens_subset_le [Finite G] {U V : X.Opens} (hU : IsAffineOpen U)
    (hVU : V ≤ U) {s : Set X} (hs : s.Finite) (hsV : ∀ g, ∀ x ∈ s, ρ.act g x ∈ V) :
    ∃ W : ρ.StableAffineOpens, s ⊆ W.val ∧ W.val ≤ V := by
  have hS := ρ.isStable_iInf_preimage_act V
  have horbit : Set.image2 (ρ.act · ·) Set.univ s ⊆ (⨅ g, ρ.act g ⁻¹ᵁ V :) := by
    rintro _ ⟨g, -, x, hx, rfl⟩
    exact ρ.mem_iInf_preimage_act_iff.2 fun h ↦ by rw [act_act_apply]; exact hsV _ x hx
  obtain ⟨f, hf, hfS⟩ := hU.exists_subset_basicOpen_le (Set.finite_univ.image2 _ hs) horbit
    ((ρ.iInf_preimage_act_le V).trans hVU)
  have hT (g : G) : ρ.act g ⁻¹ᵁ X.basicOpen f ≤ ⨅ g, ρ.act g ⁻¹ᵁ V := fun y hy ↦
    (hS.act_mem_iff g y).1 (hfS hy)
  refine ⟨⟨⨅ g, ρ.act g ⁻¹ᵁ X.basicOpen f, hU.iInf_of_le
      (fun g ↦ (hU.basicOpen f).preimage_of_isIso (ρ.act g))
      (fun g ↦ (hT g).trans ((ρ.iInf_preimage_act_le V).trans hVU)),
      ρ.isStable_iInf_preimage_act _⟩,
    fun x hx ↦ ρ.mem_iInf_preimage_act_iff.2 fun g ↦ hf (Set.mem_image2_of_mem trivial hx), ?_⟩
  exact (ρ.iInf_preimage_act_le _).trans (hfS.trans (ρ.iInf_preimage_act_le V))

/-- A point whose orbit lies in an open `V` contained in an affine open lies in a stable affine
open contained in `V`. -/
theorem exists_stableAffineOpens_mem_le [Finite G] {U V : X.Opens} (hU : IsAffineOpen U)
    (hVU : V ≤ U) {x : X} (hx : ∀ g, ρ.act g x ∈ V) :
    ∃ W : ρ.StableAffineOpens, x ∈ W.val ∧ W.val ≤ V := by
  obtain ⟨W, hW, hWV⟩ := ρ.exists_stableAffineOpens_subset_le hU hVU (Set.finite_singleton x)
    fun g y hy ↦ by rw [Set.mem_singleton_iff.1 hy]; exact hx g
  exact ⟨W, hW rfl, hWV⟩

/-- Two stable affine opens containing `x` contain a stable affine open containing `x`. -/
theorem exists_stableAffineOpens_le_inf [Finite G] (U V : ρ.StableAffineOpens) {x : X}
    (hx : x ∈ U.val ⊓ V.val) : ∃ W : ρ.StableAffineOpens, x ∈ W.val ∧ W ≤ U ∧ W ≤ V := by
  obtain ⟨W, hxW, hW⟩ := ρ.exists_stableAffineOpens_mem_le U.isAffineOpen inf_le_left
    (V := U.val ⊓ V.val) fun g ↦ (U.isStable.inf V.isStable).act_mem_iff g x |>.2 hx
  exact ⟨W, hxW, hW.trans inf_le_left, hW.trans inf_le_right⟩

/-- The hypothesis of Galois descent of schemes: `X` is covered by stable affine opens. -/
class HasStableAffineCover : Prop where
  exists_mem (x : X) : ∃ U : ρ.StableAffineOpens, x ∈ U.val

instance [IsAffine X] : ρ.HasStableAffineCover :=
  ⟨fun _ ↦ ⟨⟨⊤, isAffineOpen_top X, ρ.isStable_top⟩, trivial⟩⟩

/-- If the orbit of every point lies in an affine open, then `X` has a stable affine cover. -/
theorem HasStableAffineCover.of_exists_isAffineOpen [Finite G]
    (h : ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ ∀ g, ρ.act g x ∈ U) :
    ρ.HasStableAffineCover where
  exists_mem x := by
    obtain ⟨U, hU, hx⟩ := h x
    obtain ⟨W, hxW, -⟩ := ρ.exists_stableAffineOpens_mem_le hU le_rfl hx
    exact ⟨W, hxW⟩

/-- **Stable affine covers from finite sets of points.** If every finite set of points of `X`
lies in an affine open (for example, if `X` is quasi-projective), then `X` has a stable affine
cover. -/
theorem HasStableAffineCover.of_finite_subset
    [Finite G] (h : ∀ s : Set X, s.Finite → ∃ U : X.Opens, IsAffineOpen U ∧ s ⊆ U) :
    ρ.HasStableAffineCover :=
  .of_exists_isAffineOpen ρ fun x ↦
    have ⟨U, hU, hs⟩ := h _ (Set.finite_range (ρ.act · x))
    ⟨U, hU, fun g ↦ hs ⟨g, rfl⟩⟩

/-- The base change of a scheme over `Spec K` has a stable affine cover: the preimages of affine
opens are stable affine opens. -/
instance {K : Type u} [CommRing K] [Algebra K L] [SMulCommClass G K L] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of K)) : (baseChange G (L := L) f).HasStableAffineCover where
  exists_mem x := by
    obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset
      (x := pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap K L))) x) (U := ⊤) trivial
    have : IsAffineHom (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap K L)))) :=
      isAffineHom.pullback_fst _ _ inferInstance
    refine ⟨⟨pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap K L))) ⁻¹ᵁ U,
      hU.preimage _, fun g ↦ ?_⟩, hx⟩
    rw [← Scheme.Hom.comp_preimage, baseChange_act_fst]

variable [ρ.HasStableAffineCover]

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

noncomputable instance [Finite G] : Scheme.Cover.LocallyDirected ρ.stableAffineCover where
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
    obtain ⟨W, hxW, hWU, hWV⟩ := ρ.exists_stableAffineOpens_le_inf U V hx
    refine ⟨W, homOfLE hWU, homOfLE hWV, ⟨_, hxW⟩, ?_⟩
    apply (pullback.fst U.val.ι V.val.ι ≫ U.val.ι).isOpenEmbedding.injective
    have w : X.homOfLE (show W.val ≤ U.val from hWU) ≫ U.val.ι =
        X.homOfLE (show W.val ≤ V.val from hWV) ≫ V.val.ι := by
      simp
    have h := congr($(pullback.lift_fst_assoc _ _ w U.val.ι) (⟨_, hxW⟩ : W.val.toScheme))
    rw [X.homOfLE_ι] at h
    exact h

lemma stableAffineCover_trans [Finite G] {U V : ρ.StableAffineOpens} (h : U ⟶ V) :
    Scheme.Cover.trans ρ.stableAffineCover h = X.homOfLE (leOfHom h : U.val ≤ V.val) :=
  rfl

end StableAffineOpens

end Scheme.SemilinearAction

end AlgebraicGeometry
