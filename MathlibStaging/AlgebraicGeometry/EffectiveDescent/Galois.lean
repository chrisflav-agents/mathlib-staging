/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.FieldTheory.Galois.Descent
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent

/-!
# Galois descent of schemes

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
    exact (hU.act_mem_iff g (U.ι x)).2 x.2)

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
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, Scheme.toSpecΓ_SpecMap_ΓSpecIso_inv_comp_appTop]⟩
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

end AlgebraicGeometry
