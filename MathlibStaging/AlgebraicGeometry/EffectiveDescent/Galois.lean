/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.EffectiveDescent.SemilinearAction
public import MathlibStaging.FieldTheory.Galois.Descent
public import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
public import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# Galois descent of schemes

Let `L/K` be a finite Galois extension with Galois group `G` (`IsGaloisGroup G K L`). A
*semilinear action* of `G` on a scheme `X` over `Spec L`
(`AlgebraicGeometry.Scheme.SemilinearAction`) is a family of morphisms `act g : X ⟶ X` over
`Spec g : Spec L ⟶ Spec L` with `act 1 = 𝟙` and `act (g * h) = act g ≫ act h`. For example, `G`
acts on the base change `Y ×[Spec K] Spec L` of a `K`-scheme `Y` through the second factor
(`AlgebraicGeometry.Scheme.SemilinearAction.baseChange`). Semilinear actions, stable affine opens
and the construction of stable affine covers are in
`MathlibStaging.AlgebraicGeometry.EffectiveDescent.SemilinearAction`.

## Main results

* `AlgebraicGeometry.Scheme.SemilinearAction.isPullback_toAffineDescent`: **Galois descent of
  affine schemes.** If `X` is affine, `G` acts on `Γ(X, ⊤)` by semilinear ring automorphisms and
  `X` is the base change of `Spec Γ(X, ⊤)^G` along `Spec L ⟶ Spec K`.
* `AlgebraicGeometry.Scheme.SemilinearAction.IsEquivariant.affineDescentMap`,
  `AlgebraicGeometry.Scheme.SemilinearAction.IsEquivariant.isPullback_affineDescentMap`:
  an equivariant morphism of affine schemes descends, and the square formed by it and its descent
  is a pullback square; equivariant open immersions descend to open immersions.
* `AlgebraicGeometry.Scheme.SemilinearAction.isPullback_toDescent`: **Galois descent of
  schemes.** Suppose that `X` is covered by stable affine opens
  (`AlgebraicGeometry.Scheme.SemilinearAction.HasStableAffineCover`; this holds as soon as every
  orbit, e.g. every finite set of points, lies in an affine open). The descents `Spec Γ(U, ⊤)^G`
  of the stable affine opens `U` form a locally directed diagram of open immersions; its colimit
  `ρ.descent K` is a `K`-scheme whose base change along `Spec L ⟶ Spec K` is `X`
  (`AlgebraicGeometry.Scheme.SemilinearAction.isoBaseChange`), and the action of `G` on `X` is
  the base change of the action on `Spec L`
  (`AlgebraicGeometry.Scheme.SemilinearAction.isEquivariant_isoBaseChange_hom`).
* `AlgebraicGeometry.Scheme.SemilinearAction.exists_openCover_eq_comp_act`: two morphisms
  `a b : Z ⟶ X` with the same composite to `ρ.descent K` differ, locally on `Z`, by the action
  (this is `X ×[ρ.descent K] X ≅ ∐_G X`, from `L ⊗[K] L ≅ (G → L)`). Hence `G`-invariant
  morphisms out of `X` factor through the fpqc covering `ρ.toDescent K`
  (`AlgebraicGeometry.Scheme.SemilinearAction.descDescent`).
* `AlgebraicGeometry.Scheme.SemilinearAction.equivariantHomEquiv`: **Galois descent of
  morphisms.** Equivariant morphisms `Y ⟶ X` correspond to morphisms
  `ρ'.descent K ⟶ ρ.descent K` over `Spec K`
  (`AlgebraicGeometry.Scheme.SemilinearAction.IsEquivariant.descentMap`, a pullback square by
  `AlgebraicGeometry.Scheme.SemilinearAction.IsEquivariant.isPullback_descentMap`).
* `AlgebraicGeometry.Scheme.SemilinearAction.IsEquivariant.isIso_descentMap`: the descent of an
  equivariant isomorphism is an isomorphism.
* `AlgebraicGeometry.Scheme.SemilinearAction.isIso_descentToBaseChange`: **uniqueness.** The
  descent of `Y ×[Spec K] Spec L`, with the action on the second factor, is `Y`. Hence two
  `K`-schemes with equivariantly isomorphic base changes are isomorphic over `Spec K`
  (`AlgebraicGeometry.Scheme.SemilinearAction.isoOfIsEquivariant`).
* `AlgebraicGeometry.Scheme.SemilinearAction.exists_isAffineOpen_subset_of_baseChange`: a finite
  set of points of `Y` whose preimage in `Y ×[Spec K] Spec L` lies in an affine open lies in an
  affine open of `Y`.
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
uses the cover of `Spec (G → L)` by copies of `Spec L`
(`AlgebraicGeometry.Scheme.specPiOpenCover`, which is mathlib's
`AlgebraicGeometry.sigmaOpenCover` transported along the isomorphism
`AlgebraicGeometry.sigmaSpec`, with the components written as `Spec` of the projections).

## TODO

* Package descent as an equivalence between `K`-schemes and `L`-schemes with a semilinear
  action satisfying `HasStableAffineCover`, and compare with mathlib's
  `CategoryTheory.Pseudofunctor.DescentData`.
* Descent of properties that mathlib does not yet know to satisfy fpqc descent, e.g. separated
  and proper morphisms, and of group object structures (via descent of morphisms).
-/

@[expose] public section

universe u

open CategoryTheory Limits TensorProduct

namespace AlgebraicGeometry

/-- A morphism `p : X ⟶ Spec R` is `X ⟶ Spec Γ(X, ⊤) ⟶ Spec R`, for the ring map
`R ≅ Γ(Spec R, ⊤) ⟶ Γ(X, ⊤)` induced by `p`. -/
lemma Scheme.toSpecΓ_SpecMap_ΓSpecIso_inv_comp_appTop {X : Scheme.{u}} {R : CommRingCat.{u}}
    (p : X ⟶ Spec R) : X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso R).inv ≫ p.appTop) = p := by
  rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality,
    Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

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

/-- A base change of `Spec L ⟶ Spec K` is surjective, flat and quasi-compact. -/
lemma surjective_flat_quasiCompact_of_isPullback {P Y : Scheme.{u}} {fst : P ⟶ Y}
    {snd : P ⟶ Spec (.of L)} {f : Y ⟶ Spec (.of K)}
    (h : IsPullback fst snd f (Spec.map (CommRingCat.ofHom (algebraMap K L)))) :
    (surjective ⊓ flat ⊓ quasiCompact) fst :=
  MorphismProperty.of_isPullback h.flip (surjective_flat_quasiCompact_SpecMap_algebraMap K)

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

lemma surjective_flat_quasiCompact_toAffineDescent :
    (surjective ⊓ flat ⊓ quasiCompact) (ρ.toAffineDescent K) :=
  surjective_flat_quasiCompact_of_isPullback K (ρ.isPullback_toAffineDescent K)

instance : Surjective (ρ.toAffineDescent K) :=
  (ρ.surjective_flat_quasiCompact_toAffineDescent K).1.1

instance : Flat (ρ.toAffineDescent K) := (ρ.surjective_flat_quasiCompact_toAffineDescent K).1.2

instance : QuasiCompact (ρ.toAffineDescent K) :=
  (ρ.surjective_flat_quasiCompact_toAffineDescent K).2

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
    (hf.comp hf').affineDescentMap K = hf'.affineDescentMap K ≫ hf.affineDescentMap K := by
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
  rw [hf.comp_over, affineDescentMap_affineDescentToSpec]
  exact ρ'.isPullback_toAffineDescent K

/-- **Descent of equivariant open immersions of affine schemes.** -/
instance [IsOpenImmersion f] : IsOpenImmersion (hf.affineDescentMap K) :=
  MorphismProperty.of_isPullback_of_descendsAlong (P := @IsOpenImmersion)
    (Q := surjective ⊓ flat ⊓ quasiCompact) (hf.isPullback_affineDescentMap K).flip
    (ρ.surjective_flat_quasiCompact_toAffineDescent K) inferInstance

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

namespace Scheme.SemilinearAction

variable {G : Type*} [Group G] (K : Type u) {L : Type u} [Field K] [Field L] [Algebra K L]
  [MulSemiringAction G L] [IsGaloisGroup G K L] [Finite G]
  {X : Scheme.{u}} {p : X ⟶ Spec (.of L)} (ρ : X.SemilinearAction G p)

/-- The diagram of the descents `Spec Γ(U, ⊤)^G` of the stable affine opens `U` of `X`.

This is an `abbrev`: the proofs below apply morphisms of the diagram to points, and
`Scheme.Hom.comp_apply` only rewrites if `(ρ.descentFunctor K).obj U` unfolds reducibly to
`Spec Γ(U, ⊤)^G`. -/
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
    obtain ⟨T, huT, hTU, hTV⟩ := ρ.exists_stableAffineOpens_le_inf U V (x := u.val)
      ⟨u.property, by rw [← show v.val = u.val from hvu]; exact v.property⟩
    let w : T.val.toScheme := ⟨u.val, huT⟩
    have hwU : X.homOfLE (show T.val ≤ U.val from hTU) w = u :=
      U.val.ι.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, X.homOfLE_ι]; rfl)
    have hwV : X.homOfLE (show T.val ≤ V.val from hTV) w = v :=
      V.val.ι.isOpenEmbedding.injective (by
        rw [← Scheme.Hom.comp_apply, X.homOfLE_ι, hvu]; rfl)
    refine ⟨T, homOfLE hTU, homOfLE hTV, (ρ.restrict T.isStable).toAffineDescent K w, ?_, ?_⟩
    · have := congr($((ρ.isPullback_descentFunctor_map K (homOfLE hTU)).w) w)
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hwU] at this
      exact this
    · have := congr($((ρ.isPullback_descentFunctor_map K (homOfLE hTV)).w) w)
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

variable [ρ.HasStableAffineCover]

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

omit [ρ.HasStableAffineCover] in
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

omit [ρ.HasStableAffineCover] in
@[reassoc (attr := simp)]
lemma pullbackIso_hom_snd (U : ρ.StableAffineOpens) :
    (ρ.pullbackIso K U).hom ≫ pullback.snd _ _ = (ρ.restrict U.isStable).toAffineDescent K :=
  have : IsAffine U.val := U.isAffineOpen
  IsPullback.isoIsPullback_hom_fst _ _ _ _

omit [ρ.HasStableAffineCover] in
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

omit [ρ.HasStableAffineCover] in
lemma pullbackCover_trans_fst {U V : ρ.StableAffineOpens} (h : U ⟶ V) :
    Scheme.Cover.trans (ρ.pullbackCover K) h ≫
        pullback.fst (pullback.fst (ρ.descentToSpec K)
          (Spec.map (CommRingCat.ofHom (algebraMap K L)))) (ρ.descentι K V) =
      pullback.fst _ (ρ.descentι K U) :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)

omit [ρ.HasStableAffineCover] in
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
affine opens (no separatedness is needed). Then `X` is the base change of `ρ.descent K` along
`Spec L ⟶ Spec K`, and the action of `g` on `X` is the base change of `Spec g`
(`AlgebraicGeometry.Scheme.SemilinearAction.act_toDescent`). -/
theorem isPullback_toDescent :
    IsPullback (ρ.toDescent K) p (ρ.descentToSpec K)
      (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
  IsPullback.of_iso_pullback ⟨ρ.toDescent_descentToSpec K⟩
    (asIso (pullback.lift (ρ.toDescent K) p (ρ.toDescent_descentToSpec K)))
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

/-- The isomorphism `X ≅ ρ.descent K ×[Spec K] Spec L`. -/
noncomputable def isoBaseChange :
    X ≅ pullback (ρ.descentToSpec K) (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
  asIso (pullback.lift (ρ.toDescent K) p (ρ.toDescent_descentToSpec K))

@[simp]
lemma isoBaseChange_hom :
    (ρ.isoBaseChange K).hom = pullback.lift (ρ.toDescent K) p (ρ.toDescent_descentToSpec K) :=
  rfl

/-- **The action is the base change of the action on `Spec L`.** The isomorphism
`X ≅ ρ.descent K ×[Spec K] Spec L` is equivariant for the action of `G` on the second factor. -/
theorem isEquivariant_isoBaseChange_hom :
    (baseChange G (ρ.descentToSpec K)).IsEquivariant ρ (ρ.isoBaseChange K).hom where
  comp_over := pullback.lift_snd _ _ _
  act_comp g := by
    apply pullback.hom_ext <;> simp [ρ.act_comp]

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

/-- The open cover of `Spec (Π i, R i)` by the `Spec (R i)`, for a finite product. Up to the
isomorphism `AlgebraicGeometry.sigmaSpec`, this is `AlgebraicGeometry.sigmaOpenCover`; here the
components are the `Spec` of the projections `Π i, R i → R i`, as needed for pullbacks. -/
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

lemma surjective_flat_quasiCompact_toDescent :
    (surjective ⊓ flat ⊓ quasiCompact) (ρ.toDescent K) :=
  surjective_flat_quasiCompact_of_isPullback K (ρ.isPullback_toDescent K)

instance : Surjective (ρ.toDescent K) := (ρ.surjective_flat_quasiCompact_toDescent K).1.1

instance : Flat (ρ.toDescent K) := (ρ.surjective_flat_quasiCompact_toDescent K).1.2

instance : QuasiCompact (ρ.toDescent K) := (ρ.surjective_flat_quasiCompact_toDescent K).2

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
    toDescent_descentToSpec, reassoc_of% hf.comp_over]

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
  rw [hf.comp_over, descentMap_descentToSpec]
  exact ρ'.isPullback_toDescent K

/-- The descent of an equivariant isomorphism is an isomorphism. -/
lemma isIso_descentMap [IsIso f] : IsIso (hf.descentMap K) :=
  ⟨hf.inv.descentMap K,
    by rw [← cancel_epi (ρ'.toDescent K), hf.toDescent_descentMap_assoc K,
      hf.inv.toDescent_descentMap K, IsIso.hom_inv_id_assoc, Category.comp_id],
    by rw [← cancel_epi (ρ.toDescent K), hf.inv.toDescent_descentMap_assoc K,
      hf.toDescent_descentMap K, IsIso.inv_hom_id_assoc, Category.comp_id]⟩

/-- Equivariantly isomorphic schemes have isomorphic descents. -/
noncomputable def descentIso {e : Y ≅ X} (he : ρ.IsEquivariant ρ' e.hom) :
    ρ'.descent K ≅ ρ.descent K :=
  have := he.isIso_descentMap K
  asIso (he.descentMap K)

@[simp]
lemma descentIso_hom {e : Y ≅ X} (he : ρ.IsEquivariant ρ' e.hom) :
    (he.descentIso K).hom = he.descentMap K :=
  rfl

lemma descentMap_id :
    (Scheme.SemilinearAction.isEquivariant_id ρ).descentMap K = 𝟙 _ :=
  ((Scheme.SemilinearAction.isEquivariant_id ρ).eq_descentMap K (by simp)).symm

lemma descentMap_comp {Z : Scheme.{u}} {p'' : Z ⟶ Spec (.of L)}
    {ρ'' : Z.SemilinearAction G p''} [ρ''.HasStableAffineCover] {f' : Z ⟶ Y}
    (hf' : ρ'.IsEquivariant ρ'' f') :
    (hf.comp hf').descentMap K = hf'.descentMap K ≫ hf.descentMap K :=
  ((hf.comp hf').eq_descentMap K (by simp)).symm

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
lemma baseChangeMap_comp_over (f₀ : ρ'.descent K ⟶ ρ.descent K)
    (hf₀ : f₀ ≫ ρ.descentToSpec K = ρ'.descentToSpec K) :
    ρ.baseChangeMap K ρ' f₀ hf₀ ≫ p = p' :=
  IsPullback.lift_snd _ _ _ _

lemma isEquivariant_baseChangeMap (f₀ : ρ'.descent K ⟶ ρ.descent K)
    (hf₀ : f₀ ≫ ρ.descentToSpec K = ρ'.descentToSpec K) :
    ρ.IsEquivariant ρ' (ρ.baseChangeMap K ρ' f₀ hf₀) where
  comp_over := ρ.baseChangeMap_comp_over K ρ' f₀ hf₀
  act_comp g := by
    apply (ρ.isPullback_toDescent K).hom_ext
    · simp
    · rw [Category.assoc, Category.assoc, ρ.act_comp, baseChangeMap_comp_over_assoc,
        baseChangeMap_comp_over, ρ'.act_comp]

/-- **Galois descent of morphisms.** Equivariant morphisms `Y ⟶ X` are in bijection with
morphisms `ρ'.descent K ⟶ ρ.descent K` over `Spec K`. -/
@[simps]
noncomputable def equivariantHomEquiv :
    {f : Y ⟶ X // ρ.IsEquivariant ρ' f} ≃
      {f₀ : ρ'.descent K ⟶ ρ.descent K // f₀ ≫ ρ.descentToSpec K = ρ'.descentToSpec K} where
  toFun f := ⟨f.property.descentMap K, f.property.descentMap_descentToSpec K⟩
  invFun f₀ := ⟨ρ.baseChangeMap K ρ' f₀.val f₀.property,
    ρ.isEquivariant_baseChangeMap K ρ' f₀.val f₀.property⟩
  left_inv f := Subtype.ext ((ρ.isPullback_toDescent K).hom_ext
    (by rw [baseChangeMap_toDescent, IsEquivariant.toDescent_descentMap])
    (by rw [baseChangeMap_comp_over, f.property.comp_over]))
  right_inv f₀ := Subtype.ext
    ((ρ.isEquivariant_baseChangeMap K ρ' f₀.val f₀.property).eq_descentMap K
      (ρ.baseChangeMap_toDescent K ρ' f₀.val f₀.property).symm).symm

section BaseChange

variable {G : Type u} [Group G] (K : Type u) {L : Type u} [Field K] [Field L] [Algebra K L]
  [MulSemiringAction G L] [IsGaloisGroup G K L] [Finite G]

variable {Y : Scheme.{u}} (f : Y ⟶ Spec (.of K))

variable (G) in
/-- The morphism from the descent of `Y ×[Spec K] Spec L` to `Y`. It is an isomorphism
(`AlgebraicGeometry.Scheme.SemilinearAction.isIso_descentToBaseChange`): descent is unique.
-/
noncomputable def descentToBaseChange : (baseChange G (L := L) f).descent K ⟶ Y :=
  (baseChange G (L := L) f).descDescent K (pullback.fst _ _) (baseChange_act_fst f)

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
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (P := MorphismProperty.isomorphisms Scheme) (Q := surjective ⊓ flat ⊓ quasiCompact) h
    (surjective_flat_quasiCompact_of_isPullback K (IsPullback.of_hasPullback _ _))
    (MorphismProperty.isomorphisms.infer_property _)

/-- **Forms.** Two `K`-schemes whose base changes to `L` are isomorphic, compatibly with the
actions of `G` on the second factors, are isomorphic over `Spec K`
(`AlgebraicGeometry.Scheme.SemilinearAction.isoOfIsEquivariant_hom_comp`). -/
noncomputable def isoOfIsEquivariant {Y' : Scheme.{u}} (f' : Y' ⟶ Spec (.of K))
    {e : pullback f' (Spec.map (CommRingCat.ofHom (algebraMap K L))) ≅
      pullback f (Spec.map (CommRingCat.ofHom (algebraMap K L)))}
    (he : (baseChange G f).IsEquivariant (baseChange G f') e.hom) : Y' ≅ Y :=
  (asIso (descentToBaseChange G K f')).symm ≪≫ he.descentIso K ≪≫
    asIso (descentToBaseChange G K f)

@[reassoc (attr := simp)]
lemma isoOfIsEquivariant_hom_comp {Y' : Scheme.{u}} (f' : Y' ⟶ Spec (.of K))
    {e : pullback f' (Spec.map (CommRingCat.ofHom (algebraMap K L))) ≅
      pullback f (Spec.map (CommRingCat.ofHom (algebraMap K L)))}
    (he : (baseChange G f).IsEquivariant (baseChange G f') e.hom) :
    (isoOfIsEquivariant K f f' he).hom ≫ f = f' := by
  simp [isoOfIsEquivariant]

/-- **Descent of affine opens through finite sets of points.** If the preimage of a finite set
`s` of points of `Y` in `Y ×[Spec K] Spec L` is finite and lies in an affine open, then `s` lies
in an affine open of `Y`, for `L/K` finite Galois: the preimage lies in a `Gal(L/K)`-stable
affine open `W` (by `AlgebraicGeometry.Scheme.SemilinearAction.exists_stableAffineOpens_subset_le`),
and the image of the descent `Spec Γ(W, ⊤)^Gal(L/K)` of `W` in `Y` is an affine open containing
`s`. -/
theorem exists_isAffineOpen_subset_of_baseChange [FiniteDimensional K L] [IsGalois K L]
    {s : Set Y}
    {V : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap K L)))).Opens} (hV : IsAffineOpen V)
    (hsV : pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap K L))) ⁻¹' s ⊆ V)
    (hs : (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap K L))) ⁻¹' s).Finite) :
    ∃ U : Y.Opens, IsAffineOpen U ∧ s ⊆ U := by
  let ρ := baseChange Gal(L/K) (L := L) f
  obtain ⟨W, hW, -⟩ := ρ.exists_stableAffineOpens_subset_le hV le_rfl hs fun σ x hx ↦ hsV (by
    simpa [Set.mem_preimage, ← Scheme.Hom.comp_apply, ρ, baseChange_act_fst] using hx)
  let φ := ρ.descentι K W ≫ descentToBaseChange Gal(L/K) K (L := L) f
  refine ⟨φ.opensRange, isAffineOpen_opensRange φ, fun y hy ↦ ?_⟩
  obtain ⟨x, rfl⟩ := (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap K L)))).surjective y
  have key : (ρ.restrict W.isStable).toAffineDescent K ≫ φ = W.val.ι ≫ pullback.fst _ _ := by
    rw [← Category.assoc, ← ι_toDescent, Category.assoc, toDescent_descentToBaseChange]
  exact ⟨(ρ.restrict W.isStable).toAffineDescent K ⟨x, hW hy⟩, congr($key ⟨x, hW hy⟩)⟩

end BaseChange

end Scheme.SemilinearAction

end AlgebraicGeometry
