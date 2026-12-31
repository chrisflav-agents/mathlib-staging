/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.WeilRestriction
public import MathlibStaging.AlgebraicGeometry.AlgClosed.AlbaneseGaloisLimit
public import MathlibStaging.AlgebraicGeometry.AlgClosed.BaseChange
public import MathlibStaging.AlgebraicGeometry.Group.AffineOpen
public import Mathlib.FieldTheory.IsSepClosed

/-!
# Base change of the Albanese variety along purely inseparable extensions

Let `X` be a proper geometrically integral scheme over a field `K` with an Albanese cocycle
`δ : X ⊗ X ⟶ A`. For a purely inseparable algebraic extension `Ω/K`, the base change `δ_Ω` is an
Albanese cocycle of `X_Ω` (`AlgebraicGeometry.IsAlbaneseCocycle.pullback_of_isPurelyInseparable`).

Nothing is descended along `Ω/K`. A cocycle `ε : X_Ω ⊗ X_Ω ⟶ B` to an abelian variety comes from a
cocycle `ε' : X_E ⊗ X_E ⟶ B'` over a finite subextension `E`
(`AlgebraicGeometry.Over.exists_isCocycle_of_isAlgebraic`). Its adjoint
`ε♯ : X ⊗ X ⟶ R_{E/K}(B')` is a cocycle into the Weil restriction, a commutative separated group
scheme of finite type over `K`, and it factors through the abelian subvariety `C` it generates
(`AlgebraicGeometry.Over.exists_comp_eq_of_isCocycle`). The Albanese property of `δ` over `K`
factors `C` through `A`, and the counit `R_{E/K}(B')_E ⟶ B'` gives the factorisation of `ε'` through
`δ_E`, hence of `ε` through `δ_Ω`.

## Main results

* `AlgebraicGeometry.Over.exists_comp_eq_of_isCocycle`: a cocycle on a proper geometrically
  integral `X` with values in a commutative separated group scheme of finite type factors through
  an abelian subvariety.
* `AlgebraicGeometry.IsAlbaneseCocycle.exists_comp_eq_of_isPurelyInseparable`: over a finite
  purely inseparable extension `E/K`, cocycles on `X_E` factor through `δ_E`.
* `AlgebraicGeometry.IsAlbaneseCocycle.pullback_of_isPurelyInseparable`: **base change of the
  Albanese variety along purely inseparable algebraic extensions**.
* `AlgebraicGeometry.IsAlbaneseCocycle.pullback_of_normal_of_iso_proj`: for `X ≅ Proj S` over any
  field `K` and every normal `Ω/K`, for example an algebraic closure, `δ_Ω` is an Albanese
  cocycle of `X_Ω`.
* `AlgebraicGeometry.IsAlbaneseCocycle.isAlbaneseHom_pullback_of_normal_of_iso_proj`,
  `AlgebraicGeometry.IsAlbaneseCocycle.isAlbaneseTorsor_pullback_of_normal_of_iso_proj`: the same
  for the Albanese morphism (with a rational point) and the Albanese torsor;
  `AlgebraicGeometry.IsAlbaneseCocycle.isAlbaneseTorsor_pullback_of_isAlgClosure_of_iso_proj`:
  over an algebraic closure the Albanese torsor is moreover trivial.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
  Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry

namespace Over

variable {K : Type u} [Field K]

/-- **Cocycles into group schemes factor through abelian subvarieties.** Let `X` be proper and
geometrically integral over a field `K`, and `ε : X ⊗ X ⟶ G` a cocycle with values in a
commutative separated group scheme `G` of finite type. Then `ε` factors through a closed
immersion `C ⟶ G` from an abelian variety, which is a homomorphism. -/
theorem exists_comp_eq_of_isCocycle {X G : Over (Spec (.of K))} [GeometricallyIntegral X.hom]
    [IsProper X.hom] [GrpObj G] [IsCommMonObj G] [IsSeparated G.hom] [LocallyOfFiniteType G.hom]
    [QuasiCompact G.hom] (ε : X ⊗ X ⟶ G) (hε : IsCocycle ε) :
    ∃ (C : Over (Spec (.of K))) (_ : GrpObj C) (i : C ⟶ G) (ε₀ : X ⊗ X ⟶ C),
      IsAbelianVariety C ∧ IsMonHom i ∧ Mono i ∧ ε₀ ≫ i = ε := by
  have : UniversallyClosed (X ⊗ X).hom :=
    inferInstanceAs (UniversallyClosed (pullback.fst X.hom X.hom ≫ X.hom))
  have : QuasiCompact (X ⊗ X).hom :=
    inferInstanceAs (QuasiCompact (pullback.fst X.hom X.hom ≫ X.hom))
  have hab := generated.isAbelianVariety_of_universallyClosed ε
  let d : (X ⊗ X) ⊗ (X ⊗ X) ⟶ generated ε := imageLift _ (diffHom ε)
    (IsClosedImmersion.ker_le_ker_of_range_subset _ _ (range_diffHom_subset ε))
  have hd : d ≫ generatedι ε = diffHom ε := imageLift_imageι _ _ _
  have : Mono (generatedι ε) := ⟨fun a b h ↦ Over.OverMorphism.ext
    ((cancel_mono (generatedι ε).left).mp (by rw [← Over.comp_left, h, Over.comp_left]))⟩
  refine ⟨generated ε, inferInstance, generatedι ε,
    lift (𝟙 _) (snd X X ≫ lift (𝟙 X) (𝟙 X)) ≫ d, hab, inferInstance, inferInstance, ?_⟩
  rw [Category.assoc, hd, diffHom, comp_mul, lift_fst_assoc, Category.id_comp, GrpObj.comp_inv,
    lift_snd_assoc, Category.assoc, hε.lift_self, comp_one, inv_one, _root_.mul_one]

end Over

namespace WeilRestriction

variable {K L : Type u} [CommRing K] [CommRing L] [Algebra K L] {Y : Over (Spec (.of L))}
  {R : Scheme.{u}} (h : (functor K Y).RepresentableBy R) [GrpObj Y]

/-- The Weil restriction of a commutative group scheme is commutative. -/
lemma isCommMonObj_obj [IsCommMonObj Y] : IsCommMonObj (obj h) := by
  refine (isCommMonObj_iff_isMulCommutative _).mpr fun T ↦ ⟨⟨fun a b ↦ ?_⟩⟩
  refine (representableBy h).homEquiv.injective ?_
  have e (c : T ⟶ obj h) :
      (representableBy h).homEquiv c = (Over.pullback (specMap K L)).map c ≫ counit h := rfl
  rw [e, e, pullback_map_mul_comp_counit, pullback_map_mul_comp_counit, mul_comm]

end WeilRestriction

variable {K : Type u} [Field K] {X : Over (Spec (.of K))}

/-- **Cocycles over a finite purely inseparable extension factor through the Albanese cocycle.**
Let `E/K` be a finite purely inseparable extension, `X` proper and geometrically integral over
`K` with an Albanese cocycle `δ`, and `ε' : X_E ⊗ X_E ⟶ B'` a cocycle to an abelian variety over
`E`. Then `ε' = δ_E ≫ φ` for a homomorphism `φ`. The proof goes through the Weil restriction
`R_{E/K}(B')`. -/
theorem IsAlbaneseCocycle.exists_comp_eq_of_isPurelyInseparable {E : Type u} [Field E]
    [Algebra K E] [FiniteDimensional K E] [IsPurelyInseparable K E] [GeometricallyIntegral X.hom]
    [IsProper X.hom] {A : Over (Spec (.of K))} [GrpObj A] {δ : X ⊗ X ⟶ A}
    (hδ : IsAlbaneseCocycle δ) (B' : Over (Spec (.of E))) [GrpObj B'] [IsAbelianVariety B']
    (ε' : (Over.pullback (WeilRestriction.specMap K E)).obj X ⊗
      (Over.pullback (WeilRestriction.specMap K E)).obj X ⟶ B') (hε' : Over.IsCocycle ε') :
    ∃ φ : (Over.pullback (WeilRestriction.specMap K E)).obj A ⟶ B', IsMonHom φ ∧
      (Functor.LaxMonoidal.μ (Over.pullback (WeilRestriction.specMap K E)) X X ≫
        (Over.pullback (WeilRestriction.specMap K E)).map δ) ≫ φ = ε' := by
  let P := Over.pullback (WeilRestriction.specMap K E)
  have := hδ.isAbelianVariety
  have : GrpObj (Over.mk B'.hom) := ‹GrpObj B'›
  have : Smooth B'.hom := smooth_of_grpObj B'.hom
  have hY : ∀ S : Set B'.left, S.Finite → ∃ U : B'.left.Opens, IsAffineOpen U ∧ S ⊆ U :=
    fun S hS ↦ Over.exists_isAffineOpen_subset hS
  have := QuasiCompact.compactSpace_of_compactSpace B'.hom
  let e := WeilRestriction.representableByGlued K B' hY
  let R := WeilRestriction.obj e
  have := WeilRestriction.isCommMonObj_obj e
  have := WeilRestriction.isSeparated_obj (K := K) hY
  have := WeilRestriction.locallyOfFiniteType_obj (K := K) hY
  have := WeilRestriction.quasiCompact_obj (K := K) hY
  have he {T : Over (Spec (.of K))} (c : T ⟶ R) : (WeilRestriction.representableBy e).homEquiv c =
      P.map c ≫ WeilRestriction.counit e := rfl
  -- The adjoint of `ε'` is a cocycle.
  let εs : X ⊗ X ⟶ R := (WeilRestriction.representableBy e).homEquiv.symm
    (Functor.OplaxMonoidal.δ P X X ≫ ε')
  have hεs : P.map εs ≫ WeilRestriction.counit e = Functor.OplaxMonoidal.δ P X X ≫ ε' := by
    rw [← he, Equiv.apply_symm_apply]
  have hεs' : Over.IsCocycle εs := fun T x y z ↦ by
    refine (WeilRestriction.representableBy e).homEquiv.injective ?_
    rw [he, he, WeilRestriction.pullback_map_mul_comp_counit, Functor.map_comp,
      Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, Category.assoc, hεs,
      lift_δ_assoc, lift_δ_assoc, lift_δ_assoc]
    exact hε' _ _ _
  -- It factors through an abelian subvariety `C` of the Weil restriction.
  obtain ⟨C, _, i, ε₀, hC, hi, _, hε₀⟩ := Over.exists_comp_eq_of_isCocycle εs hεs'
  have hε₀' : Over.IsCocycle ε₀ := fun T x y z ↦ by
    rw [← cancel_mono i, MonObj.mul_comp, Category.assoc, Category.assoc, Category.assoc, hε₀]
    exact hεs' x y z
  obtain ⟨χ, ⟨hχ, hδχ⟩, -⟩ := hδ.existsUnique C ε₀ hε₀'
  -- The factorisation over `E`, through the counit.
  have := IsAbelianVariety.pullback A (WeilRestriction.specMap K E)
  let φ : P.obj A ⟶ B' := P.map χ ≫ P.map i ≫ WeilRestriction.counit e
  have hφ : (Functor.LaxMonoidal.μ P X X ≫ P.map δ) ≫ φ = ε' := by
    simp only [φ, Category.assoc, ← Functor.map_comp_assoc, reassoc_of% hδχ, hε₀]
    rw [hεs, Functor.Monoidal.μ_δ_assoc]
  refine ⟨φ, IsAbelianVariety.isMonHom_of_one_comp_of_field φ ?_, hφ⟩
  have h1 : P.map η[R] ≫ WeilRestriction.counit e = toUnit _ ≫ η[B'] := by
    have := WeilRestriction.pullback_map_one_comp_counit e (T := 𝟙_ _)
    rwa [Hom.one_def, toUnit_unique (toUnit (𝟙_ _)) (𝟙 _), Category.id_comp, Hom.one_def] at this
  simp only [φ, ← Functor.map_comp_assoc, IsMonHom.one_hom_assoc]
  rw [Functor.obj.η_def, Category.assoc, h1, ← Category.assoc,
    toUnit_unique (_ ≫ toUnit _) (𝟙 _), Category.id_comp]

/-- **Base change of the Albanese variety along purely inseparable extensions.** Let `X` be proper
and geometrically integral over a field `K`, with an Albanese cocycle `δ : X ⊗ X ⟶ A`, and let
`Ω/K` be a purely inseparable algebraic extension (for example an algebraic closure of a separably
closed field). Then the base change `δ_Ω` is an Albanese cocycle of `X_Ω`. -/
theorem IsAlbaneseCocycle.pullback_of_isPurelyInseparable {Ω : Type u} [Field Ω] [Algebra K Ω]
    [IsPurelyInseparable K Ω] [GeometricallyIntegral X.hom] [IsProper X.hom]
    {A : Over (Spec (.of K))} [GrpObj A] {δ : X ⊗ X ⟶ A} (hδ : IsAlbaneseCocycle δ) :
    IsAlbaneseCocycle
      (Functor.LaxMonoidal.μ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))) X X ≫
        (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).map δ) := by
  have := hδ.isAbelianVariety
  -- `X` is quasi-separated, being of finite type over a field.
  refine ⟨inferInstance, hδ.isCocycle.pullback _, fun B _ _ ε hε ↦ ?_⟩
  obtain ⟨L, B', _, e, ε', hAV, he, hε', hc⟩ := Over.exists_isCocycle_of_isAlgebraic X B ε hε
  have := hAV
  have : IsPurelyInseparable K L.unop.val := IsPurelyInseparable.tower_bot K L.unop.val Ω
  obtain ⟨φL, hφL, hφLε⟩ := hδ.exists_comp_eq_of_isPurelyInseparable B' ε' hε'
  let 𝔅L := Over.pullback (IntermediateField.specToBase L.unop.val)
  let 𝔅Ω := Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))
  let Pₗ := Over.pullback (X := Spec (.of Ω)) ((FiniteIntermediateField.specCone K Ω).π.app L)
  let ξ := IntermediateField.specPullbackIso (FiniteIntermediateField.toIntermediateFieldHom K Ω) L
  have : IsMonHom (show 𝔅Ω.obj A ⟶ Pₗ.obj (𝔅L.obj A) from ξ.inv.app A) :=
    Functor.IsGrpObjInduced.isMonHom_app ξ.inv (Functor.isGrpObjInduced_grpObjObj 𝔅Ω A)
      ((Functor.isGrpObjInduced_grpObjObj 𝔅L A).comp Pₗ)
  let φ : 𝔅Ω.obj A ⟶ B := ξ.inv.app A ≫ Pₗ.map φL ≫ e.hom
  have hφ : IsMonHom φ := inferInstanceAs (IsMonHom
    ((show 𝔅Ω.obj A ⟶ Pₗ.obj (𝔅L.obj A) from ξ.inv.app A) ≫ Pₗ.map φL ≫ e.hom))
  -- The base change of `δ` is the base change of `δ_L`.
  have key : Functor.LaxMonoidal.μ 𝔅Ω X X ≫ 𝔅Ω.map δ ≫ ξ.inv.app A =
      (ξ.inv.app X ⊗ₘ ξ.inv.app X) ≫ Functor.LaxMonoidal.μ Pₗ _ _ ≫
        Pₗ.map (Functor.LaxMonoidal.μ 𝔅L X X ≫ 𝔅L.map δ) := by
    rw [← cancel_epi (ξ.hom.app X ⊗ₘ ξ.hom.app X), tensorHom_comp_tensorHom_assoc]
    simp only [Iso.hom_inv_id_app, id_tensorHom_id, Category.id_comp]
    rw [← NatTrans.IsMonoidal.tensor_assoc (τ := ξ.hom)]
    simp only [𝔅Ω, 𝔅L, Pₗ]
    rw [← NatTrans.naturality_assoc, Iso.hom_inv_id_app, Category.comp_id,
      Functor.LaxMonoidal.comp_μ]
    simp
  have hφLε' : (Functor.LaxMonoidal.μ 𝔅L X X ≫ 𝔅L.map δ) ≫ φL = ε' := hφLε
  have hφε : (Functor.LaxMonoidal.μ 𝔅Ω X X ≫ 𝔅Ω.map δ) ≫ φ = ε := by
    simp only [φ, Category.assoc]
    rw [reassoc_of% key, ← Functor.map_comp_assoc, hφLε', hc, tensorHom_comp_tensorHom_assoc]
    simp only [ξ, Iso.inv_hom_id_app, id_tensorHom_id, Category.id_comp]
  refine ⟨φ, ⟨hφ, hφε⟩, fun φ' ⟨_, hφ'⟩ ↦ ?_⟩
  -- Uniqueness: the base change of an Albanese cocycle is generating.
  exact (Over.isGenerating_μ_pullback_map _ hδ.isGenerating).hom_ext
    (IsTranslatedHom.of_isMonHom φ') (IsTranslatedHom.of_isMonHom φ) (hφ'.trans hφε.symm)

/-- An Albanese cocycle stays one after precomposition with an isomorphism of the source. -/
lemma IsAlbaneseCocycle.iso_comp {X' A : Over (Spec (.of K))} [GrpObj A] {δ : X ⊗ X ⟶ A}
    (hδ : IsAlbaneseCocycle δ) (e : X' ≅ X) : IsAlbaneseCocycle ((e.hom ⊗ₘ e.hom) ≫ δ) := by
  have hc {B : Over (Spec (.of K))} [GrpObj B] {Z Z' : Over (Spec (.of K))} (f : Z' ⟶ Z)
      {ε : Z ⊗ Z ⟶ B} (hε : Over.IsCocycle ε) : Over.IsCocycle ((f ⊗ₘ f) ≫ ε) :=
    fun _ x y z ↦ by
      simpa only [Category.assoc, CartesianMonoidalCategory.lift_map_assoc] using
        hε (x ≫ f) (y ≫ f) (z ≫ f)
  refine ⟨hδ.isAbelianVariety, hc e.hom hδ.isCocycle, fun B _ _ ε hε ↦ ?_⟩
  obtain ⟨φ, ⟨hφ, hδφ⟩, huniq⟩ := hδ.existsUnique B ((e.inv ⊗ₘ e.inv) ≫ ε) (hc e.inv hε)
  refine ⟨φ, ⟨hφ, ?_⟩, fun φ' ⟨hφ', h⟩ ↦ huniq φ' ⟨hφ', ?_⟩⟩
  · rw [Category.assoc, hδφ, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, id_tensorHom_id,
      Category.id_comp]
  · rw [← h, Category.assoc, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, id_tensorHom_id,
      Category.id_comp]

/-- **Base change of the Albanese variety to an algebraic closure, over any field.** Let `X` be
geometrically integral of finite type over a field `K`, isomorphic over `K` to `Proj S` for a
graded domain `S` of finite type over `K` generated in degree `1`, and let `Ω/K` be a normal
extension, for example an algebraic closure. Then the base change `δ_Ω` of an Albanese cocycle `δ`
of `X` is an Albanese cocycle of `X_Ω`: first to the separable closure `Kˢ` of `K` in `Ω` by
Galois descent (`AlgebraicGeometry.IsAlbaneseCocycle.pullback_of_iso_proj`), then along the purely
inseparable `Ω/Kˢ` (`AlgebraicGeometry.IsAlbaneseCocycle.pullback_of_isPurelyInseparable`). -/
theorem IsAlbaneseCocycle.pullback_of_normal_of_iso_proj {Ω : Type u} [Field Ω] [Algebra K Ω]
    [Normal K Ω] [GeometricallyIntegral X.hom] {S : Type u} [CommRing S] [Algebra K S]
    {𝒜 : ℕ → Submodule K S} [GradedAlgebra 𝒜] [IsDomain S] [Algebra.FiniteType K S]
    (h𝒜 : Algebra.adjoin K (𝒜 1 : Set S) = ⊤) (e : X ≅ Proj.over 𝒜) {A : Over (Spec (.of K))}
    [GrpObj A] {δ : X ⊗ X ⟶ A} (hδ : IsAlbaneseCocycle δ) :
    IsAlbaneseCocycle
      (Functor.LaxMonoidal.μ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))) X X ≫
        (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).map δ) := by
  let Ks := separableClosure K Ω
  let P₁ := Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ks)))
  let P₂ := Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap Ks Ω)))
  let P := Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))
  -- `X` is proper, being isomorphic to `Proj S`, and so is `X_{Kˢ}`.
  have := Over.isProper_of_iso_proj h𝒜 e
  have hδ₁ := hδ.pullback_of_iso_proj (Ω := Ks) h𝒜 e
  have : IsProper (P₁.obj X).hom := inferInstanceAs (IsProper (pullback.snd X.hom _))
  have : GeometricallyIntegral (P₁.obj X).hom :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd X.hom _))
  have hδ₂ := hδ₁.pullback_of_isPurelyInseparable (Ω := Ω)
  let ξ : P₁ ⋙ P₂ ≅ P := Over.pullbackCompIso _ _ _ (by rw [← Spec.map_comp]; rfl)
  have : IsMonHom (show P₂.obj (P₁.obj A) ⟶ P.obj A from ξ.hom.app A) :=
    Functor.IsGrpObjInduced.isMonHom_app ξ.hom
      ((Functor.isGrpObjInduced_grpObjObj P₁ A).comp P₂) (Functor.isGrpObjInduced_grpObjObj P A)
  have key : Functor.LaxMonoidal.μ P X X ≫ P.map δ ≫ ξ.inv.app A =
      (ξ.inv.app X ⊗ₘ ξ.inv.app X) ≫ Functor.LaxMonoidal.μ P₂ _ _ ≫
        P₂.map (Functor.LaxMonoidal.μ P₁ X X ≫ P₁.map δ) := by
    rw [← cancel_epi (ξ.hom.app X ⊗ₘ ξ.hom.app X), tensorHom_comp_tensorHom_assoc]
    simp only [Iso.hom_inv_id_app, id_tensorHom_id, Category.id_comp]
    rw [← NatTrans.IsMonoidal.tensor_assoc (τ := ξ.hom)]
    simp only [P, P₁, P₂]
    rw [← NatTrans.naturality_assoc, Iso.hom_inv_id_app, Category.comp_id,
      Functor.LaxMonoidal.comp_μ]
    simp
  let eA : P₂.obj (P₁.obj A) ≅ P.obj A := ξ.app A
  have : IsMonHom eA.hom := ‹IsMonHom (show P₂.obj (P₁.obj A) ⟶ P.obj A from _)›
  have := (hδ₂.comp_iso eA).iso_comp (ξ.app X).symm
  have h : Functor.LaxMonoidal.μ P X X ≫ P.map δ =
      ((ξ.app X).symm.hom ⊗ₘ (ξ.app X).symm.hom) ≫
        (Functor.LaxMonoidal.μ P₂ _ _ ≫ P₂.map (Functor.LaxMonoidal.μ P₁ X X ≫ P₁.map δ)) ≫
          eA.hom := by
    calc Functor.LaxMonoidal.μ P X X ≫ P.map δ =
        (Functor.LaxMonoidal.μ P X X ≫ P.map δ ≫ ξ.inv.app A) ≫ ξ.hom.app A := by
          rw [Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
      _ = _ := by rw [key]; simp [eA]
  rw [h]
  exact this

section baseChange

open Over

variable {Ω : Type u} [Field Ω] [Algebra K Ω] [GeometricallyIntegral X.hom] {S : Type u}
  [CommRing S] [Algebra K S] {𝒜 : ℕ → Submodule K S} [GradedAlgebra 𝒜] [IsDomain S]
  [Algebra.FiniteType K S] (h𝒜 : Algebra.adjoin K (𝒜 1 : Set S) = ⊤) (e : X ≅ Proj.over 𝒜)

/-- Base change from `K` to `Ω`. -/
local notation3 "𝔅Ω" => Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))

include h𝒜 e

/-- **Base change of the Albanese morphism to an algebraic closure, over any field.** Let `X` be
as in `AlgebraicGeometry.IsAlbaneseCocycle.pullback_of_normal_of_iso_proj`, with a `K`-point
`x₀`, and `Ω/K` a normal extension, for example an algebraic closure. Then the base change to `Ω`
of the Albanese morphism `x ↦ δ(x, x₀)` of `X` is the Albanese morphism of `X_Ω`. -/
theorem IsAlbaneseCocycle.isAlbaneseHom_pullback_of_normal_of_iso_proj [Normal K Ω]
    {A : Over (Spec (.of K))} [GrpObj A] {δ : X ⊗ X ⟶ A} (hδ : IsAlbaneseCocycle δ)
    (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) :
    IsAlbaneseHom ((𝔅Ω).map (lift (𝟙 X) (toUnit X ≫ x₀) ≫ δ)) :=
  have := Over.isProper_of_iso_proj h𝒜 e
  (hδ.pullback_of_normal_of_iso_proj h𝒜 e).isAlbaneseHom_pullback_map x₀

/-- **Base change of the Albanese torsor along normal extensions, over any field.** Let `X` be as
in `AlgebraicGeometry.IsAlbaneseCocycle.pullback_of_normal_of_iso_proj`, `Ω/K` a normal extension,
and `α : X ⟶ P` a morphism to a torsor under `A` whose differences form an Albanese cocycle. Then
`α_Ω : X_Ω ⟶ P_Ω` is an Albanese torsor of `X_Ω`. -/
theorem IsAlbaneseCocycle.isAlbaneseTorsor_pullback_of_normal_of_iso_proj [Normal K Ω]
    {A P : Over (Spec (.of K))} [GrpObj A] [ModObj A P] [IsTorsor A P] {α : X ⟶ P}
    (hα : IsAlbaneseCocycle (torsorDiffHom A α)) :
    IsAlbaneseTorsor ((𝔅Ω).obj A) ((𝔅Ω).map α) :=
  have := Over.isProper_of_iso_proj h𝒜 e
  (hα.pullback_of_normal_of_iso_proj h𝒜 e).isAlbaneseTorsor_pullback_map

/-- **The Albanese torsor becomes trivial over an algebraic closure, over any field.** Let `X` be
as in `AlgebraicGeometry.IsAlbaneseCocycle.pullback_of_normal_of_iso_proj`, `Ω` an algebraic
closure of `K`, and `α : X ⟶ P` a morphism to a torsor under `A` whose differences form an
Albanese cocycle. Then `α_Ω : X_Ω ⟶ P_Ω` is an Albanese torsor of `X_Ω`, and `P_Ω ≅ A_Ω` by an
isomorphism of torsors under `A_Ω` that turns `α_Ω` into an Albanese morphism of `X_Ω`. -/
theorem IsAlbaneseCocycle.isAlbaneseTorsor_pullback_of_isAlgClosure_of_iso_proj
    [IsAlgClosure K Ω] {A P : Over (Spec (.of K))} [GrpObj A] [ModObj A P] [IsTorsor A P]
    {α : X ⟶ P} (hα : IsAlbaneseCocycle (torsorDiffHom A α)) :
    IsAlbaneseTorsor ((𝔅Ω).obj A) ((𝔅Ω).map α) ∧
      ∃ i : (𝔅Ω).obj P ≅ (𝔅Ω).obj A,
        (letI := ModObj.regular ((𝔅Ω).obj A)
         haveI := IsTorsor.regular ((𝔅Ω).obj A)
         IsEquivariant (𝟙 ((𝔅Ω).obj A)) i.hom) ∧
        IsAlbaneseHom ((𝔅Ω).map α ≫ i.hom) := by
  have := Over.isProper_of_iso_proj h𝒜 e
  have := IsAlgClosure.isAlgClosed (R := K) (K := Ω)
  have hΩ := hα.pullback_of_normal_of_iso_proj (Ω := Ω) h𝒜 e
  refine ⟨hΩ.isAlbaneseTorsor_pullback_map, ?_⟩
  rw [← torsorDiffHom_pullback_map] at hΩ
  have : GeometricallyIntegral ((𝔅Ω).obj X).hom :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd X.hom _))
  have : LocallyOfFiniteType ((𝔅Ω).obj X).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd X.hom _))
  have : QuasiCompact ((𝔅Ω).obj X).hom :=
    inferInstanceAs (QuasiCompact (pullback.snd X.hom _))
  obtain ⟨x₀⟩ := Over.nonempty_point ((𝔅Ω).obj X)
  exact ⟨torsorIsoOfPoint _ (x₀ ≫ (𝔅Ω).map α), isEquivariant_torsorIsoOfPoint _,
    hΩ.isAlbaneseHom_comp_torsorIsoOfPoint x₀⟩

end baseChange

end AlgebraicGeometry
