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
  simp only [φ, Category.assoc, ← Functor.map_comp_assoc, IsMonHom.one_hom_assoc,
    IsMonHom.one_hom]
  rw [Functor.obj.η_def, Category.assoc, h1, ← Category.assoc,
    toUnit_unique (_ ≫ toUnit _) (𝟙 _), Category.id_comp]

/-- **Base change of the Albanese variety along purely inseparable extensions.** Let `X` be proper
and geometrically integral over a field `K`, with an Albanese cocycle `δ : X ⊗ X ⟶ A`, and let
`Ω/K` be a purely inseparable algebraic extension (for example an algebraic closure of a separably
closed field). Then the base change `δ_Ω` is an Albanese cocycle of `X_Ω`. -/
theorem IsAlbaneseCocycle.pullback_of_isPurelyInseparable {Ω : Type u} [Field Ω] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] [IsPurelyInseparable K Ω] [GeometricallyIntegral X.hom]
    [IsProper X.hom] {A : Over (Spec (.of K))} [GrpObj A] {δ : X ⊗ X ⟶ A}
    (hδ : IsAlbaneseCocycle δ) :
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

end AlgebraicGeometry
