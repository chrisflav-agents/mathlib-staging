/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.Normalization
public import MathlibStaging.AlgebraicGeometry.Geometrically.Integral
public import MathlibStaging.AlgebraicGeometry.ProjectiveSpectrum.RegularForms
public import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Normalization of projective varieties

In positive characteristic, Serre's criterion for the dimension bound of the Albanese variety
(Séminaire Chevalley 1958/59, exposé 10, Théorème 3) needs a normal variety. For a projective
variety `X` over a field `k` we replace `X` by its normalization `ν : X^ν ⟶ X`
(`AlgebraicGeometry.Over.normalization`, the normalization of `X` in its function field) and show
that `X^ν` satisfies all hypotheses of the dimension bound except Serre's theorem itself:

* `X^ν` is geometrically integral over `k`: it contains `Spec k(X)` as a scheme-theoretically
  dense subscheme, and `k(X) ⊗[k] L` is a localization of the domain `Γ(X, V) ⊗[k] L`;
* `ν` is integral, dominant and birational;
* `X^ν` is locally of finite type over `k`, and its regular differentials form a
  finite-dimensional space.

For the last two points we use *integral charts* (`AlgebraicGeometry.Scheme.Hom.IsIntegralChart`):
affine opens `U` with algebraically independent `w` in the function field `K`, such that `K` is
finite separable over `k(w)` and `Γ(X, U)` is integral over `k[w]`. Integral charts pull back along
integral birational morphisms, so the standard charts of a separable finite linear projection of
`X` to projective space give integral charts of `X^ν`. Since `K` is separable over `k(w)`, the
integral closure of the polynomial ring `k[w]` in `K` is a finite `k[w]`-module
(`IsIntegralClosure.finite`), so the sections over integral charts are of finite type over `k`. No
description of `X^ν` as `Proj` of a graded ring is needed.

## Main results

* `AlgebraicGeometry.GeometricallyIntegral.fromSpecStalk_genericPoint`: the spectrum of the
  function field of a geometrically integral scheme is geometrically integral.
* `AlgebraicGeometry.Scheme.Hom.IsIntegralChart.comap`: integral charts pull back along integral
  birational morphisms.
* `AlgebraicGeometry.Scheme.Hom.locallyOfFiniteType_of_isIntegralChart`: a scheme covered by
  integral charts is locally of finite type.
* `AlgebraicGeometry.Over.finiteDimensional_regularForms_normalization`: the regular differentials
  of the normalization form a finite-dimensional space if `X` has two integral charts over two
  standard charts of projective space.
* `AlgebraicGeometry.Proj.exists_isIntegralChart`: integral charts of `Proj S` over an infinite
  perfect field.
* `AlgebraicGeometry.Over.locallyOfFiniteType_normalization_of_iso_proj`: the normalization of a
  projective variety is of finite type.
* `AlgebraicGeometry.Over.exists_isAlbaneseHom_of_iso_proj_of_injective_normalization`: a
  projective variety over an algebraically closed field of any characteristic has an Albanese
  morphism, provided that isogeny-maximal generating morphisms from its normalization pull back
  invariant differentials injectively.
-/

@[expose] public section

open CategoryTheory Limits TensorProduct

/-- If `K` is the fraction field of a domain `A` over a field `k` and `A ⊗[k] L` is a domain,
then so is `K ⊗[k] L`: every element of `K ⊗[k] L` is `(a ⊗ 1)⁻¹ t` for some `t ∈ A ⊗[k] L`. -/
theorem isDomain_tensorProduct_of_isFractionRing {k A K L : Type*} [Field k] [CommRing A]
    [IsDomain A] [Field K] [Field L] [Algebra k A] [Algebra k K] [Algebra k L] [Algebra A K]
    [IsScalarTower k A K] [IsFractionRing A K] [IsDomain (A ⊗[k] L)] : IsDomain (K ⊗[k] L) := by
  let ι : A ⊗[k] L →ₐ[k] K ⊗[k] L :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A K) (AlgHom.id k L)
  have hι : Function.Injective ι :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := L)
      (IsScalarTower.toAlgHom k A K).toLinearMap (IsFractionRing.injective A K)
  have hunit (a : A) (ha : a ≠ 0) : IsUnit (algebraMap A K a ⊗ₜ[k] (1 : L)) :=
    (IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr ha)).map
      (Algebra.TensorProduct.includeLeft (R := k) (S := k) (B := L))
  have hden (z : K ⊗[k] L) : ∃ a : A, a ≠ 0 ∧ ∃ t, ι t = (algebraMap A K a ⊗ₜ[k] 1) * z := by
    induction z using TensorProduct.inductionOn with
    | tmul c l =>
      obtain ⟨⟨x, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors A) c
      refine ⟨s, nonZeroDivisors.ne_zero s.property, x ⊗ₜ l, ?_⟩
      simp only [ι, Algebra.TensorProduct.map_tmul, IsScalarTower.coe_toAlgHom', AlgHom.coe_id,
        id_eq, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [mul_comm, hs]
    | add z w hz hw =>
      obtain ⟨a, ha, t, ht⟩ := hz
      obtain ⟨b, hb, t', ht'⟩ := hw
      refine ⟨a * b, mul_ne_zero ha hb, (b ⊗ₜ 1) * t + (a ⊗ₜ 1) * t', ?_⟩
      simp only [map_add, map_mul, ht, ht', ι, Algebra.TensorProduct.map_tmul,
        IsScalarTower.coe_toAlgHom', AlgHom.coe_id, id_eq, map_mul]
      rw [show (algebraMap A K a * algebraMap A K b) ⊗ₜ[k] (1 : L) =
          (algebraMap A K a ⊗ₜ[k] 1) * (algebraMap A K b ⊗ₜ[k] 1) by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]]
      ring
  have : Nontrivial (K ⊗[k] L) := by
    refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
    exact zero_ne_one (hι (by rw [map_zero, map_one, h]))
  have : NoZeroDivisors (K ⊗[k] L) := by
    refine ⟨fun {z w} hzw ↦ ?_⟩
    obtain ⟨a, ha, t, ht⟩ := hden z
    obtain ⟨b, hb, t', ht'⟩ := hden w
    have : ι (t * t') = 0 := by
      rw [map_mul, ht, ht', mul_mul_mul_comm, hzw, mul_zero]
    rcases mul_eq_zero.mp (hι (this.trans (map_zero ι).symm)) with h | h
    · left
      rw [h, map_zero, eq_comm, (hunit a ha).mul_right_eq_zero] at ht
      exact ht
    · right
      rw [h, map_zero, eq_comm, (hunit b hb).mul_right_eq_zero] at ht'
      exact ht'
  exact NoZeroDivisors.to_isDomain _

namespace AlgebraicGeometry

universe u

variable {k : Type u} [Field k]

/-- If `Spec A` is geometrically integral over a field `k`, then `A ⊗[k] L` is a domain for every
field extension `L` of `k`. -/
lemma GeometricallyIntegral.isDomain_tensorProduct {A : Type u} [CommRing A] [Algebra k A]
    [GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap k A)))]
    (L : Type u) [Field L] [Algebra k L] : IsDomain (A ⊗[k] L) := by
  have : IsIntegral (pullback (Spec.map (CommRingCat.ofHom (algebraMap k A)))
      (Spec.map (CommRingCat.ofHom (algebraMap k L)))) :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)
  have : Nonempty (Spec (.of (A ⊗[k] L))) :=
    ⟨(pullbackSpecIso k A L).hom (Classical.arbitrary _)⟩
  have : IsIntegral (Spec (.of (A ⊗[k] L))) :=
    isIntegral_of_isOpenImmersion (pullbackSpecIso k A L).inv
  exact (affine_isIntegral_iff _).mp this

/-- If `A ⊗[k] L` is a domain for every field extension `L` of a field `k`, then `Spec A` is
geometrically integral over `k`. -/
lemma geometricallyIntegral_SpecMap_of_isDomain {A : Type u} [CommRing A] [Algebra k A]
    (h : ∀ (L : Type u) [Field L] [Algebra k L], IsDomain (A ⊗[k] L)) :
    GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap k A))) := by
  refine ⟨fun L _ y Z fst snd hZ ↦ ?_⟩
  obtain ⟨φ, rfl⟩ : ∃ φ, Spec.map φ = y := ⟨_, Spec.map_preimage y⟩
  let := φ.hom.toAlgebra
  have := h L
  have hZ' : IsPullback fst snd (Spec.map (CommRingCat.ofHom (algebraMap k A)))
      (Spec.map (CommRingCat.ofHom (algebraMap k L))) := hZ
  let e : Z ≅ Spec (.of (A ⊗[k] L)) := hZ'.isoPullback ≪≫ pullbackSpecIso k A L
  have : Nonempty Z := ⟨e.inv (Classical.arbitrary _)⟩
  exact isIntegral_of_isOpenImmersion e.hom

variable {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k))

/-- The structure morphism of the spectrum of the function field of `X` over `Spec k`. -/
lemma fromSpecStalk_genericPoint_comp :
    letI := p.functionFieldAlgebra
    X.fromSpecStalk (genericPoint X) ≫ p =
      Spec.map (CommRingCat.ofHom (algebraMap k X.functionField)) := by
  let := p.functionFieldAlgebra
  rw [← cancel_mono (Spec (.of k)).toSpecΓ, Category.assoc, Scheme.toSpecΓ_naturality,
    ← Category.assoc, Scheme.fromSpecStalk_toSpecΓ, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp,
    ← Spec.map_comp]
  congr 1
  ext x
  simp [RingHom.algebraMap_toAlgebra, Scheme.germToFunctionField]

/-- **The function field of a geometrically integral scheme is geometrically integral.** If `X`
is geometrically integral over `k`, then so is the spectrum of its function field: for every field
extension `L` of `k`, `k(X) ⊗[k] L` is a localization of the domain `Γ(X, V) ⊗[k] L`, for a
nonempty affine open `V`. -/
lemma GeometricallyIntegral.fromSpecStalk_genericPoint [GeometricallyIntegral p] :
    GeometricallyIntegral (X.fromSpecStalk (genericPoint X) ≫ p) := by
  let := p.functionFieldAlgebra
  rw [fromSpecStalk_genericPoint_comp]
  obtain ⟨-, ⟨V, hV, rfl⟩, hξV, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (genericPoint X)) isOpen_univ
  replace hV : IsAffineOpen V := hV
  have : Nonempty V := ⟨⟨_, hξV⟩⟩
  let := p.sectionsAlgebra V
  have := p.isScalarTower_sectionsAlgebra V
  have hV' : hV.fromSpec ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, V))) := by
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec p (isAffineOpen_top _) hV le_top,
      IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
    rfl
  have : Surjective (hV.fromSpec ≫ p) :=
    ⟨fun y ↦ ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  have : GeometricallyIntegral (hV.fromSpec ≫ p) :=
    GeometricallyIntegral.comp_of_isOpenImmersion p hV.fromSpec
  have : GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, V)))) :=
    hV' ▸ this
  have := functionField_isFractionRing_of_isAffineOpen X V hV
  refine geometricallyIntegral_SpecMap_of_isDomain fun L _ _ ↦ ?_
  have := GeometricallyIntegral.isDomain_tensorProduct (k := k) (A := Γ(X, V)) L
  exact isDomain_tensorProduct_of_isFractionRing (A := Γ(X, V))

/-- An *integral chart* of an integral scheme `X` over `k`: an affine open `U` containing the
generic point, with algebraically independent elements `w` of the function field `K` such that `K`
is finite and separable over `k(w)` and the sections over `U` are integral over `k[w]`. For a
projective variety, the standard charts of a separable finite linear projection to projective
space are integral charts. -/
structure Scheme.Hom.IsIntegralChart (U : X.Opens) {σ : Type*} (w : σ → X.functionField) :
    Prop where
  isAffineOpen : IsAffineOpen U
  genericPoint_mem : genericPoint X ∈ U
  algebraicIndependent : letI := p.functionFieldAlgebra; AlgebraicIndependent k w
  finiteDimensional : letI := p.functionFieldAlgebra
    FiniteDimensional (IntermediateField.adjoin k (Set.range w)) X.functionField
  isSeparable : letI := p.functionFieldAlgebra
    Algebra.IsSeparable (IntermediateField.adjoin k (Set.range w)) X.functionField
  isIntegral : letI := p.functionFieldAlgebra
    ∀ s, _root_.IsIntegral (Algebra.adjoin k (Set.range w))
      (X.presheaf.germ U _ genericPoint_mem s)

variable {p} in
/-- **Integral charts pull back along integral birational morphisms.** If `ν : Y ⟶ X` is integral,
dominant and induces an isomorphism of function fields (e.g. the normalization of `X`), then the
preimage of an integral chart of `X` is an integral chart of `Y`. -/
lemma Scheme.Hom.IsIntegralChart.comap {Y : Scheme.{u}} [IsIntegral Y] (ν : Y ⟶ X)
    [IsIntegralHom ν] [IsDominant ν] [IsIso ν.functionFieldMap] {U : X.Opens} {σ : Type*}
    {w : σ → X.functionField} (h : p.IsIntegralChart U w) :
    (ν ≫ p).IsIntegralChart (ν ⁻¹ᵁ U) (fun i ↦ ν.functionFieldMap (w i)) := by
  let := p.functionFieldAlgebra
  let := (ν ≫ p).functionFieldAlgebra
  let e : X.functionField ≃ₐ[k] Y.functionField :=
    AlgEquiv.ofCommutes (RingEquiv.ofBijective ν.functionFieldMap.hom
      (ConcreteCategory.bijective_of_isIso ν.functionFieldMap)) fun c ↦ by
      simp only [RingEquiv.ofBijective_apply, RingHom.algebraMap_toAlgebra]
      rw [← CommRingCat.comp_apply, Category.assoc, Category.assoc,
        Scheme.Hom.germToFunctionField_top_functionFieldMap, Scheme.Hom.comp_appTop,
        Category.assoc]
  have he (x : X.functionField) : e x = ν.functionFieldMap x := rfl
  have hξ : genericPoint Y ∈ ν ⁻¹ᵁ U := by
    rw [Scheme.Hom.mem_preimage, ν.genericPoint_eq_of_isDominant]
    exact h.genericPoint_mem
  set F := IntermediateField.adjoin k (Set.range w)
  set F' := IntermediateField.adjoin k (Set.range fun i ↦ ν.functionFieldMap (w i))
  have hF : F.map e.toAlgHom = F' := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  let e₁ : F ≃+* F' := ((IntermediateField.equivMap F e.toAlgHom).trans
    (IntermediateField.equivOfEq hF)).toRingEquiv
  have he₁ : (algebraMap F' Y.functionField).comp e₁.toRingHom =
      e.toRingEquiv.toRingHom.comp (algebraMap F X.functionField) := rfl
  have := h.finiteDimensional
  have := h.isSeparable
  refine ⟨h.isAffineOpen.preimage ν, hξ, ?_, Module.Finite.of_equiv_equiv e₁ e.toRingEquiv he₁,
    Algebra.IsSeparable.of_equiv_equiv e₁ e.toRingEquiv he₁, fun s ↦ ?_⟩
  · exact h.algebraicIndependent.map' (f := e.toAlgHom) e.injective
  -- `s` is integral over `Γ(X, U)`, whose germs are integral over `k[w]`
  set R := Algebra.adjoin k (Set.range fun i ↦ ν.functionFieldMap (w i))
  have : Nonempty U := ⟨⟨_, h.genericPoint_mem⟩⟩
  have : Nonempty (ν ⁻¹ᵁ U) := ⟨⟨_, hξ⟩⟩
  have hR (t : Γ(X, U)) :
      _root_.IsIntegral R (Y.presheaf.germ (ν ⁻¹ᵁ U) _ hξ (ν.app U t)) := by
    have h1 : Y.presheaf.germ (ν ⁻¹ᵁ U) _ hξ (ν.app U t) =
        e.toAlgHom (X.presheaf.germ U _ h.genericPoint_mem t) := by
      have := congrArg (fun φ ↦ φ.hom t)
        (Scheme.Hom.germToFunctionField_functionFieldMap ν (U := ν ⁻¹ᵁ U) (V := U) le_rfl)
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
      rw [Scheme.Hom.app_eq_appLE]
      exact this.symm
    rw [h1]
    exact IsIntegral.map_adjoin e.toAlgHom
      (by rintro _ ⟨i, rfl⟩; exact Algebra.subset_adjoin ⟨i, rfl⟩)
      (h.isIntegral t)
  obtain ⟨q, hq, hqs⟩ := ν.isIntegral_app U h.isAffineOpen s
  let ψ : Γ(X, U) →+* integralClosure R Y.functionField :=
    ((Y.presheaf.germ _ _ hξ).hom.comp (ν.app U).hom).codRestrict
      (integralClosure R Y.functionField) hR
  have h2 : _root_.IsIntegral (integralClosure R Y.functionField)
      (Y.presheaf.germ _ _ hξ s) := by
    refine ⟨q.map ψ, hq.map ψ, ?_⟩
    have : (algebraMap (integralClosure R Y.functionField) Y.functionField).comp ψ =
        (Y.presheaf.germ _ _ hξ).hom.comp (ν.app U).hom := rfl
    rw [Polynomial.eval₂_map, this, ← Polynomial.hom_eval₂, hqs, map_zero]
  exact isIntegral_trans _ h2

variable {p} in
/-- The images of the coordinates of an integral chart under an integral birational morphism are
again sections, if the coordinates are sections. -/
lemma Scheme.Hom.IsIntegralChart.comap_mem_range {Y : Scheme.{u}} [IsIntegral Y] (ν : Y ⟶ X)
    [IsIntegralHom ν] [IsDominant ν] [IsIso ν.functionFieldMap] {U : X.Opens} {σ : Type*}
    {w : σ → X.functionField} (h : p.IsIntegralChart U w)
    (hw : ∀ i, w i ∈ Set.range (X.presheaf.germ U _ h.genericPoint_mem)) (i : σ) :
    ν.functionFieldMap (w i) ∈
      Set.range (Y.presheaf.germ (ν ⁻¹ᵁ U) _ (h.comap ν).genericPoint_mem) := by
  obtain ⟨t, ht⟩ := hw i
  have : Nonempty U := ⟨⟨_, h.genericPoint_mem⟩⟩
  have : Nonempty (ν ⁻¹ᵁ U) := ⟨⟨_, (h.comap ν).genericPoint_mem⟩⟩
  refine ⟨ν.app U t, ?_⟩
  have := congrArg (fun φ ↦ φ.hom t)
    (Scheme.Hom.germToFunctionField_functionFieldMap ν (U := ν ⁻¹ᵁ U) (V := U) le_rfl)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
  rw [Scheme.Hom.app_eq_appLE, ← ht]
  exact this.symm

open scoped IntermediateField.algebraAdjoinAdjoin in
variable {p} in
/-- **Sections over integral charts are of finite type.** If the coordinates `w` of an integral
chart `U` are sections over `U`, then `Γ(X, U)` is a finitely generated `k`-algebra: it lies in the
integral closure of `k[w]` in `K`, which is a finite `k[w]`-module since `K` is finite separable
over `k(w)` (`IsIntegralClosure.finite`). -/
lemma Scheme.Hom.IsIntegralChart.finiteType {U : X.Opens} {σ : Type*} [Finite σ]
    {w : σ → X.functionField} (h : p.IsIntegralChart U w)
    (hw : ∀ i, w i ∈ Set.range (X.presheaf.germ U _ h.genericPoint_mem)) :
    letI := p.sectionsAlgebra U
    Algebra.FiniteType k Γ(X, U) := by
  let := p.sectionsAlgebra U
  let := p.functionFieldAlgebra
  have : Nonempty U := ⟨⟨_, h.genericPoint_mem⟩⟩
  have := p.isScalarTower_sectionsAlgebra U
  set R := Algebra.adjoin k (Set.range w)
  set F := IntermediateField.adjoin k (Set.range w)
  have := h.finiteDimensional
  have := h.isSeparable
  have : IsIntegrallyClosed R :=
    IsIntegrallyClosed.of_equiv h.algebraicIndependent.aevalEquiv.toRingEquiv
  have : IsNoetherianRing R :=
    isNoetherianRing_of_ringEquiv _ h.algebraicIndependent.aevalEquiv.toRingEquiv
  have : Module.Finite R (integralClosure R X.functionField) :=
    IsIntegralClosure.finite R F X.functionField (integralClosure R X.functionField)
  let ψ : Γ(X, U) →ₐ[k] X.functionField := IsScalarTower.toAlgHom k Γ(X, U) X.functionField
  have hψ : Function.Injective ψ := germ_injective_of_isIntegral X _ h.genericPoint_mem
  set S := ψ.range
  have hRS : R ≤ S := Algebra.adjoin_le <| by
    rintro _ ⟨i, rfl⟩
    obtain ⟨t, ht⟩ := hw i
    exact ⟨t, ht⟩
  -- `S` is a finitely generated `R`-module
  have hfg : (Submodule.span R (S : Set X.functionField)).FG := by
    refine Submodule.FG.of_le ((Module.Finite.iff_fg).mp inferInstance) (T :=
      Subalgebra.toSubmodule (integralClosure R X.functionField)) (Submodule.span_le.mpr ?_)
    rintro _ ⟨t, rfl⟩
    exact h.isIntegral t
  have hspan (x : X.functionField) (hx : x ∈ Submodule.span R (S : Set X.functionField)) :
      x ∈ S := by
    induction hx using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul r x _ hx => exact mul_mem (hRS r.property) hx
  obtain ⟨T, hT⟩ := hfg
  have hTS : (T : Set X.functionField) ⊆ S := fun t ht ↦ hspan _ (hT ▸ Submodule.subset_span ht)
  have hS : S = Algebra.adjoin k (Set.range w ∪ T) := by
    refine le_antisymm (fun x hxS ↦ ?_) (Algebra.adjoin_le (Set.union_subset
      ((Algebra.subset_adjoin).trans hRS) hTS))
    have hx' : x ∈ Submodule.span R (T : Set X.functionField) := hT ▸ Submodule.subset_span hxS
    clear hxS
    induction hx' using Submodule.span_induction with
    | mem x hx => exact Algebra.subset_adjoin (Or.inr hx)
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul r x _ hx =>
      exact mul_mem (Algebra.adjoin_mono Set.subset_union_left r.property) hx
  have : Algebra.FiniteType k S := by
    rw [← Subalgebra.fg_iff_finiteType, hS]
    exact Subalgebra.fg_def.mpr ⟨_, (Set.finite_range w).union T.finite_toSet, rfl⟩
  exact this.equiv (AlgEquiv.ofInjective ψ hψ).symm

/-- **Covers by integral charts give finite type.** If every point of `X` lies in an integral
chart whose coordinates are sections over it, then `X` is locally of finite type over `k`. -/
lemma Scheme.Hom.locallyOfFiniteType_of_isIntegralChart
    (h : ∀ x : X, ∃ (U : X.Opens) (σ : Type) (_ : Finite σ) (w : σ → X.functionField)
      (hU : p.IsIntegralChart U w), x ∈ U ∧
        ∀ i, w i ∈ Set.range (X.presheaf.germ U _ hU.genericPoint_mem)) :
    LocallyOfFiniteType p := by
  rw [HasRingHomProperty.iff_exists_appLE (P := @LocallyOfFiniteType)
    (RingHom.finiteType_stableUnderComposition.stableUnderCompositionWithLocalizationAway
      RingHom.finiteType_holdsForLocalizationAway).1]
  intro x
  obtain ⟨U, σ, _, w, hU, hx, hw⟩ := h x
  refine ⟨⟨⊤, isAffineOpen_top _⟩, ⟨U, hU.isAffineOpen⟩, hx, le_top, ?_⟩
  have hft := hU.finiteType hw
  let := p.sectionsAlgebra U
  have e : (p.appLE ⊤ U le_top).hom =
      (algebraMap k Γ(X, U)).comp (Scheme.ΓSpecIso (.of k)).hom.hom := by
    rw [RingHom.algebraMap_toAlgebra, ← CommRingCat.hom_comp, Iso.hom_inv_id_assoc]
    rfl
  rw [e]
  exact RingHom.FiniteType.comp (RingHom.finiteType_algebraMap.mpr hft)
    (.of_surjective _ (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.surjective)

/-- **Finiteness of regular differentials from two integral charts.** -/
theorem Over.finiteDimensional_regularForms_of_isIntegralChart (A : Over (Spec (.of k)))
    [IsIntegral A.left] {σ : Type*} [Finite σ] [DecidableEq σ] {u : σ → A.left.functionField}
    (i₀ : σ) {U₀ U₁ : A.left.Opens} (h₀ : A.hom.IsIntegralChart U₀ u)
    (h₁ : A.hom.IsIntegralChart U₁ (chartCoord u i₀)) :
    FiniteDimensional k (Over.regularForms A) :=
  Over.finiteDimensional_regularForms_of_charts A u i₀ h₀.isAffineOpen h₁.isAffineOpen
    h₀.genericPoint_mem h₁.genericPoint_mem h₀.algebraicIndependent h₀.finiteDimensional
    h₀.isSeparable h₀.isIntegral h₁.isIntegral

namespace Over

variable (X : Over (Spec (.of k))) [IsIntegral X.left]

/-- The normalization `X^ν` of an integral scheme `X` over `k`, as a scheme over `k`. -/
noncomputable def normalization : Over (Spec (.of k)) :=
  Over.mk (X.left.fromNormalization ≫ X.hom)

/-- The normalization morphism `X^ν ⟶ X` over `k`. -/
noncomputable def fromNormalization : (normalization X) ⟶ X :=
  Over.homMk X.left.fromNormalization rfl

instance : IsIntegral (normalization X).left :=
  inferInstanceAs (IsIntegral X.left.normalization)

instance : IsIntegralHom (fromNormalization X).left :=
  inferInstanceAs (IsIntegralHom X.left.fromNormalization)

instance : IsDominant (fromNormalization X).left :=
  inferInstanceAs (IsDominant X.left.fromNormalization)

instance : IsIso (fromNormalization X).left.functionFieldMap :=
  inferInstanceAs (IsIso X.left.fromNormalization.functionFieldMap)

instance [QuasiCompact X.hom] : QuasiCompact (normalization X).hom :=
  inferInstanceAs (QuasiCompact (X.left.fromNormalization ≫ X.hom))

/-- The normalization of a geometrically integral scheme over `k` is geometrically integral: it
contains the spectrum of the function field as a scheme-theoretically dense subscheme. -/
instance [GeometricallyIntegral X.hom] : GeometricallyIntegral (normalization X).hom := by
  have : IsSchemeTheoreticallyDominant
      (X.left.fromSpecStalk (genericPoint X.left)).toNormalization := .of_isDominant _
  have : GeometricallyIntegral ((X.left.fromSpecStalk (genericPoint X.left)).toNormalization ≫
      (normalization X).hom) := by
    have e : (normalization X).hom = X.left.fromNormalization ≫ X.hom := rfl
    rw [e, ← Category.assoc, Scheme.toNormalization_fromNormalization]
    exact GeometricallyIntegral.fromSpecStalk_genericPoint X.hom
  exact GeometricallyIntegral.of_isSchemeTheoreticallyDominant
    (X.left.fromSpecStalk (genericPoint X.left)).toNormalization (normalization X).hom

/-- **Finiteness of regular differentials of the normalization from two integral charts.** The
preimages in `X^ν` of two integral charts of `X` are integral charts of `X^ν`. -/
theorem finiteDimensional_regularForms_normalization {σ : Type*} [Finite σ] [DecidableEq σ]
    {u : σ → X.left.functionField} (i₀ : σ) {U₀ U₁ : X.left.Opens}
    (h₀ : X.hom.IsIntegralChart U₀ u) (h₁ : X.hom.IsIntegralChart U₁ (chartCoord u i₀)) :
    FiniteDimensional k (Over.regularForms (normalization X)) := by
  have h₀' := h₀.comap X.left.fromNormalization
  have h₁' := h₁.comap X.left.fromNormalization
  have hc : (fun i ↦ X.left.fromNormalization.functionFieldMap (chartCoord u i₀ i)) =
      chartCoord (fun i ↦ X.left.fromNormalization.functionFieldMap (u i)) i₀ := by
    ext i
    simp only [chartCoord, map_mul, map_inv₀]
    rw [Function.apply_update (fun _ ↦ X.left.fromNormalization.functionFieldMap), map_one]
  rw [hc] at h₁'
  exact finiteDimensional_regularForms_of_isIntegralChart (normalization X) i₀ h₀' h₁'

end Over

section Proj

variable {S : Type u} [CommRing S] [Algebra k S] {𝒜 : ℕ → Submodule k S} [GradedAlgebra 𝒜]

/-- A homogeneous polynomial of positive degree, evaluated at elements of an ideal, lies in the
ideal. -/
lemma _root_.MvPolynomial.IsHomogeneous.aeval_mem_ideal {σ R A : Type*} [CommRing R]
    [CommRing A] [Algebra R A] {Q : MvPolynomial σ R} {e : ℕ} (hQ : Q.IsHomogeneous e)
    (he : e ≠ 0) {y : σ → A} {I : Ideal A} (hy : ∀ i, y i ∈ I) : MvPolynomial.aeval y Q ∈ I := by
  classical
  have hQ' : Q ∈ Ideal.span (MvPolynomial.X '' Set.univ : Set (MvPolynomial σ R)) := by
    refine MvPolynomial.mem_ideal_span_X_image.mpr fun m hm ↦ ?_
    by_contra! h
    have hm0 : m = 0 := Finsupp.ext fun i ↦ h i trivial
    have := hQ (MvPolynomial.mem_support_iff.mp hm)
    rw [hm0] at this
    simp only [map_zero] at this
    exact he this.symm
  have := Ideal.mem_map_of_mem (MvPolynomial.aeval y : MvPolynomial σ R →ₐ[R] A).toRingHom hQ'
  rw [Ideal.map_span, ← Set.image_comp] at this
  refine Ideal.span_le.mpr ?_ this
  rintro _ ⟨i, -, rfl⟩
  simpa using hy i

/-- If a graded algebra generated in degree `1` is integral over `k[y]` for elements `y` of
degree `1`, the charts `D₊(yᵢ)` cover `Proj S`. -/
lemma Proj.iSup_basicOpen_eq_top_of_isIntegral {n m : ℕ} {x : Fin n → S}
    (hx : ∀ i, x i ∈ 𝒜 1) (hxtop : Algebra.adjoin k (Set.range x) = ⊤) {y : Fin m → S}
    (hy : ∀ i, y i ∈ 𝒜 1) (hint : Algebra.IsIntegral (Algebra.adjoin k (Set.range y)) S) :
    ⨆ i, Proj.basicOpen 𝒜 (y i) = ⊤ := by
  have htop : Algebra.adjoin (𝒜 0) (Set.range x) = ⊤ := by
    have : IsScalarTower k (𝒜 0) S :=
      IsScalarTower.of_algebraMap_eq (R := k) (S := 𝒜 0) (A := S) fun c ↦
        (SetLike.GradeZero.coe_algebraMap 𝒜 c).symm
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ Algebra.adjoin k (Set.range x) := hxtop ▸ Algebra.mem_top
    exact Algebra.adjoin_le (S := (Algebra.adjoin (𝒜 0) (Set.range x)).restrictScalars k)
      Algebra.subset_adjoin hz
  rw [eq_top_iff, ← Proj.iSup_basicOpen_eq_top' 𝒜 x (fun i ↦ ⟨1, hx i⟩) htop]
  refine iSup_le fun j q hq ↦ ?_
  by_contra hq'
  simp only [TopologicalSpace.Opens.mem_iSup, Proj.mem_basicOpen, not_exists,
    not_not] at hq'
  rw [Proj.mem_basicOpen] at hq
  obtain ⟨N, Q, hQ, heq⟩ :=
    GradedAlgebra.exists_aeval_isHomogeneous_eq_zero 𝒜 hy (hx j) (hint.isIntegral (x j))
  have hQq (l : ℕ) (hl : l ∈ Finset.range N) :
      MvPolynomial.aeval y (Q l) ∈ q.asHomogeneousIdeal.toIdeal := by
    refine (hQ l).aeval_mem_ideal ?_ hq'
    rw [one_mul]
    exact (Nat.sub_pos_of_lt (Finset.mem_range.mp hl)).ne'
  have : x j ^ N ∈ q.asHomogeneousIdeal.toIdeal := by
    rw [eq_neg_of_add_eq_zero_left heq]
    exact neg_mem (Ideal.sum_mem _ fun l hl ↦ Ideal.mul_mem_right _ _ (hQq l hl))
  exact hq (q.isPrime.mem_of_pow_mem N this)

variable [IsIntegral (Proj 𝒜)]

open HomogeneousLocalization in
/-- **Integral charts of projective varieties.** Let `S` be integral over `k[y₀, …, y_d]` for
algebraically independent `y` of degree `1`, with `k(X)` separable over `k(y / y₀)`. Then the chart
`D₊(y₀)` with coordinates `yᵢ₊₁ / y₀` is an integral chart of `Proj S`, and so is the second chart
`D₊(yᵢ₀₊₁)` with the coordinates `chartCoord u i₀`. -/
lemma Proj.isIntegralChart_basicOpen [IsDomain S] {n d : ℕ} {x : Fin n → S}
    (hx : ∀ i, x i ∈ 𝒜 1) (hxtop : Algebra.adjoin k (Set.range x) = ⊤) {y : Fin (d + 1) → S}
    (hy : ∀ i, y i ∈ 𝒜 1) (hind : AlgebraicIndependent k y)
    (hint : Algebra.IsIntegral (Algebra.adjoin k (Set.range y)) S)
    [Nonempty (basicOpen 𝒜 (y 0))]
    (hsep : letI := (Proj.toSpec 𝒜).functionFieldAlgebra
      ∀ j, IsSeparable (IntermediateField.adjoin k (Set.range fun l ↦ awayToFunctionField (y 0)
        (Away.mk 𝒜 (hy 0) 1 (y l) (Away.mk_mem_one_smul 𝒜 (hy l)))))
        (awayToFunctionField (y 0) (Away.mk 𝒜 (hy 0) 1 (x j) (Away.mk_mem_one_smul 𝒜 (hx j))))) :
    ∃ v : Fin d → Γ(Proj 𝒜, basicOpen 𝒜 (y 0)),
      (Proj.toSpec 𝒜).IsIntegralChart (basicOpen 𝒜 (y 0))
        (fun i ↦ (Proj 𝒜).germToFunctionField _ (v i)) ∧
      (∀ i, (Proj 𝒜).germToFunctionField _ (v i) ∈ Set.range ((Proj 𝒜).presheaf.germ _ _
        (((genericPoint_spec (Proj 𝒜)).mem_open_set_iff (basicOpen 𝒜 (y 0)).isOpen).mpr
          (by simpa using ‹Nonempty (basicOpen 𝒜 (y 0))›)))) ∧
      ∀ i₀, ∃ U₁ : (Proj 𝒜).Opens, (Proj.toSpec 𝒜).IsIntegralChart U₁
        (chartCoord (fun i ↦ (Proj 𝒜).germToFunctionField _ (v i)) i₀) := by
  let := (Proj.toSpec 𝒜).functionFieldAlgebra
  have hξ (U : (Proj 𝒜).Opens) [Nonempty U] : genericPoint (Proj 𝒜) ∈ U :=
    ((genericPoint_spec (Proj 𝒜)).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
  obtain ⟨v, h₁, h₂, h₃, h₄, h₅⟩ := exists_chartData_of_isIntegral hx hxtop hy hind hint
  refine ⟨v, ⟨isAffineOpen_basicOpen 𝒜 _ (hy 0) one_pos, hξ _, h₁, h₂, h₄ hsep, h₃⟩,
    fun i ↦ ⟨v i, rfl⟩, fun i₀ ↦ ?_⟩
  obtain ⟨U₁, hU₁, _, hint₁⟩ := h₅ i₀
  have := h₂
  have hc := adjoin_range_chartCoord (i₀ := i₀) h₁
  refine ⟨U₁, ⟨hU₁, hξ U₁, algebraicIndependent_chartCoord h₁, ?_, ?_, hint₁⟩⟩
  · rw [hc]; exact h₂
  · rw [hc]; exact h₄ hsep

open HomogeneousLocalization in
/-- **Integral charts of projective varieties over infinite perfect fields.** Let `S` be a graded
domain of finite type over an infinite perfect field `k`, generated in degree `1`. A separable
graded Noether normalization `k[y₀, …, y_d] ⊆ S` gives two integral charts `D₊(y₀)` and
`D₊(yᵢ₀₊₁)` of `Proj S` with coordinates `u` and `chartCoord u i₀`, and the integral charts
`D₊(yᵢ)` cover `Proj S`. -/
lemma Proj.exists_isIntegralChart [Infinite k] [PerfectField k] [IsDomain S]
    [Algebra.FiniteType k S] (h𝒜 : Algebra.adjoin k (𝒜 1 : Set S) = ⊤) :
    ∃ (d : ℕ) (U₀ : (Proj 𝒜).Opens) (u : Fin d → (Proj 𝒜).functionField),
      (Proj.toSpec 𝒜).IsIntegralChart U₀ u ∧
      (∀ i₀, ∃ U₁ : (Proj 𝒜).Opens, (Proj.toSpec 𝒜).IsIntegralChart U₁ (chartCoord u i₀)) ∧
      ∀ z : Proj 𝒜, ∃ (U : (Proj 𝒜).Opens) (σ : Type) (_ : Finite σ)
        (w : σ → (Proj 𝒜).functionField) (hU : (Proj.toSpec 𝒜).IsIntegralChart U w), z ∈ U ∧
          ∀ i, w i ∈ Set.range ((Proj 𝒜).presheaf.germ U _ hU.genericPoint_mem) := by
  classical
  obtain ⟨n, x, hx, hxtop⟩ := GradedAlgebra.exists_fin_adjoin_eq_top 𝒜 h𝒜
  obtain ⟨m, y, hy, hind, hint, hsep⟩ :=
    GradedAlgebra.exists_algebraicIndependent_forall_isIntegral_isSeparable 𝒜 n x hx
  have hint' : Algebra.IsIntegral (Algebra.adjoin k (Set.range y)) S := ⟨fun s ↦
    (Algebra.adjoin_le (S := (integralClosure (Algebra.adjoin k (Set.range y)) S).restrictScalars k)
      (Set.range_subset_iff.mpr hint))
      (hxtop ▸ Algebra.mem_top : s ∈ Algebra.adjoin k (Set.range x))⟩
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 :=
    ⟨m - 1, (Nat.succ_pred_eq_of_ne_zero (ne_zero_of_isIntegral hx hxtop hy hint')).symm⟩
  let := (Proj.toSpec 𝒜).functionFieldAlgebra
  -- the chart `D₊(y (τ 0))`, for a permutation `τ` of the coordinates
  have key (τ : Equiv.Perm (Fin (d + 1))) :
      ∃ (_ : Nonempty (basicOpen 𝒜 (y (τ 0)))) (v : Fin d → Γ(Proj 𝒜, basicOpen 𝒜 (y (τ 0)))),
        (Proj.toSpec 𝒜).IsIntegralChart (basicOpen 𝒜 (y (τ 0)))
          (fun i ↦ (Proj 𝒜).germToFunctionField _ (v i)) ∧
        (∀ i, (Proj 𝒜).germToFunctionField _ (v i) ∈ Set.range ((Proj 𝒜).presheaf.germ _ _
          (((genericPoint_spec (Proj 𝒜)).mem_open_set_iff (basicOpen 𝒜 (y (τ 0))).isOpen).mpr
            (by simpa using ‹Nonempty (basicOpen 𝒜 (y (τ 0)))›)))) ∧
        ∀ i₀, ∃ U₁ : (Proj 𝒜).Opens, (Proj.toSpec 𝒜).IsIntegralChart U₁
          (chartCoord (fun i ↦ (Proj 𝒜).germToFunctionField _ (v i)) i₀) := by
    set y' := y ∘ τ
    have hy' (j : Fin (d + 1)) : y' j ∈ 𝒜 1 := hy _
    have hind' : AlgebraicIndependent k y' := hind.comp τ τ.injective
    have hrange : Set.range y' = Set.range y := τ.surjective.range_comp y
    have hint'' : Algebra.IsIntegral (Algebra.adjoin k (Set.range y')) S := hrange ▸ hint'
    have : Nonempty (basicOpen 𝒜 (y' 0)) := nonempty_basicOpen (hy' 0) one_pos (hind'.ne_zero 0)
    let ψ : Away 𝒜 (y' 0) →ₐ[k] (Proj 𝒜).functionField :=
      { awayToFunctionField (y' 0) with
        commutes' := awayToFunctionField_algebraMap (hy' 0) one_pos }
    have hsep' := hsep (y' 0) (hy' 0) (hind'.ne_zero 0) _ ψ
      (awayToFunctionField_injective (hy' 0) one_pos)
    have heq : IntermediateField.adjoin k (Set.range fun l ↦ awayToFunctionField (y' 0)
        (Away.mk 𝒜 (hy' 0) 1 (y' l) (Away.mk_mem_one_smul 𝒜 (hy' l)))) =
        IntermediateField.adjoin k (Set.range fun l ↦
          ψ (Away.mk 𝒜 (hy' 0) 1 (y l) (Away.mk_mem_one_smul 𝒜 (hy l)))) := by
      congr 1
      exact τ.surjective.range_comp (fun l ↦
        ψ (Away.mk 𝒜 (hy' 0) 1 (y l) (Away.mk_mem_one_smul 𝒜 (hy l))))
    obtain ⟨v, hU, hw, h₁⟩ := isIntegralChart_basicOpen hx hxtop hy' hind' hint''
      (fun j ↦ heq ▸ hsep' j)
    exact ⟨this, v, hU, hw, h₁⟩
  obtain ⟨_, v, hU₀, -, h₁⟩ := key 1
  refine ⟨d, _, _, hU₀, h₁, fun z ↦ ?_⟩
  have hz : z ∈ ⨆ i, basicOpen 𝒜 (y i) := by
    rw [iSup_basicOpen_eq_top_of_isIntegral hx hxtop hy hint']; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hz
  obtain ⟨_, v', hU, hw, -⟩ := key (Equiv.swap 0 i)
  refine ⟨_, Fin d, inferInstance, _, hU, ?_, hw⟩
  rwa [Equiv.swap_apply_left]

end Proj

instance {X Y : Scheme.{u}} [IrreducibleSpace X] [IrreducibleSpace Y] (f : X ⟶ Y) [IsIso f] :
    IsIso f.functionFieldMap := by
  have : IsIso (Y.presheaf.stalkSpecializes
      (Inseparable.of_eq f.genericPoint_eq_of_isDominant).specializes) :=
    (Y.presheaf.stalkCongr (Inseparable.of_eq f.genericPoint_eq_of_isDominant).symm).isIso_hom
  rw [Scheme.Hom.functionFieldMap]
  infer_instance

/-- **The normalization of a projective variety is of finite type.** Let `X` be integral and
locally of finite type over an infinite perfect field `k`, isomorphic over `k` to `Proj S` for a
graded domain `S` of finite type over `k` generated in degree `1`. Then the normalization of `X` is
locally of finite type over `k`: it is covered by the preimages of the standard charts of a
separable finite linear projection, whose rings of sections are finite over polynomial rings
(`AlgebraicGeometry.Scheme.Hom.IsIntegralChart.finiteType`). -/
theorem Over.locallyOfFiniteType_normalization_of_iso_proj
    {S : Type u} [CommRing S] [Algebra k S] {𝒜 : ℕ → Submodule k S} [GradedAlgebra 𝒜]
    (X : Over (Spec (.of k))) [IsIntegral X.left] [Infinite k] [PerfectField k] [IsDomain S]
    [Algebra.FiniteType k S] (h𝒜 : Algebra.adjoin k (𝒜 1 : Set S) = ⊤) (e : X ≅ Proj.over 𝒜) :
    LocallyOfFiniteType (Over.normalization X).hom := by
  have : Nonempty (Proj.over 𝒜).left := ⟨e.hom.left (Classical.arbitrary X.left)⟩
  have : IsIso e.inv.left := ⟨e.hom.left, Over.left_comp_eq_id e.inv_hom_id,
    Over.left_comp_eq_id e.hom_inv_id⟩
  have : IsIntegral (Proj.over 𝒜).left := isIntegral_of_isOpenImmersion e.inv.left
  have : IsIntegral (Proj 𝒜) := this
  obtain ⟨d, U₀, u, -, -, hcov⟩ := Proj.exists_isIntegralChart h𝒜
  let f : X.left ⟶ Proj 𝒜 := e.hom.left
  have : IsIso f := ⟨e.inv.left, Over.left_comp_eq_id e.hom_inv_id,
    Over.left_comp_eq_id e.inv_hom_id⟩
  have hw : f ≫ Proj.toSpec 𝒜 = X.hom := Over.w e.hom
  refine Scheme.Hom.locallyOfFiniteType_of_isIntegralChart _ fun z ↦ ?_
  obtain ⟨U, σ, _, w, hU, hz, hw'⟩ := hcov (f (X.left.fromNormalization z))
  have hUX : X.hom.IsIntegralChart (f ⁻¹ᵁ U) (fun i ↦ f.functionFieldMap (w i)) :=
    hw ▸ hU.comap f
  refine ⟨X.left.fromNormalization ⁻¹ᵁ f ⁻¹ᵁ U, σ, inferInstance, _,
    hUX.comap X.left.fromNormalization, hz, fun i ↦ ?_⟩
  exact hUX.comap_mem_range X.left.fromNormalization (fun i ↦ hU.comap_mem_range f hw' i) i

/-- **Albanese morphisms of projective varieties via the normalization.** Let `k` be
algebraically closed of any characteristic and let `X` be geometrically integral of finite type
over `k`, isomorphic over `k` to `Proj S` for a graded domain `S` of finite type over `k` generated
in degree `1`. Then `X` has an Albanese morphism, provided that isogeny-maximal generating
morphisms `γ : X^ν ⟶ C` from the normalization of `X` pull back invariant differentials
injectively. The normalization is geometrically integral and of finite type, its regular
differentials form a finite-dimensional space (the preimages of the standard charts of a separable
finite linear projection are integral charts of `X^ν`), and `X^ν ⟶ X` is dominant, so every
abelian variety generated by `X` is generated by `X^ν`. Serre's Théorème 3 (Séminaire Chevalley
1958/59, exposé 10) gives the injectivity for the normal scheme `X^ν`; it is not formalized. -/
theorem Over.exists_isAlbaneseHom_of_iso_proj_of_injective_normalization
    {S : Type u} [CommRing S] [Algebra k S] {𝒜 : ℕ → Submodule k S} [GradedAlgebra 𝒜]
    (X : Over (Spec (.of k))) [GeometricallyIntegral X.hom] [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsAlgClosed k] [IsDomain S] [Algebra.FiniteType k S]
    (h𝒜 : Algebra.adjoin k (𝒜 1 : Set S) = ⊤) (e : X ≅ Proj.over 𝒜)
    [LocallyOfFiniteType (Over.normalization X).hom]
    (hinj : ∀ (C : Over (Spec (.of k))) [GrpObj C] [IsAbelianVariety C]
      (γ : Over.normalization X ⟶ C), Over.IsIsogenyMaximal γ →
        Function.Injective
          (InvariantDifferential.pullbackAt γ (genericPoint (Over.normalization X).left))) :
    ∃ (A : Over (Spec (.of k))) (_ : GrpObj A) (α : X ⟶ A), IsAlbaneseHom α := by
  have : IsIntegral X.left := inferInstance
  have : Nonempty (Proj.over 𝒜).left := ⟨e.hom.left (Classical.arbitrary X.left)⟩
  have : IsIso e.inv.left := ⟨e.hom.left, Over.left_comp_eq_id e.inv_hom_id,
    Over.left_comp_eq_id e.hom_inv_id⟩
  have : IsIso e.hom.left := ⟨e.inv.left, Over.left_comp_eq_id e.hom_inv_id,
    Over.left_comp_eq_id e.inv_hom_id⟩
  have : IsIntegral (Proj.over 𝒜).left := isIntegral_of_isOpenImmersion e.inv.left
  have : IsIntegral (Proj 𝒜) := this
  obtain ⟨d, U₀, u, h₀, h₁, -⟩ := Proj.exists_isIntegralChart h𝒜
  let f : X.left ⟶ Proj 𝒜 := e.hom.left
  have : IsIso f := inferInstanceAs (IsIso e.hom.left)
  have hw : f ≫ Proj.toSpec 𝒜 = X.hom := Over.w e.hom
  set ν := X.left.fromNormalization
  -- integral charts of `X` and of `X^ν`
  have hX {U : (Proj 𝒜).Opens} {σ : Type} {w : σ → (Proj 𝒜).functionField}
      (h : (Proj.toSpec 𝒜).IsIntegralChart U w) :
      X.hom.IsIntegralChart (f ⁻¹ᵁ U) (fun i ↦ f.functionFieldMap (w i)) :=
    hw ▸ h.comap f
  have : FiniteDimensional k (Over.regularForms (normalization X)) := by
    rcases d with _ | d
    · let := (ν ≫ X.hom).functionFieldAlgebra
      have hfin := ((hX h₀).comap ν).finiteDimensional
      rw [Set.range_eq_empty, IntermediateField.adjoin_empty] at hfin
      have : FiniteDimensional k X.left.normalization.functionField :=
        Module.Finite.trans (⊥ : IntermediateField k X.left.normalization.functionField) _
      exact Over.finiteDimensional_regularForms_of_finiteDimensional (normalization X) this
    · obtain ⟨U₁, hU₁⟩ := h₁ 0
      have hc : (fun i ↦ f.functionFieldMap (chartCoord u 0 i)) =
          chartCoord (fun i ↦ f.functionFieldMap (u i)) 0 := by
        ext i
        simp only [chartCoord, map_mul, map_inv₀]
        rw [Function.apply_update (fun _ ↦ f.functionFieldMap), map_one]
      have hU₁X := hX hU₁
      rw [hc] at hU₁X
      exact finiteDimensional_regularForms_normalization X 0 (hX h₀) hU₁X
  exact Over.exists_isAlbaneseHom_of_isDominant_of_injective X (fromNormalization X) hinj

end AlgebraicGeometry
