/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.Dimension
public import MathlibStaging.AlgebraicGeometry.FunctionField
public import MathlibStaging.AlgebraicGeometry.Group.BaseChange
public import MathlibStaging.AlgebraicGeometry.Group.InvariantDifferentialPullback
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# Base change of chart data

Let `X` be a scheme over a field `k` and `L` a field extension of `k`, given by
`φ : k ⟶ L` or by `Spec.map φ : Spec L ⟶ Spec k`, with base change `X_L = X ×ₖ Spec L`. The
preimage in `X_L` of an affine open `U` of `X` is affine, with ring of sections `L ⊗[k] Γ(X, U)`.
Hence the chart data of the two-chart criterion
`AlgebraicGeometry.Over.finiteDimensional_regularForms_of_charts` carries over from `X` to `X_L`,
with the preimages of the charts as charts:
* if `Γ(X, U)` is integral over `k[w]` in the function field `K` of `X`, then `Γ(X_L, U_L)` is
  integral over `L[w]` in the function field `K_L` of `X_L`;
* algebraically independent elements of `K` coming from `Γ(X, U)` stay algebraically independent
  in `K_L`, by flatness of `L` over `k`;
* `K_L` is finite over `L(u)` as soon as `Γ(X_L, U_L)` is integral over `L[u]`, since `X_L` is
  integral and locally of finite type.

No base change of `K` itself is needed: `K ⊗[k] L` need not be a field.

## Main results

* `AlgebraicGeometry.exists_algEquiv_tensorProduct_appLE_pullback_fst`: the sections of `X_L`
  over the preimage of an affine open `U` are `L ⊗[k] Γ(X, U)`.
* `AlgebraicGeometry.Over.finiteDimensional_regularForms_pullback_of_charts`: if `X` is
  geometrically integral and locally of finite type over `k` of characteristic zero, with two
  charts as in the two-chart criterion, then the regular differentials of `X_L` form a
  finite-dimensional `L`-vector space.
* `AlgebraicGeometry.Over.finiteDimensional_regularForms_pullback_of_isEmpty`: the same in
  dimension zero, where there is no second chart.
-/

@[expose] public section

open CategoryTheory Limits TensorProduct

/-- Algebraic independence is preserved by flat base change. -/
lemma AlgebraicIndependent.one_tmul {k L R σ : Type*} [CommRing k] [CommRing L] [Algebra k L]
    [Module.Flat k L] [CommRing R] [Algebra k R] {x : σ → R} (hx : AlgebraicIndependent k x) :
    AlgebraicIndependent L fun i ↦ (1 : L) ⊗ₜ[k] x i := by
  have : (MvPolynomial.aeval fun i ↦ (1 : L) ⊗ₜ[k] x i) =
      (Algebra.TensorProduct.map (AlgHom.id L L) (MvPolynomial.aeval x)).comp
        (MvPolynomial.algebraTensorAlgEquiv k L).symm.toAlgHom := by
    ext i
    simp
  rw [AlgebraicIndependent, this]
  exact (Module.Flat.lTensor_preserves_injective_linearMap (M := L)
    (MvPolynomial.aeval x).toLinearMap hx).comp (AlgEquiv.injective _)

namespace AlgebraicGeometry

universe u

variable {k L : Type u} [Field k] [Field L]

/-- For a field extension `φ : k → L` and an affine open `U` of a scheme `X` over `k`, the
sections of the base change over the preimage of `U` are `L ⊗[k] Γ(X, U)`. -/
lemma isPushout_appLE_pullback_fst (φ : CommRingCat.of k ⟶ .of L) {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) {U : X.Opens} (hU : IsAffineOpen U) :
    letI := p.sectionsAlgebra U
    letI := (pullback.snd p (Spec.map φ)).sectionsAlgebra (pullback.fst p (Spec.map φ) ⁻¹ᵁ U)
    IsPushout φ (CommRingCat.ofHom (algebraMap k Γ(X, U)))
      (CommRingCat.ofHom (algebraMap L Γ(pullback p (Spec.map φ),
        pullback.fst p (Spec.map φ) ⁻¹ᵁ U)))
      ((pullback.fst p (Spec.map φ)).appLE U _ le_rfl) := by
  let := p.sectionsAlgebra U
  let := (pullback.snd p (Spec.map φ)).sectionsAlgebra (pullback.fst p (Spec.map φ) ⁻¹ᵁ U)
  have H := IsPullback.of_hasPullback p (Spec.map φ)
  have hUY : pullback.fst p (Spec.map φ) ⁻¹ᵁ U =
      pullback.fst p (Spec.map φ) ⁻¹ᵁ U ⊓ pullback.snd p (Spec.map φ) ⁻¹ᵁ ⊤ := by simp
  have := isIso_pushoutSection_of_isAffineOpen H (US := ⊤) (UT := ⊤) (by simp) (by simp) hUY
    (isAffineOpen_top _) (isAffineOpen_top _) hU
  refine ((isIso_pushoutSection_iff ..).mp this).flip.of_iso (Scheme.ΓSpecIso _)
    (Scheme.ΓSpecIso _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Scheme.Hom.appLE]
    exact Scheme.ΓSpecIso_naturality φ
  · ext x
    simp [Scheme.Hom.appLE, RingHom.algebraMap_toAlgebra]
    rfl
  · ext x
    simp [Scheme.Hom.appLE, RingHom.algebraMap_toAlgebra]
    rfl
  · simp

/-- For a field extension `φ : k → L` and an affine open `U` of a scheme `X` over `k`, the
sections of the base change over the preimage of `U` are `L ⊗[k] Γ(X, U)`, as `L`-algebras. -/
lemma exists_algEquiv_tensorProduct_appLE_pullback_fst (φ : CommRingCat.of k ⟶ .of L)
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) {U : X.Opens} (hU : IsAffineOpen U) :
    letI := φ.hom.toAlgebra
    letI := p.sectionsAlgebra U
    letI := (pullback.snd p (Spec.map φ)).sectionsAlgebra (pullback.fst p (Spec.map φ) ⁻¹ᵁ U)
    ∃ e : L ⊗[k] Γ(X, U) ≃ₐ[L] Γ(pullback p (Spec.map φ), pullback.fst p (Spec.map φ) ⁻¹ᵁ U),
      ∀ c r, e (c ⊗ₜ r) =
        algebraMap L _ c * (pullback.fst p (Spec.map φ)).appLE U _ le_rfl r := by
  let := φ.hom.toAlgebra
  let := p.sectionsAlgebra U
  let := (pullback.snd p (Spec.map φ)).sectionsAlgebra (pullback.fst p (Spec.map φ) ⁻¹ᵁ U)
  let := ((pullback.fst p (Spec.map φ)).appLE U _ le_rfl).hom.toAlgebra
  let : Algebra k Γ(pullback p (Spec.map φ), pullback.fst p (Spec.map φ) ⁻¹ᵁ U) :=
    ((algebraMap L _).comp (algebraMap k L)).toAlgebra
  have h := isPushout_appLE_pullback_fst φ p hU
  have : IsScalarTower k L Γ(pullback p (Spec.map φ), pullback.fst p (Spec.map φ) ⁻¹ᵁ U) :=
    .of_algebraMap_eq' rfl
  have : IsScalarTower k Γ(X, U) Γ(pullback p (Spec.map φ), pullback.fst p (Spec.map φ) ⁻¹ᵁ U) :=
    .of_algebraMap_eq fun x ↦ congr(CommRingCat.Hom.hom $(h.w) x)
  have : Algebra.IsPushout k L Γ(X, U) _ := (CommRingCat.isPushout_iff_isPushout).mp h
  exact ⟨Algebra.IsPushout.equiv k L Γ(X, U) _, fun c r ↦ Algebra.IsPushout.equiv_tmul ..⟩

/-- Let `X` be integral and locally of finite type over `k`, with function field `K`. If the
sections over a nonempty affine open are integral over `k[u]` for elements `u` of `K`, then `K` is
finite over `k(u)`. -/
lemma Scheme.Hom.finiteDimensional_functionField_of_isIntegral_germ {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] {U : X.Opens} (hU : IsAffineOpen U)
    [Nonempty U] {σ : Type*} (u : σ → X.functionField) :
    letI := p.functionFieldAlgebra
    (∀ s, _root_.IsIntegral (Algebra.adjoin k (Set.range u)) (X.germToFunctionField U s)) →
      FiniteDimensional (IntermediateField.adjoin k (Set.range u)) X.functionField := by
  let := p.functionFieldAlgebra
  let := p.sectionsAlgebra U
  have := p.finiteType_sectionsAlgebra hU
  have := p.isScalarTower_sectionsAlgebra U
  intro h
  set F := IntermediateField.adjoin k (Set.range u)
  let ψ : Γ(X, U) →ₐ[k] X.functionField := IsScalarTower.toAlgHom k _ _
  obtain ⟨t, ht⟩ := Algebra.FiniteType.out (R := k) (A := Γ(X, U))
  have hg (x : X.functionField) (hx : x ∈ ψ '' t) : _root_.IsIntegral F x := by
    obtain ⟨s, -, rfl⟩ := hx
    open scoped IntermediateField.algebraAdjoinAdjoin in exact (h s).tower_top
  have : FiniteDimensional F (IntermediateField.adjoin F (ψ '' t)) :=
    IntermediateField.finiteDimensional_adjoin hg
  have hmem (s : Γ(X, U)) : ψ s ∈ IntermediateField.adjoin F (ψ '' t) := by
    have hs : s ∈ Algebra.adjoin k (t : Set Γ(X, U)) := ht ▸ Algebra.mem_top
    have h1 : ψ s ∈ Algebra.adjoin k (ψ '' t) := by
      rw [← AlgHom.map_adjoin]
      exact Subalgebra.mem_map.mpr ⟨s, hs, rfl⟩
    have h2 : Algebra.adjoin k (ψ '' t) ≤
        ((IntermediateField.adjoin F (ψ '' t)).restrictScalars k).toSubalgebra :=
      Algebra.adjoin_le fun _ h ↦ IntermediateField.subset_adjoin _ _ h
    exact h2 h1
  have htop : IntermediateField.adjoin F (ψ '' t) = ⊤ := by
    have := functionField_isFractionRing_of_isAffineOpen X U hU
    refine eq_top_iff.mpr fun z _ ↦ ?_
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Γ(X, U)) z
    exact div_mem (hmem a) (hmem b)
  rw [htop] at this
  exact Module.Finite.equiv IntermediateField.topEquiv.toLinearEquiv

section BaseChange

variable (φ : CommRingCat.of k ⟶ .of L) {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsIntegral X]
  [IsIntegral (pullback p (Spec.map φ))]

/-- The map of function fields induced by the base change `X_L ⟶ X` is compatible with the
algebra structures over `k` and `L`. -/
lemma functionFieldMap_pullbackFst_algebraMap (c : k) :
    letI := p.functionFieldAlgebra
    letI := (pullback.snd p (Spec.map φ)).functionFieldAlgebra
    (pullback.fst p (Spec.map φ)).functionFieldMap (algebraMap k X.functionField c) =
      algebraMap L _ (φ c) := by
  let := p.functionFieldAlgebra
  let := (pullback.snd p (Spec.map φ)).functionFieldAlgebra
  have key : (Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ X.germToFunctionField ⊤ ≫
      (pullback.fst p (Spec.map φ)).functionFieldMap =
      φ ≫ (Scheme.ΓSpecIso (.of L)).inv ≫ (pullback.snd p (Spec.map φ)).appTop ≫
        (pullback p _).germToFunctionField ⊤ := by
    rw [Scheme.Hom.germToFunctionField_functionFieldMap (U := ⊤) (V := ⊤) _ le_top,
      Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop_assoc, ← pullback.condition,
      Scheme.Hom.comp_appTop]
    have : (pullback.fst p (Spec.map φ)).appLE ⊤ ⊤ le_top =
        (pullback.fst p (Spec.map φ)).appTop := by
      simp [Scheme.Hom.appLE]
      rfl
    rw [this, Category.assoc]
  exact congr(CommRingCat.Hom.hom $key c)

variable {p} {U : X.Opens} [Nonempty U] [Nonempty (pullback.fst p (Spec.map φ) ⁻¹ᵁ U)]

/-- The germs of sections of `X` and of their pullbacks to `X_L` are related by the map of function
fields. -/
lemma germToFunctionField_appLE_pullbackFst (s : Γ(X, U)) :
    (pullback p (Spec.map φ)).germToFunctionField (pullback.fst p (Spec.map φ) ⁻¹ᵁ U)
      ((pullback.fst p (Spec.map φ)).appLE U _ le_rfl s) =
      (pullback.fst p (Spec.map φ)).functionFieldMap (X.germToFunctionField U s) := by
  have := (pullback.fst p (Spec.map φ)).germToFunctionField_functionFieldMap
    (U := pullback.fst p (Spec.map φ) ⁻¹ᵁ U) (V := U) le_rfl
  exact congr(CommRingCat.Hom.hom $this s).symm

/-- If the sections of `X` over an affine open `U` are integral over `k[w]` in the function field
of `X`, then the sections of the base change `X_L` over the preimage of `U` are integral over
`L[w]`. -/
lemma isIntegral_germToFunctionField_pullbackFst (hU : IsAffineOpen U) {σ : Type*}
    (w : σ → X.functionField) :
    letI := p.functionFieldAlgebra
    letI := (pullback.snd p (Spec.map φ)).functionFieldAlgebra
    (∀ s, _root_.IsIntegral (Algebra.adjoin k (Set.range w)) (X.germToFunctionField U s)) →
      ∀ s, _root_.IsIntegral (Algebra.adjoin L (Set.range fun i ↦
        (pullback.fst p (Spec.map φ)).functionFieldMap (w i)))
        ((pullback p (Spec.map φ)).germToFunctionField (pullback.fst p (Spec.map φ) ⁻¹ᵁ U) s) := by
  let := p.functionFieldAlgebra
  let := (pullback.snd p (Spec.map φ)).functionFieldAlgebra
  intro h
  let := φ.hom.toAlgebra
  let : Algebra k (pullback p (Spec.map φ)).functionField :=
    ((algebraMap L _).comp (algebraMap k L)).toAlgebra
  have : IsScalarTower k L (pullback p (Spec.map φ)).functionField := .of_algebraMap_eq' rfl
  let ψ : X.functionField →ₐ[k] (pullback p (Spec.map φ)).functionField :=
    { (pullback.fst p (Spec.map φ)).functionFieldMap.hom with
      commutes' := functionFieldMap_pullbackFst_algebraMap φ p }
  set A := Algebra.adjoin L (Set.range fun i ↦ (pullback.fst p (Spec.map φ)).functionFieldMap (w i))
  have h₁ (r : Γ(X, U)) : _root_.IsIntegral A ((pullback p (Spec.map φ)).germToFunctionField
      (pullback.fst p (Spec.map φ) ⁻¹ᵁ U) ((pullback.fst p (Spec.map φ)).appLE U _ le_rfl r)) := by
    rw [germToFunctionField_appLE_pullbackFst]
    exact IsIntegral.map_adjoin ψ (t := A.restrictScalars k)
      (by rintro _ ⟨i, rfl⟩; exact Algebra.subset_adjoin ⟨i, rfl⟩) (h r)
  let := (pullback.snd p (Spec.map φ)).sectionsAlgebra (pullback.fst p (Spec.map φ) ⁻¹ᵁ U)
  have := (pullback.snd p (Spec.map φ)).isScalarTower_sectionsAlgebra
    (pullback.fst p (Spec.map φ) ⁻¹ᵁ U)
  obtain ⟨e, he⟩ := exists_algEquiv_tensorProduct_appLE_pullback_fst φ p hU
  let T := ((integralClosure A (pullback p (Spec.map φ)).functionField).restrictScalars L).comap
    (IsScalarTower.toAlgHom L Γ(pullback p (Spec.map φ), pullback.fst p (Spec.map φ) ⁻¹ᵁ U)
      (pullback p (Spec.map φ)).functionField)
  intro s
  obtain ⟨t, rfl⟩ := e.surjective s
  suffices e t ∈ T from this
  induction t using TensorProduct.inductionOn with
  | tmul c r => rw [he]; exact T.mul_mem (T.algebraMap_mem c) (h₁ r)
  | add t t' ht ht' => rw [map_add]; exact add_mem ht ht'

/-- Algebraically independent elements of the function field of `X` coming from sections over an
affine open stay algebraically independent in the function field of the base change `X_L`. -/
lemma algebraicIndependent_functionFieldMap_pullbackFst (hU : IsAffineOpen U) {σ : Type*}
    (v : σ → Γ(X, U)) :
    letI := p.functionFieldAlgebra
    letI := (pullback.snd p (Spec.map φ)).functionFieldAlgebra
    AlgebraicIndependent k (fun i ↦ X.germToFunctionField U (v i)) →
      AlgebraicIndependent L fun i ↦
        (pullback.fst p (Spec.map φ)).functionFieldMap (X.germToFunctionField U (v i)) := by
  let := p.functionFieldAlgebra
  let := (pullback.snd p (Spec.map φ)).functionFieldAlgebra
  intro hv
  let := p.sectionsAlgebra U
  have := p.isScalarTower_sectionsAlgebra U
  have hv' : AlgebraicIndependent k v :=
    hv.of_comp (IsScalarTower.toAlgHom k Γ(X, U) X.functionField)
  let := φ.hom.toAlgebra
  let := (pullback.snd p (Spec.map φ)).sectionsAlgebra (pullback.fst p (Spec.map φ) ⁻¹ᵁ U)
  have := (pullback.snd p (Spec.map φ)).isScalarTower_sectionsAlgebra
    (pullback.fst p (Spec.map φ) ⁻¹ᵁ U)
  obtain ⟨e, he⟩ := exists_algEquiv_tensorProduct_appLE_pullback_fst φ p hU
  have h₁ : AlgebraicIndependent L
      fun i ↦ (pullback.fst p (Spec.map φ)).appLE U _ le_rfl (v i) := by
    convert (hv'.one_tmul (L := L)).map' (f := e.toAlgHom) e.injective using 2 with i
    simp [he]
  convert h₁.map' (f := IsScalarTower.toAlgHom L
    Γ(pullback p (Spec.map φ), pullback.fst p (Spec.map φ) ⁻¹ᵁ U)
      (pullback p (Spec.map φ)).functionField)
    (Scheme.germToFunctionField_injective (pullback p (Spec.map φ))
      (pullback.fst p (Spec.map φ) ⁻¹ᵁ U)) using 2 with i
  exact (germToFunctionField_appLE_pullbackFst φ (v i)).symm

end BaseChange

/-- Over a field of characteristic zero, an integral scheme whose function field is finite over
`k` has no nonzero rational differentials, so its regular differentials form a
finite-dimensional space. -/
theorem Over.finiteDimensional_regularForms_of_finiteDimensional [CharZero k]
    (A : Over (Spec (.of k))) [IsIntegral A.left] :
    letI := A.hom.stalkAlgebra (genericPoint A.left)
    FiniteDimensional k A.left.functionField → FiniteDimensional k (Over.regularForms A) := by
  let := A.hom.stalkAlgebra (genericPoint A.left)
  intro _
  have : Algebra.IsSeparable k A.left.functionField := Algebra.IsSeparable.of_integral _ _
  have : Algebra.FormallyUnramified k A.left.functionField :=
    Algebra.FormallyUnramified.of_isSeparable k _
  have : Subsingleton Ω[A.left.functionField⁄k] := inferInstance
  have : Subsingleton (A.hom.KaehlerStalk (genericPoint A.left)) := this
  infer_instance

instance {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [GeometricallyIntegral p]
    (f : Spec (.of L) ⟶ Spec (.of k)) : IsIntegral ((Over.pullback f).obj (Over.mk p)).left :=
  inferInstanceAs (IsIntegral (pullback p f))

/-- **Finiteness of regular differentials after base change, from two charts.** Let `X` be
geometrically integral and locally of finite type over a field `k` of characteristic zero, and let
`L` be a field extension of `k`. Suppose that `X` has two nonempty affine opens `U₀` and `U₁` whose
rings of sections are integral over `k[u]` and `k[chartCoord u i₀]`, for algebraically independent
`u` coming from sections over `U₀`. Then the differentials of `X_L` regular at every point form a
finite-dimensional `L`-vector space.

The charts of `X_L` are the preimages of `U₀` and `U₁`, with rings of sections `L ⊗[k] Γ(X, Uᵢ)`
(`AlgebraicGeometry.exists_algEquiv_tensorProduct_appLE_pullback_fst`). -/
theorem Over.finiteDimensional_regularForms_pullback_of_charts [CharZero k]
    (f : Spec (.of L) ⟶ Spec (.of k)) {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsIntegral X]
    [GeometricallyIntegral p] [LocallyOfFiniteType p] {σ : Type*} [Finite σ] [DecidableEq σ]
    (i₀ : σ) {U₀ U₁ : X.Opens} (hU₀ : IsAffineOpen U₀) (hU₁ : IsAffineOpen U₁) [Nonempty U₀]
    [Nonempty U₁] (v : σ → Γ(X, U₀)) :
    letI := p.functionFieldAlgebra
    AlgebraicIndependent k (fun i ↦ X.germToFunctionField U₀ (v i)) →
    (∀ s, _root_.IsIntegral (Algebra.adjoin k (Set.range fun i ↦ X.germToFunctionField U₀ (v i)))
      (X.germToFunctionField U₀ s)) →
    (∀ s, _root_.IsIntegral (Algebra.adjoin k
      (Set.range (chartCoord (fun i ↦ X.germToFunctionField U₀ (v i)) i₀)))
      (X.germToFunctionField U₁ s)) →
    FiniteDimensional L (Over.regularForms ((Over.pullback f).obj (Over.mk p))) := by
  obtain ⟨φ, rfl⟩ : ∃ φ, Spec.map φ = f := ⟨_, Spec.map_preimage f⟩
  let := p.functionFieldAlgebra
  intro hu h₀ h₁
  have : CharZero L := charZero_of_injective_ringHom φ.hom.injective
  have : IsAffineHom (pullback.fst p (Spec.map φ)) := isAffineHom.pullback_fst _ _ inferInstance
  have hne (U : X.Opens) [Nonempty U] : Nonempty (pullback.fst p (Spec.map φ) ⁻¹ᵁ U) := by
    obtain ⟨⟨x, hx⟩⟩ := ‹Nonempty U›
    obtain ⟨y, rfl⟩ := (pullback.fst p (Spec.map φ)).surjective x
    exact ⟨⟨y, hx⟩⟩
  have := hne U₀
  have := hne U₁
  have hξ (U : X.Opens) [Nonempty U] :
      genericPoint (pullback p (Spec.map φ) : Scheme.{u}) ∈ pullback.fst p (Spec.map φ) ⁻¹ᵁ U :=
    ((genericPoint_spec _).mem_open_set_iff (pullback.fst p (Spec.map φ) ⁻¹ᵁ U).isOpen).mpr
      (by simpa using hne U)
  let := (pullback.snd p (Spec.map φ)).functionFieldAlgebra
  set u := fun i ↦ X.germToFunctionField U₀ (v i)
  set u' := fun i ↦ (pullback.fst p (Spec.map φ)).functionFieldMap (u i)
  have hu' : AlgebraicIndependent L u' :=
    algebraicIndependent_functionFieldMap_pullbackFst φ hU₀ v hu
  have h₀' := isIntegral_germToFunctionField_pullbackFst φ hU₀ u h₀
  have h₁' := isIntegral_germToFunctionField_pullbackFst φ hU₁ (chartCoord u i₀) h₁
  have hc : (fun i ↦ (pullback.fst p (Spec.map φ)).functionFieldMap (chartCoord u i₀ i)) =
      chartCoord u' i₀ := by
    ext i
    simp only [chartCoord, map_mul, map_inv₀, u']
    rw [Function.apply_update (fun _ ↦ (pullback.fst p (Spec.map φ)).functionFieldMap), map_one]
  rw [hc] at h₁'
  have hfin := (pullback.snd p (Spec.map φ)).finiteDimensional_functionField_of_isIntegral_germ
    (hU₀.preimage _) u' h₀'
  have hsep : Algebra.IsSeparable (IntermediateField.adjoin L (Set.range u'))
      (pullback p (Spec.map φ)).functionField := Algebra.IsSeparable.of_integral _ _
  exact Over.finiteDimensional_regularForms_of_charts ((Over.pullback (Spec.map φ)).obj (Over.mk p))
    u' i₀ (hU₀.preimage _) (hU₁.preimage _) (hξ U₀) (hξ U₁) hu' hfin
    hsep h₀' h₁'

/-- **Finiteness of regular differentials after base change, in dimension zero.** Let `X` be
geometrically integral and locally of finite type over a field `k` of characteristic zero, with a
nonempty affine open whose sections are integral over `k`. Then the differentials of `X_L`
regular at every point form a finite-dimensional `L`-vector space (in fact they vanish). -/
theorem Over.finiteDimensional_regularForms_pullback_of_isEmpty [CharZero k]
    (f : Spec (.of L) ⟶ Spec (.of k)) {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsIntegral X]
    [GeometricallyIntegral p] [LocallyOfFiniteType p] {σ : Type*} [IsEmpty σ]
    {U₀ : X.Opens} (hU₀ : IsAffineOpen U₀) [Nonempty U₀] (w : σ → X.functionField) :
    letI := p.functionFieldAlgebra
    (∀ s, _root_.IsIntegral (Algebra.adjoin k (Set.range w)) (X.germToFunctionField U₀ s)) →
    FiniteDimensional L (Over.regularForms ((Over.pullback f).obj (Over.mk p))) := by
  obtain ⟨φ, rfl⟩ : ∃ φ, Spec.map φ = f := ⟨_, Spec.map_preimage f⟩
  let := p.functionFieldAlgebra
  intro h₀
  have : CharZero L := charZero_of_injective_ringHom φ.hom.injective
  have : IsAffineHom (pullback.fst p (Spec.map φ)) := isAffineHom.pullback_fst _ _ inferInstance
  have : Nonempty (pullback.fst p (Spec.map φ) ⁻¹ᵁ U₀) := by
    obtain ⟨⟨x, hx⟩⟩ := ‹Nonempty U₀›
    obtain ⟨y, rfl⟩ := (pullback.fst p (Spec.map φ)).surjective x
    exact ⟨⟨y, hx⟩⟩
  let := (pullback.snd p (Spec.map φ)).functionFieldAlgebra
  have hfin := (pullback.snd p (Spec.map φ)).finiteDimensional_functionField_of_isIntegral_germ
    (hU₀.preimage _) _ (isIntegral_germToFunctionField_pullbackFst φ hU₀ w h₀)
  rw [Set.range_eq_empty, IntermediateField.adjoin_empty] at hfin
  have : FiniteDimensional L (pullback p (Spec.map φ)).functionField :=
    Module.Finite.trans (⊥ : IntermediateField L (pullback p (Spec.map φ)).functionField) _
  exact Over.finiteDimensional_regularForms_of_finiteDimensional _ this

end AlgebraicGeometry
