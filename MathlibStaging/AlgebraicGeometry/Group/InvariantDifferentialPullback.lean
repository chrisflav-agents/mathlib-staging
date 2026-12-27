/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.Group.InvariantDifferential
public import MathlibStaging.RingTheory.Kaehler.ProjectiveCharts
public import MathlibStaging.LinearAlgebra.Basis.Basic

/-!
# Regularity and additivity of invariant differentials

Let `G` be an abelian variety over an algebraically closed field `k`, with generic point `ξ`. An
invariant differential `ω ∈ Ω[k(G)⁄k]` (`AlgebraicGeometry.InvariantDifferential.invariant`) is a
rational differential, invariant under translations by `k`-points. We show:

* `ω` is regular at every point: it comes from a (unique) differential
  `valueAt x ω ∈ Ω[𝒪_{G,x}⁄k]` for every point `x`. The set of points where `ω` is regular is open
  and nonempty, and it is translation-stable, so it contains every closed point, hence every point.
  Uniqueness holds because `Ω[𝒪_{G,x}⁄k]` is free, hence injects into `Ω[k(G)⁄k]`.
* Hence `ω` can be pulled back along any morphism `φ : A ⟶ G` over `k`, dominant or not, at every
  point `a` of `A`: `pullbackAt φ a ω` is the pullback of `valueAt (φ a) ω`.
* `ω` is additive: `(φ * ψ)^* ω = φ^* ω + ψ^* ω` for `φ ψ : A ⟶ G`, i.e.
  `μ^* ω = pr₁^* ω + pr₂^* ω` on `G × G`. The difference `μ^* ω - pr₁^* ω - pr₂^* ω` is an invariant
  differential of the abelian variety `G × G`, so its coefficients in the basis of pullbacks of an
  invariant basis along the two projections are translation-invariant rational functions, hence
  constants. Restricting to the slices `{1} × G` and `G × {1}`, where `μ` becomes the identity and
  one projection becomes constant, shows that these constants vanish.

Along the way, for any integral `A` over `k`: the differentials regular at every point of `A`
(`AlgebraicGeometry.Over.regularForms`) are those coming from `Ω[Γ(A, U)⁄k]` for every nonempty
affine open `U`, and they form a finite-dimensional space as soon as two affine opens are integral
over two standard charts of projective space.

## Main results

* `AlgebraicGeometry.InvariantDifferential.regularLocus_eq_univ`: invariant differentials are
  regular everywhere.
* `AlgebraicGeometry.InvariantDifferential.pullbackAt_mul`: invariant differentials are additive.
* `AlgebraicGeometry.InvariantDifferential.pullbackAt_inv`: `(φ⁻¹)^* ω = -φ^* ω`.
* `AlgebraicGeometry.Over.mem_regularForms_iff`: regular differentials are those coming from the
  sections over every nonempty affine open.
* `AlgebraicGeometry.Over.finiteDimensional_regularForms_of_charts`: finiteness of regular
  differentials from two charts integral over charts of projective space.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GrpObj

namespace AlgebraicGeometry

universe u

variable {k : Type u} [Field k]

namespace Over

variable {A B C : Over (Spec (.of k))}

/-- The pullback of differentials of stalks along a morphism over `k`, as a `k`-linear map. -/
noncomputable def kaehlerStalkLinearMap (φ : A ⟶ B) {x : A.left} {y : B.left}
    (h : φ.left x ⤳ y) : B.hom.KaehlerStalk y →ₗ[k] A.hom.KaehlerStalk x where
  toFun := Over.kaehlerStalkMap φ h
  map_add' := map_add _
  map_smul' := Scheme.Hom.kaehlerStalkMap_smul _ _ _ _ h

@[simp]
lemma kaehlerStalkLinearMap_apply (φ : A ⟶ B) {x : A.left} {y : B.left} (h : φ.left x ⤳ y)
    (ω : B.hom.KaehlerStalk y) : kaehlerStalkLinearMap φ h ω = Over.kaehlerStalkMap φ h ω :=
  rfl

/-- A morphism with a section maps the generic point to the generic point. -/
lemma left_genericPoint_of_comp_eq_id [IsIntegral A.left] [IsIntegral B.left] (f : A ⟶ B)
    {s : B ⟶ A} (e : s ≫ f = 𝟙 B) :
    f.left (genericPoint A.left) = genericPoint B.left := by
  have hs : Function.Surjective f.left := fun x ↦ ⟨s.left x, Over.left_apply_of_comp_eq e x⟩
  have : IsDominant f.left := ⟨hs.denseRange⟩
  exact f.left.genericPoint_eq_of_isDominant

/-- The first projection `X ⊗ Y ⟶ X` maps the generic point to the generic point if `Y` has a
`k`-point. -/
lemma fst_genericPoint {X Y : Over (Spec (.of k))} [IsIntegral X.left] [IsIntegral (X ⊗ Y).left]
    (y : 𝟙_ (Over (Spec (.of k))) ⟶ Y) :
    (fst X Y).left (genericPoint (X ⊗ Y).left) = genericPoint X.left :=
  left_genericPoint_of_comp_eq_id _ (lift_fst (𝟙 X) (toUnit X ≫ y))

/-- The second projection `X ⊗ Y ⟶ Y` maps the generic point to the generic point if `X` has a
`k`-point. -/
lemma snd_genericPoint {X Y : Over (Spec (.of k))} [IsIntegral Y.left] [IsIntegral (X ⊗ Y).left]
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    (snd X Y).left (genericPoint (X ⊗ Y).left) = genericPoint Y.left :=
  left_genericPoint_of_comp_eq_id _ (lift_snd (toUnit Y ≫ x) (𝟙 Y))

variable (A) [IsIntegral A.left]

/-- The generic point specializes to every point, stated for `(𝟙 A).left` so that it has the form
expected by `Over.kaehlerStalkMap (𝟙 A)`. -/
lemma genericPoint_specializes_id_left (x : A.left) :
    (𝟙 A : A ⟶ A).left (genericPoint A.left) ⤳ x :=
  genericPoint_specializes x

/-- The restriction `Ω[𝒪_{A,x}⁄k] → Ω[k(A)⁄k]` of differentials at a point to the generic
point. -/
noncomputable def toGenericKaehler (x : A.left) :
    A.hom.KaehlerStalk x →ₗ[k] A.hom.KaehlerStalk (genericPoint A.left) :=
  kaehlerStalkLinearMap (𝟙 A) (genericPoint_specializes_id_left A x)

lemma toGenericKaehler_apply (x : A.left) (ω : A.hom.KaehlerStalk x) :
    toGenericKaehler A x ω = Over.kaehlerStalkMap (𝟙 A) (genericPoint_specializes_id_left A x) ω :=
  rfl

lemma toGenericKaehler_genericPoint (ω : A.hom.KaehlerStalk (genericPoint A.left)) :
    toGenericKaehler A (genericPoint A.left) ω = ω :=
  Scheme.Hom.kaehlerStalkMap_id_apply _ _ ω

lemma toGenericKaehler_injective [Smooth A.hom] (x : A.left) :
    Function.Injective (toGenericKaehler A x) :=
  Scheme.Hom.kaehlerStalkMap_id_injective A.hom _

/-- Pulling back along a specialization and then to the generic point is the restriction to the
generic point. -/
lemma toGenericKaehler_kaehlerStalkMap_id {x y : A.left} (h : (𝟙 A : A ⟶ A).left x ⤳ y)
    (ω : A.hom.KaehlerStalk y) :
    toGenericKaehler A x (Over.kaehlerStalkMap (𝟙 A) h ω) = toGenericKaehler A y ω :=
  (Over.kaehlerStalkMap_comp_of_eq (𝟙 A) (𝟙 A) (𝟙 A) (Category.id_comp _) _ h _ ω).symm

/-- The rational differentials `ω ∈ Ω[k(A)⁄k]` that are regular at every point of `A`, i.e. lie in
the image of `Ω[𝒪_{A,x}⁄k]` for every `x`. For `A` smooth over `k` these are the global
differentials `Γ(A, Ω¹_{A/k})` (not formalized: mathlib has no sheaf `Ω¹_{A/k}`). -/
noncomputable def regularForms : Submodule k (A.hom.KaehlerStalk (genericPoint A.left)) :=
  ⨅ x, LinearMap.range (toGenericKaehler A x)

/-- A differential at a point is regular on a neighbourhood: its restriction to the generic point
comes from the differentials at every point of an open neighbourhood. -/
lemma exists_mem_range_toGenericKaehler (x : A.left) (ω : A.hom.KaehlerStalk x) :
    ∃ U : A.left.Opens, x ∈ U ∧
      ∀ y ∈ U, toGenericKaehler A x ω ∈ LinearMap.range (toGenericKaehler A y) := by
  have hω : ω ∈ Submodule.span (A.left.presheaf.stalk x) (Set.range (A.hom.kaehlerStalkD x)) := by
    rw [Scheme.Hom.span_range_kaehlerStalkD]; trivial
  induction hω using Submodule.span_induction with
  | mem ω hω =>
    obtain ⟨a, rfl⟩ := hω
    obtain ⟨U, hxU, s, rfl⟩ := A.left.presheaf.exists_germ_eq a
    have hξU := (genericPoint_specializes x).mem_open U.isOpen hxU
    refine ⟨U, hxU, fun y hy ↦ ⟨A.hom.kaehlerStalkD y (A.left.presheaf.germ U y hy s), ?_⟩⟩
    simp only [toGenericKaehler_apply, Over.kaehlerStalkMap]
    rw [Scheme.Hom.kaehlerStalkMap_D, Scheme.Hom.kaehlerStalkMap_D,
      Scheme.Hom.stalkMapOfSpecializes_germ_of_eq_id (𝟙 A : A ⟶ A).left rfl _ _ _ hξU,
      Scheme.Hom.stalkMapOfSpecializes_germ_of_eq_id (𝟙 A : A ⟶ A).left rfl _ _ _ hξU]
  | zero => exact ⟨⊤, trivial, fun y _ ↦ by rw [map_zero]; exact zero_mem _⟩
  | add ω ω' _ _ hω hω' =>
    obtain ⟨U, hxU, hU⟩ := hω
    obtain ⟨V, hxV, hV⟩ := hω'
    exact ⟨U ⊓ V, ⟨hxU, hxV⟩, fun y hy ↦ by rw [map_add]; exact add_mem (hU y hy.1) (hV y hy.2)⟩
  | smul a ω _ hω =>
    obtain ⟨V, hxV, hV⟩ := hω
    obtain ⟨U, hxU, s, rfl⟩ := A.left.presheaf.exists_germ_eq a
    have hξU := (genericPoint_specializes x).mem_open U.isOpen hxU
    refine ⟨U ⊓ V, ⟨hxU, hxV⟩, fun y hy ↦ ?_⟩
    obtain ⟨ω', hω'⟩ := hV y hy.2
    refine ⟨A.left.presheaf.germ U y hy.1 s • ω', ?_⟩
    simp only [toGenericKaehler_apply, Over.kaehlerStalkMap] at hω' ⊢
    rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, hω',
      Scheme.Hom.stalkMapOfSpecializes_germ_of_eq_id (𝟙 A : A ⟶ A).left rfl _ _ _ hξU,
      Scheme.Hom.stalkMapOfSpecializes_germ_of_eq_id (𝟙 A : A ⟶ A).left rfl _ _ _ hξU]

/-- The restriction `Ω[Γ(A, U)⁄k] → Ω[k(A)⁄k]` of differentials of sections over an open `U`
(containing the generic point) to the generic point. -/
noncomputable def sectionsToGenericKaehler (U : A.left.Opens) (hU : genericPoint A.left ∈ U) :
    letI := A.hom.sectionsAlgebra U
    Ω[Γ(A.left, U)⁄k] →ₗ[k] A.hom.KaehlerStalk (genericPoint A.left) :=
  letI := A.hom.sectionsAlgebra U
  { toFun := A.hom.sectionsKaehlerMap U hU
    map_add' := map_add _
    map_smul' := A.hom.sectionsKaehlerMap_smul U hU }

lemma sectionsToGenericKaehler_apply (U : A.left.Opens) (hU : genericPoint A.left ∈ U)
    (ω : letI := A.hom.sectionsAlgebra U; Ω[Γ(A.left, U)⁄k]) :
    sectionsToGenericKaehler A U hU ω = A.hom.sectionsKaehlerMap U hU ω :=
  rfl

/-- Restricting differentials of sections over `U` to a point `x ∈ U` and then to the generic
point is the restriction to the generic point. -/
lemma toGenericKaehler_sectionsKaehlerMap (U : A.left.Opens) {x : A.left} (hx : x ∈ U)
    (ω : letI := A.hom.sectionsAlgebra U; Ω[Γ(A.left, U)⁄k]) :
    toGenericKaehler A x (A.hom.sectionsKaehlerMap U hx ω) = sectionsToGenericKaehler A U
      ((genericPoint_specializes x).mem_open U.isOpen hx) ω :=
  A.hom.kaehlerStalkMap_sectionsKaehlerMap U (x := genericPoint A.left) _ _ hx ω

/-- **Regular differentials on an affine open.** A rational differential is regular at every
point of an affine open `U` if and only if it comes from a differential of `Γ(A, U)`. -/
theorem mem_range_sectionsToGenericKaehler_iff {U : A.left.Opens} (hU : IsAffineOpen U)
    (hξ : genericPoint A.left ∈ U) (ω : A.hom.KaehlerStalk (genericPoint A.left)) :
    letI := A.hom.sectionsAlgebra U
    ω ∈ LinearMap.range (sectionsToGenericKaehler A U hξ) ↔
      ∀ x ∈ U, ω ∈ LinearMap.range (toGenericKaehler A x) := by
  refine ⟨?_, fun h ↦ A.hom.exists_sectionsKaehlerMap_eq hU hξ ω fun x hx ↦ h x hx⟩
  rintro ⟨ν, rfl⟩ x hx
  exact ⟨A.hom.sectionsKaehlerMap U hx ν, toGenericKaehler_sectionsKaehlerMap A U hx ν⟩

/-- A rational differential is regular at every point if and only if it comes from a
differential of `Γ(A, U)` for every nonempty affine open `U`. -/
theorem mem_regularForms_iff (ω : A.hom.KaehlerStalk (genericPoint A.left)) :
    ω ∈ regularForms A ↔ ∀ (U : A.left.affineOpens) (hξ : genericPoint A.left ∈ (U : A.left.Opens)),
      letI := A.hom.sectionsAlgebra U
      ω ∈ LinearMap.range (sectionsToGenericKaehler A U hξ) := by
  simp only [regularForms, Submodule.mem_iInf]
  refine ⟨fun h U hξ ↦ (mem_range_sectionsToGenericKaehler_iff A U.property hξ ω).mpr fun x _ ↦ h x,
    fun h x ↦ ?_⟩
  obtain ⟨-, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    A.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hξ := (genericPoint_specializes x).mem_open U.isOpen hxU
  exact (mem_range_sectionsToGenericKaehler_iff A hU hξ ω).mp (h ⟨U, hU⟩ hξ) x hxU

omit [IsIntegral A.left] in
/-- Regular differentials are invariant under isomorphisms: pulling back along `e.hom` maps the
regular differentials of `B` onto those of `A`. -/
lemma regularForms_le_map_of_iso [IsIntegral A.left] [IsIntegral B.left] (e : A ≅ B) :
    regularForms A ≤ (regularForms B).map (kaehlerStalkLinearMap e.hom
      ((left_genericPoint_of_comp_eq_id e.hom e.inv_hom_id).symm ▸ specializes_rfl)) := by
  have hφ := left_genericPoint_of_comp_eq_id e.hom e.inv_hom_id
  have hχ := left_genericPoint_of_comp_eq_id e.inv e.hom_inv_id
  intro ω hω
  have hχξ : e.inv.left (genericPoint B.left) ⤳ genericPoint A.left := hχ ▸ specializes_rfl
  refine ⟨kaehlerStalkLinearMap e.inv hχξ ω, ?_, ?_⟩
  · refine Submodule.mem_iInf _ |>.mpr fun y ↦ ?_
    obtain ⟨ν, hν⟩ := Submodule.mem_iInf _ |>.mp hω (e.inv.left y)
    have hy : e.inv.left y ⤳ e.inv.left y := specializes_rfl
    have h : e.inv.left (genericPoint B.left) ⤳ e.inv.left y :=
      hχ ▸ genericPoint_specializes _
    refine ⟨kaehlerStalkLinearMap e.inv hy ν, ?_⟩
    rw [kaehlerStalkLinearMap_apply, kaehlerStalkLinearMap_apply, toGenericKaehler_apply,
      ← Over.kaehlerStalkMap_comp_of_eq (𝟙 B) e.inv e.inv (Category.id_comp _) _ hy h, ← hν,
      toGenericKaehler_apply,
      ← Over.kaehlerStalkMap_comp_of_eq e.inv (𝟙 A) e.inv (Category.comp_id _) hχξ _ h]
  · rw [kaehlerStalkLinearMap_apply, kaehlerStalkLinearMap_apply,
      ← Over.kaehlerStalkMap_comp_of_eq e.hom e.inv (𝟙 A) e.hom_inv_id _ hχξ
        (genericPoint_specializes_id_left A _), ← toGenericKaehler_apply,
      toGenericKaehler_genericPoint]

omit [IsIntegral A.left] in
/-- Finiteness of regular differentials is invariant under isomorphisms. -/
theorem finiteDimensional_regularForms_of_iso [IsIntegral A.left] [IsIntegral B.left] (e : A ≅ B)
    [FiniteDimensional k (regularForms B)] : FiniteDimensional k (regularForms A) :=
  Submodule.finiteDimensional_of_le (regularForms_le_map_of_iso A e)

/-- **Finiteness of regular differentials from two charts.** Let `A` be integral over `k` with
function field `K`, and let `u` be algebraically independent in `K` with `K` finite separable over
`k(u)`. If `A` has two nonempty affine opens whose rings of sections are integral over `k[u]` and
over `k[chartCoord u i₀]` respectively (e.g. the preimages of two standard charts under a finite
linear projection of a projective variety), then the differentials regular at every point of `A`
form a finite-dimensional `k`-vector space. -/
theorem finiteDimensional_regularForms_of_charts {σ : Type*} [Finite σ] [DecidableEq σ]
    (u : σ → A.left.functionField) (i₀ : σ) {U₀ U₁ : A.left.Opens} (hU₀ : IsAffineOpen U₀)
    (hU₁ : IsAffineOpen U₁) (hξ₀ : genericPoint A.left ∈ U₀) (hξ₁ : genericPoint A.left ∈ U₁) :
    letI := A.hom.stalkAlgebra (genericPoint A.left)
    AlgebraicIndependent k u →
    FiniteDimensional (IntermediateField.adjoin k (Set.range u)) A.left.functionField →
    Algebra.IsSeparable (IntermediateField.adjoin k (Set.range u)) A.left.functionField →
    (∀ s, _root_.IsIntegral (Algebra.adjoin k (Set.range u)) (A.left.presheaf.germ U₀ _ hξ₀ s)) →
    (∀ s, _root_.IsIntegral (Algebra.adjoin k (Set.range (chartCoord u i₀)))
      (A.left.presheaf.germ U₁ _ hξ₁ s)) →
    FiniteDimensional k (regularForms A) := by
  let := A.hom.stalkAlgebra (genericPoint A.left)
  intro hu _ _ h₀ h₁
  -- the images of the rings of sections in the function field
  have key (U : A.left.Opens) (hξ : genericPoint A.left ∈ U) :
      letI := A.hom.sectionsAlgebra U
      letI := TopCat.Presheaf.algebra_section_stalk A.left.presheaf ⟨_, hξ⟩
      haveI := A.hom.isScalarTower_stalkAlgebra U _ hξ
      ∀ ν : Ω[Γ(A.left, U)⁄k], A.hom.sectionsKaehlerMap U hξ ν ∈ LinearMap.range
        ((KaehlerDifferential.map k k (IsScalarTower.toAlgHom k Γ(A.left, U)
          A.left.functionField).range A.left.functionField).restrictScalars k) := by
    let := A.hom.sectionsAlgebra U
    let := TopCat.Presheaf.algebra_section_stalk A.left.presheaf ⟨_, hξ⟩
    have := A.hom.isScalarTower_stalkAlgebra U _ hξ
    intro ν
    have hν : ν ∈ Submodule.span Γ(A.left, U)
        (Set.range (KaehlerDifferential.D k Γ(A.left, U))) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hν using Submodule.span_induction with
    | mem ν hν =>
      obtain ⟨s, rfl⟩ := hν
      refine ⟨KaehlerDifferential.D k _ ⟨_, s, rfl⟩, ?_⟩
      rw [LinearMap.restrictScalars_apply, KaehlerDifferential.map_D,
        Scheme.Hom.sectionsKaehlerMap_D]
      rfl
    | zero => rw [map_zero]; exact zero_mem _
    | add ν ν' _ _ hν hν' => rw [map_add]; exact add_mem hν hν'
    | smul a ν _ hν =>
      rw [LinearMap.map_smulₛₗ]
      obtain ⟨ν', hν'⟩ := hν
      refine ⟨(⟨_, AlgHom.mem_range_self _ a⟩ : (IsScalarTower.toAlgHom k Γ(A.left, U)
        A.left.functionField).range) • ν', ?_⟩
      rw [LinearMap.restrictScalars_apply, (KaehlerDifferential.map k k _ _).map_smul,
        ← LinearMap.restrictScalars_apply k, hν']
      rfl
  let := A.hom.sectionsAlgebra U₀
  let := TopCat.Presheaf.algebra_section_stalk A.left.presheaf ⟨_, hξ₀⟩
  have := A.hom.isScalarTower_stalkAlgebra U₀ _ hξ₀
  let := A.hom.sectionsAlgebra U₁
  let := TopCat.Presheaf.algebra_section_stalk A.left.presheaf ⟨_, hξ₁⟩
  have := A.hom.isScalarTower_stalkAlgebra U₁ _ hξ₁
  have hV := finiteDimensional_range_map_inf_range_map hu i₀
    (IsScalarTower.toAlgHom k Γ(A.left, U₀) A.left.functionField).range
    (IsScalarTower.toAlgHom k Γ(A.left, U₁) A.left.functionField).range
    (by rintro _ ⟨s, rfl⟩; exact h₀ s) (by rintro _ ⟨s, rfl⟩; exact h₁ s)
  let e : Ω[A.left.functionField⁄k] →ₗ[k] A.hom.KaehlerStalk (genericPoint A.left) :=
    { toFun := A.hom.kaehlerStalkEquiv _
      map_add' := map_add _
      map_smul' := A.hom.kaehlerStalkEquiv_smul _ }
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.map e
    (LinearMap.range ((KaehlerDifferential.map k k
      (IsScalarTower.toAlgHom k Γ(A.left, U₀) A.left.functionField).range
        A.left.functionField).restrictScalars k) ⊓
    LinearMap.range ((KaehlerDifferential.map k k
      (IsScalarTower.toAlgHom k Γ(A.left, U₁) A.left.functionField).range
        A.left.functionField).restrictScalars k))) fun ω hω ↦ ?_
  obtain ⟨ν₀, hν₀⟩ := (mem_regularForms_iff A ω).mp hω ⟨U₀, hU₀⟩ hξ₀
  obtain ⟨ν₁, hν₁⟩ := (mem_regularForms_iff A ω).mp hω ⟨U₁, hU₁⟩ hξ₁
  refine ⟨(A.hom.kaehlerStalkEquiv _).symm ω, ⟨?_, ?_⟩,
    (A.hom.kaehlerStalkEquiv _).apply_symm_apply ω⟩
  · rw [← hν₀]; exact key U₀ hξ₀ ν₀
  · rw [← hν₁]; exact key U₁ hξ₁ ν₁

/-- The set of points at which a differential `ω` of the function field of `A` is regular, i.e.
comes from a differential of the stalk. -/
def regularLocus (ω : A.hom.KaehlerStalk (genericPoint A.left)) : Set A.left :=
  {x | ω ∈ LinearMap.range (toGenericKaehler A x)}

lemma isOpen_regularLocus (ω : A.hom.KaehlerStalk (genericPoint A.left)) :
    IsOpen (regularLocus A ω) := by
  refine isOpen_iff_forall_mem_open.mpr fun x ⟨ω', hω'⟩ ↦ ?_
  obtain ⟨U, hxU, hU⟩ := exists_mem_range_toGenericKaehler A x ω'
  exact ⟨U, fun y hy ↦ hω' ▸ hU y hy, U.isOpen, hxU⟩

lemma genericPoint_mem_regularLocus (ω : A.hom.KaehlerStalk (genericPoint A.left)) :
    genericPoint A.left ∈ regularLocus A ω :=
  ⟨ω, toGenericKaehler_genericPoint A ω⟩

end Over

namespace InvariantDifferential

variable {G : Over (Spec (.of k))} [GrpObj G] [IsAbelianVariety G]

/-- A differential that is invariant under the translation by `g` is regular at `y` if it is
regular at `y * g`. -/
lemma mem_regularLocus_of_translation (g : 𝟙_ (Over (Spec (.of k))) ⟶ G)
    {ω : G.hom.KaehlerStalk (genericPoint G.left)} (hω : translationPullback g ω = ω)
    {y : G.left} (hy : (translation g).left y ∈ Over.regularLocus G ω) :
    y ∈ Over.regularLocus G ω := by
  obtain ⟨ω', hω'⟩ := hy
  refine ⟨Over.kaehlerStalkMap (translation g) (specializes_refl _) ω', ?_⟩
  have h : (translation g).left (genericPoint G.left) ⤳ (translation g).left y :=
    (genericPoint_specializes y).map (translation g).left.continuous
  rw [← hω, ← hω', Over.toGenericKaehler_apply, Over.toGenericKaehler_apply,
    ← Over.kaehlerStalkMap_comp_of_eq (𝟙 G) (translation g) (translation g) (Category.id_comp _)
      _ _ h, ← Over.kaehlerStalkMap_comp_of_eq (translation g) (𝟙 G) (translation g)
      (Category.comp_id _) _ _ h]

variable [IsAlgClosed k]

/-- **Invariant differentials are regular everywhere.** -/
lemma regularLocus_eq_univ {ω : G.hom.KaehlerStalk (genericPoint G.left)}
    (hω : ω ∈ invariant G) : Over.regularLocus G ω = Set.univ := by
  have := LocallyOfFiniteType.jacobsonSpace G.hom
  by_contra hne
  obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints (Z := (Over.regularLocus G ω)ᶜ)
    (Set.nonempty_compl.mpr hne) (Over.isOpen_regularLocus G ω).isClosed_compl.isLocallyClosed
  obtain ⟨u, hu, huc⟩ := nonempty_inter_closedPoints ⟨_, Over.genericPoint_mem_regularLocus G ω⟩
    (Over.isOpen_regularLocus G ω).isLocallyClosed
  obtain ⟨g, hg⟩ := exists_translation_apply_eq G hyc huc
  exact hy (mem_regularLocus_of_translation g (hω g) (hg ▸ hu))

/-- The value at a point `x` of an invariant differential: the unique differential of the stalk
at `x` restricting to it at the generic point. -/
noncomputable def valueAt (x : G.left) : invariant G →ₗ[k] G.hom.KaehlerStalk x :=
  (LinearEquiv.ofInjective _ (Over.toGenericKaehler_injective G x)).symm.toLinearMap.comp
    (Submodule.inclusion fun ω hω ↦ show x ∈ Over.regularLocus G ω by
      rw [regularLocus_eq_univ hω]; trivial)

@[simp]
lemma toGenericKaehler_valueAt (x : G.left) (ω : invariant G) :
    Over.toGenericKaehler G x (valueAt x ω) = ω :=
  congrArg Subtype.val
    ((LinearEquiv.ofInjective _ (Over.toGenericKaehler_injective G x)).apply_symm_apply _)

lemma valueAt_genericPoint (ω : invariant G) : valueAt (genericPoint G.left) ω = ω :=
  (Over.toGenericKaehler_genericPoint G _).symm.trans (toGenericKaehler_valueAt _ ω)

lemma regular_specializes {x y : G.left} (h : (𝟙 G : G ⟶ G).left x ⤳ y) (ω : invariant G) :
    Over.kaehlerStalkMap (𝟙 G) h (valueAt y ω) = valueAt x ω :=
  Over.toGenericKaehler_injective G x (by
    rw [Over.toGenericKaehler_kaehlerStalkMap_id, toGenericKaehler_valueAt,
      toGenericKaehler_valueAt])

section pullback

variable {A A' : Over (Spec (.of k))}

/-- The pullback `φ^* ω` of an invariant differential `ω` along a morphism `φ : A ⟶ G` over `k`,
as a differential of the stalk of `A` at a point `a`. It is the pullback of the value of `ω` at
`φ a`, so `φ` need not be dominant. -/
noncomputable def pullbackAt (φ : A ⟶ G) (a : A.left) : invariant G →ₗ[k] A.hom.KaehlerStalk a :=
  (Over.kaehlerStalkLinearMap φ (specializes_refl _)).comp (valueAt (φ.left a))

lemma pullbackAt_apply (φ : A ⟶ G) (a : A.left) (ω : invariant G) :
    pullbackAt φ a ω = Over.kaehlerStalkMap φ (specializes_refl _) (valueAt (φ.left a) ω) :=
  rfl

/-- The pullback of the value of an invariant differential at any specialization of `φ a` is
`φ^* ω`. -/
lemma kaehlerStalkMap_valueAt (φ : A ⟶ G) {a : A.left} {y : G.left} (h : φ.left a ⤳ y)
    (ω : invariant G) : Over.kaehlerStalkMap φ h (valueAt y ω) = pullbackAt φ a ω := by
  rw [pullbackAt_apply, ← regular_specializes (x := φ.left a) h]
  exact Over.kaehlerStalkMap_comp_of_eq φ (𝟙 G) φ (Category.comp_id _) _ h h _

lemma kaehlerStalkMap_pullbackAt (f : A' ⟶ A) (φ : A ⟶ G) {a' : A'.left} {a : A.left}
    (h : f.left a' ⤳ a) (ω : invariant G) :
    Over.kaehlerStalkMap f h (pullbackAt φ a ω) = pullbackAt (f ≫ φ) a' ω := by
  have h' : (f ≫ φ).left a' ⤳ φ.left a := h.map φ.left.continuous
  rw [← kaehlerStalkMap_valueAt (f ≫ φ) h', pullbackAt_apply,
    Over.kaehlerStalkMap_comp_of_eq f φ (f ≫ φ) rfl h (specializes_refl _) h']

lemma pullbackAt_comp (f : A' ⟶ A) (φ : A ⟶ G) (a' : A'.left) (ω : invariant G) :
    pullbackAt (f ≫ φ) a' ω =
      Over.kaehlerStalkMap f (specializes_refl _) (pullbackAt φ (f.left a') ω) :=
  (kaehlerStalkMap_pullbackAt f φ _ ω).symm

lemma pullbackAt_id (x : G.left) (ω : invariant G) : pullbackAt (𝟙 G) x ω = valueAt x ω :=
  regular_specializes _ ω

lemma toGenericKaehler_pullbackAt [IsIntegral A.left] (φ : A ⟶ G) (a : A.left)
    (ω : invariant G) :
    Over.toGenericKaehler A a (pullbackAt φ a ω) = pullbackAt φ (genericPoint A.left) ω := by
  rw [Over.toGenericKaehler_apply, kaehlerStalkMap_pullbackAt, Category.id_comp]

/-- At a point that `φ` maps to the generic point, `φ^* ω` is the pullback of `ω` itself. -/
lemma pullbackAt_of_eq_genericPoint (φ : A ⟶ G) {a : A.left}
    (ha : φ.left a = genericPoint G.left) (ω : invariant G) :
    pullbackAt φ a ω = Over.kaehlerStalkMap φ (specializes_of_eq ha) ω := by
  rw [← kaehlerStalkMap_valueAt φ (specializes_of_eq ha), valueAt_genericPoint]

lemma pullbackAt_translation (g : 𝟙_ (Over (Spec (.of k))) ⟶ G) (x : G.left)
    (ω : invariant G) : pullbackAt (translation g) x ω = valueAt x ω :=
  Over.toGenericKaehler_injective G x (by
    rw [toGenericKaehler_pullbackAt, toGenericKaehler_valueAt,
      pullbackAt_of_eq_genericPoint _ (translation_genericPoint g)]
    exact ω.property g)

lemma pullbackAt_comp_translation (φ : A ⟶ G) (g : 𝟙_ (Over (Spec (.of k))) ⟶ G) (a : A.left)
    (ω : invariant G) : pullbackAt (φ ≫ translation g) a ω = pullbackAt φ a ω := by
  rw [pullbackAt_comp, pullbackAt_translation]
  rfl

instance (s : (𝟙_ (Over (Spec (.of k)))).left) :
    Subsingleton ((𝟙_ (Over (Spec (.of k)))).hom.KaehlerStalk s) := by
  let := (𝟙_ (Over (Spec (.of k)))).hom.stalkAlgebra s
  have : IsIso ((𝟙_ (Over (Spec (.of k)))).hom.stalkMap s) :=
    inferInstanceAs (IsIso (Scheme.Hom.stalkMap (𝟙 (Spec (.of k))) s))
  refine KaehlerDifferential.subsingleton_of_surjective k _ ?_
  rw [Scheme.Hom.stalkAlgebra_algebraMap_eq_comp, RingHom.coe_comp]
  exact (ConcreteCategory.bijective_of_isIso
    ((𝟙_ (Over (Spec (.of k)))).hom.stalkMap s)).2.comp (bijective_germ_top_Spec _).2

lemma pullbackAt_one (a : A.left) (ω : invariant G) : pullbackAt (1 : A ⟶ G) a ω = 0 := by
  rw [Hom.one_def, pullbackAt_comp, Subsingleton.elim (pullbackAt η[G] _ ω) 0, map_zero]

end pullback

section additive

variable (G)

omit [IsAlgClosed k] in
lemma mul_genericPoint : μ[G].left (genericPoint (G ⊗ G).left) = genericPoint G.left :=
  Over.left_genericPoint_of_comp_eq_id _ (s := ι₂ G) (by rw [MonObj.mul_eq_mul, ι₂_mul])

/-- A basis of `Ω[K⁄k]` consisting of invariant differentials. -/
noncomputable def invariantBasis :
    Module.Basis (Fin (dim G)) (G.left.presheaf.stalk (genericPoint G.left))
      (G.hom.KaehlerStalk (genericPoint G.left)) :=
  (exists_basis_mem_invariant G).choose

lemma invariantBasis_mem (i : Fin (dim G)) : invariantBasis G i ∈ invariant G :=
  (exists_basis_mem_invariant G).choose_spec i

/-- The elements of `invariantBasis G`, as invariant differentials. -/
noncomputable def invariantBasisElem (i : Fin (dim G)) : invariant G :=
  ⟨invariantBasis G i, invariantBasis_mem G i⟩

/-- The pullbacks of `invariantBasis G` along the two projections, at the generic point of
`G ⊗ G`. -/
noncomputable def familyProd :
    Fin (dim G) ⊕ Fin (dim G) → (G ⊗ G).hom.KaehlerStalk (genericPoint (G ⊗ G).left) :=
  Sum.elim
    (Over.kaehlerStalkMap (fst G G) (specializes_of_eq (Over.fst_genericPoint η[G])) ∘
      invariantBasis G)
    (Over.kaehlerStalkMap (snd G G) (specializes_of_eq (Over.snd_genericPoint η[G])) ∘
      invariantBasis G)

lemma familyProd_inl (i : Fin (dim G)) :
    familyProd G (Sum.inl i) =
      pullbackAt (fst G G) (genericPoint (G ⊗ G).left) (invariantBasisElem G i) :=
  by rw [pullbackAt_of_eq_genericPoint _ (Over.fst_genericPoint η[G])]; rfl

lemma familyProd_inr (i : Fin (dim G)) :
    familyProd G (Sum.inr i) =
      pullbackAt (snd G G) (genericPoint (G ⊗ G).left) (invariantBasisElem G i) :=
  by rw [pullbackAt_of_eq_genericPoint _ (Over.snd_genericPoint η[G])]; rfl

/-- The basis of `Ω[k(G × G)⁄k]` given by the pullbacks of `invariantBasis G` along the two
projections. -/
noncomputable def basisProd :
    Module.Basis (Fin (dim G) ⊕ Fin (dim G))
      ((G ⊗ G).left.presheaf.stalk (genericPoint (G ⊗ G).left))
      ((G ⊗ G).hom.KaehlerStalk (genericPoint (G ⊗ G).left)) :=
  basisOfTopLeSpanOfCardEqFinrank (familyProd G)
    (Scheme.Hom.top_le_span_kaehlerStalkMap G.hom G.hom (G ⊗ G).hom (fst G G).left
      (snd G G).left (Over.w _) (Over.w _) _ (essGenerates_stalkMap_pullback G.hom G.hom _)
      (specializes_of_eq (Over.fst_genericPoint η[G])) (Over.fst_genericPoint η[G])
      (specializes_of_eq (Over.snd_genericPoint η[G])) (Over.snd_genericPoint η[G])
      (invariantBasis G) (invariantBasis G))
    (by rw [finrank_eq₂, Fintype.card_sum, Fintype.card_fin])

lemma basisProd_apply (i : Fin (dim G) ⊕ Fin (dim G)) : basisProd G i = familyProd G i :=
  congrFun (coe_basisOfTopLeSpanOfCardEqFinrank (familyProd G) _ _) i

variable {G}

/-- Pullbacks of invariant differentials along morphisms commuting with translations are
invariant. -/
lemma translationPullback_pullbackAt (P : 𝟙_ (Over (Spec (.of k))) ⟶ G ⊗ G) (φ : G ⊗ G ⟶ G)
    (Q : 𝟙_ (Over (Spec (.of k))) ⟶ G) (e : translation P ≫ φ = φ ≫ translation Q)
    (ω : invariant G) :
    translationPullback P (pullbackAt φ (genericPoint (G ⊗ G).left) ω) =
      pullbackAt φ (genericPoint (G ⊗ G).left) ω :=
  (kaehlerStalkMap_pullbackAt _ φ _ ω).trans (by rw [e, pullbackAt_comp_translation])

lemma translationPullback_basisProd (P : 𝟙_ (Over (Spec (.of k))) ⟶ G ⊗ G)
    (i : Fin (dim G) ⊕ Fin (dim G)) : translationPullback P (basisProd G i) = basisProd G i := by
  rcases i with i | i
  · rw [basisProd_apply, familyProd_inl]
    exact translationPullback_pullbackAt P _ _ (translationIso_hom_comp (fst G G) P) _
  · rw [basisProd_apply, familyProd_inr]
    exact translationPullback_pullbackAt P _ _ (translationIso_hom_comp (snd G G) P) _

/-- At the generic point of `G × G`, `μ^* ω` differs from `pr₁^* ω + pr₂^* ω` by pullbacks of
invariant differentials along the projections. -/
lemma exists_pullbackAt_mul_genericPoint (ω : invariant G) : ∃ ω₁ ω₂ : invariant G,
    pullbackAt μ[G] (genericPoint (G ⊗ G).left) ω =
      pullbackAt (fst G G) (genericPoint (G ⊗ G).left) (ω + ω₁) +
        pullbackAt (snd G G) (genericPoint (G ⊗ G).left) (ω + ω₂) := by
  set d := pullbackAt μ[G] (genericPoint (G ⊗ G).left) ω -
    pullbackAt (fst G G) (genericPoint (G ⊗ G).left) ω -
      pullbackAt (snd G G) (genericPoint (G ⊗ G).left) ω with hd_def
  have hd (P : 𝟙_ (Over (Spec (.of k))) ⟶ G ⊗ G) : translationPullback P d = d := by
    simp only [d, map_sub, translationPullback_pullbackAt P _ _ (translationIso_hom_comp μ[G] P),
      translationPullback_pullbackAt P _ _ (translationIso_hom_comp (fst G G) P),
      translationPullback_pullbackAt P _ _ (translationIso_hom_comp (snd G G) P)]
  have hc (j) : ∃ c : k,
      @algebraMap k _ _ _ ((G ⊗ G).hom.stalkAlgebra (genericPoint (G ⊗ G).left)) c =
        (basisProd G).repr d j :=
    exists_algebraMap_eq_of_forall_translationFun_eq (G ⊗ G) _ fun P ↦
      (basisProd G).map_repr_eq_of_semilinear (translationPullback P)
        (translationPullback_basisProd P) (hd P) j
  choose c hc using hc
  refine ⟨∑ i, c (Sum.inl i) • invariantBasisElem G i, ∑ i, c (Sum.inr i) • invariantBasisElem G i,
    ?_⟩
  have h : d = ∑ j, c j • basisProd G j := by
    conv_lhs => rw [← (basisProd G).sum_repr d]
    simp only [← hc, Scheme.Hom.kaehlerStalk_smul_def]
  rw [map_add, map_add, add_add_add_comm, ← sub_eq_iff_eq_add', ← sub_sub]
  rw [← hd_def]
  rw [h, Fintype.sum_sum_type]
  simp only [map_sum, map_smul, basisProd_apply, familyProd_inl, familyProd_inr]

/-- At every point of `G × G`, `μ^* ω` differs from `pr₁^* ω + pr₂^* ω` by pullbacks of
invariant differentials along the projections; hence the same holds after pulling back along
any `lift φ ψ`. -/
lemma exists_pullbackAt_mul (ω : invariant G) : ∃ ω₁ ω₂ : invariant G,
    ∀ {A : Over (Spec (.of k))} (φ ψ : A ⟶ G) (a : A.left),
      pullbackAt (φ * ψ) a ω = pullbackAt φ a (ω + ω₁) + pullbackAt ψ a (ω + ω₂) := by
  obtain ⟨ω₁, ω₂, h⟩ := exists_pullbackAt_mul_genericPoint ω
  have hz (z : (G ⊗ G).left) : pullbackAt μ[G] z ω =
      pullbackAt (fst G G) z (ω + ω₁) + pullbackAt (snd G G) z (ω + ω₂) :=
    Over.toGenericKaehler_injective (G ⊗ G) z (by
      rw [map_add, toGenericKaehler_pullbackAt, toGenericKaehler_pullbackAt,
        toGenericKaehler_pullbackAt, h])
  refine ⟨ω₁, ω₂, fun φ ψ a ↦ ?_⟩
  rw [Hom.mul_def, pullbackAt_comp, hz, map_add, kaehlerStalkMap_pullbackAt,
    kaehlerStalkMap_pullbackAt, lift_fst, lift_snd]

/-- **Invariant differentials are additive**: `(φ * ψ)^* ω = φ^* ω + ψ^* ω` at every point, for
morphisms `φ ψ : A ⟶ G` over `k`. This is the identity `μ^* ω = pr₁^* ω + pr₂^* ω` pulled back
along `lift φ ψ`. -/
theorem pullbackAt_mul {A : Over (Spec (.of k))} (φ ψ : A ⟶ G) (a : A.left) (ω : invariant G) :
    pullbackAt (φ * ψ) a ω = pullbackAt φ a ω + pullbackAt ψ a ω := by
  obtain ⟨ω₁, ω₂, h⟩ := exists_pullbackAt_mul ω
  have h₁ : ω₁ = 0 := by
    have := h (𝟙 G) 1 (genericPoint G.left)
    rw [_root_.mul_one, pullbackAt_one, add_zero, pullbackAt_id, pullbackAt_id,
      valueAt_genericPoint, valueAt_genericPoint] at this
    exact add_eq_left.mp (Subtype.ext this.symm)
  have h₂ : ω₂ = 0 := by
    have := h 1 (𝟙 G) (genericPoint G.left)
    rw [_root_.one_mul, pullbackAt_one, zero_add, pullbackAt_id, pullbackAt_id,
      valueAt_genericPoint, valueAt_genericPoint] at this
    exact add_eq_left.mp (Subtype.ext this.symm)
  simpa [h₁, h₂] using h φ ψ a

theorem pullbackAt_inv {A : Over (Spec (.of k))} (φ : A ⟶ G) (a : A.left) (ω : invariant G) :
    pullbackAt φ⁻¹ a ω = -pullbackAt φ a ω := by
  have := pullbackAt_mul φ φ⁻¹ a ω
  rw [_root_.mul_inv_cancel, pullbackAt_one] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

end additive

end InvariantDifferential

end AlgebraicGeometry
