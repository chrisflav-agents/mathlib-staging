/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.Group.InvariantDifferentialPullback
public import MathlibStaging.AlgebraicGeometry.AlgClosed.MaximalIsogeny

/-!
# Invariant differentials pulled back along generating morphisms

Let `B` be an abelian variety over an algebraically closed field `k` of characteristic zero and
let `g : U ⟶ B` be a morphism from a geometrically integral scheme of finite type over `k` that
generates `B`. Pulling back invariant differentials of `B` along `g` at the generic point of `U`
is injective, so the `k`-span `V(g) ⊆ Ω[k(U)⁄k]` of the pullbacks `g^* ω` has dimension `dim B`.

The proof uses neither finiteness of global differentials nor dominance of `g`: if `g^* ω = 0`,
then additivity of invariant differentials gives `s^* ω = Σ (pr_{xᵢ}^* g^* ω - pr_{yᵢ}^* g^* ω) = 0`
for the morphism `s = sumDiffHom g N : (U × U)ᴺ⁺¹ ⟶ B`, `(xᵢ, yᵢ) ↦ Σ (g xᵢ - g yᵢ)`. Since `g`
generates `B`, `s` is dominant, and in characteristic zero dominant morphisms pull back
differentials of function fields injectively, so `ω = 0`.

Only this last step uses the characteristic. In every characteristic, a morphism pulling back
invariant differentials injectively bounds `dim B` by the dimension of the space of regular
differentials of `U`, and every generating morphism factors through an isogeny-maximal one by an
isogeny (`AlgebraicGeometry.Over.IsGenerating.exists_isIsogenyMaximal`). So an Albanese morphism
exists in every characteristic once the regular differentials are finite-dimensional and
isogeny-maximal generating morphisms pull back invariant differentials injectively, which is
Serre's Théorème 3 (Séminaire Chevalley 1958/59, exposé 10) for normal `U`.

## Main results

* `AlgebraicGeometry.InvariantDifferential.injective_pullbackAt_of_isGenerating`: generating
  morphisms pull back invariant differentials injectively.
* `AlgebraicGeometry.InvariantDifferential.finrank_pullbackSpan_of_isGenerating`: for a
  generating `g : U ⟶ B`, `dim_k V(g) = dim B`.
* `AlgebraicGeometry.Over.exists_isAlbaneseHom_of_finiteDimensional_regularForms`: since `V(g)`
  consists of differentials regular at every point of `U`, an Albanese morphism exists as soon as
  these regular differentials form a finite-dimensional space.
* `AlgebraicGeometry.Over.exists_isAlbaneseHom_of_finiteDimensional_regularForms_of_injective`:
  the same in every characteristic, assuming that isogeny-maximal generating morphisms pull back
  invariant differentials injectively.
* `AlgebraicGeometry.Over.exists_isAlbaneseHom_of_charts`: in particular, an Albanese morphism
  exists when `U` has two affine opens integral over two standard charts of projective space;
  `AlgebraicGeometry.Over.exists_isAlbaneseHom_of_charts_of_isSeparable` is the version in every
  characteristic, given separability and injectivity of the pullback of invariant differentials.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GrpObj

namespace AlgebraicGeometry

universe u

variable {k : Type u} [Field k]

namespace InvariantDifferential

variable {U B : Over (Spec (.of k))} [GrpObj B] [IsAbelianVariety B] [IsAlgClosed k]

lemma pullbackAt_comp_eq_zero {A A' : Over (Spec (.of k))} (f : A' ⟶ A) (φ : A ⟶ B)
    {a' : A'.left} {a : A.left} (e : f.left a' = a) {ω : invariant B}
    (h : pullbackAt φ a ω = 0) : pullbackAt (f ≫ φ) a' ω = 0 := by
  rw [← kaehlerStalkMap_pullbackAt f φ (specializes_of_eq e), h, map_zero]

variable [GeometricallyIntegral U.hom] [LocallyOfFiniteType U.hom] [QuasiCompact U.hom]
  (g : U ⟶ B)

/-- If `g^* ω` vanishes at the generic point, so does the pullback of `ω` along every
`sumDiffHom g n`, by additivity of invariant differentials. -/
lemma pullbackAt_sumDiffHom_eq_zero {ω : invariant B}
    (hω : pullbackAt g (genericPoint U.left) ω = 0) (n : ℕ) :
    pullbackAt (Over.sumDiffHom g n) (genericPoint (Over.diffSource U n).left) ω = 0 := by
  obtain ⟨u⟩ := Over.nonempty_point U
  have hdiff : pullbackAt (Over.diffHom g) (genericPoint (U ⊗ U).left) ω = 0 := by
    rw [Over.diffHom, pullbackAt_mul, pullbackAt_inv,
      pullbackAt_comp_eq_zero _ g (Over.fst_genericPoint u) hω,
      pullbackAt_comp_eq_zero _ g (Over.snd_genericPoint u) hω, neg_zero, add_zero]
  induction n with
  | zero => exact hdiff
  | succ n ih =>
    obtain ⟨w⟩ := Over.nonempty_point (Over.diffSource U n)
    rw [Over.sumDiffHom_succ, pullbackAt_mul,
      pullbackAt_comp_eq_zero _ _ (Over.fst_genericPoint (lift u u)) ih,
      pullbackAt_comp_eq_zero _ _ (Over.snd_genericPoint w) hdiff, add_zero]

variable [CharZero k]

/-- **Generating morphisms pull back invariant differentials injectively.** For a morphism
`g : U ⟶ B` generating the abelian variety `B` over an algebraically closed field of
characteristic zero, `ω ↦ g^* ω ∈ Ω[k(U)⁄k]` is injective on invariant differentials. -/
theorem injective_pullbackAt_of_isGenerating (hg : Over.IsGenerating g) :
    Function.Injective (pullbackAt g (genericPoint U.left)) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro ω hω
  have := hg.isDominant_sumDiffHom
  have h := pullbackAt_sumDiffHom_eq_zero g hω (Over.generatedIndex g)
  rw [pullbackAt_of_eq_genericPoint _
    (Over.sumDiffHom g (Over.generatedIndex g)).left.genericPoint_eq_of_isDominant] at h
  have hinj := Scheme.Hom.functionField_kaehlerMap_injective (Over.diffSource U _).hom B.hom
    (Over.sumDiffHom g (Over.generatedIndex g)).left (Over.w _)
  exact Subtype.ext (hinj (h.trans (map_zero _).symm))

/-- The `k`-span `V(g) ⊆ Ω[k(U)⁄k]` of the pullbacks `g^* ω` of the invariant differentials `ω`
of `B` along `g : U ⟶ B`, at the generic point of `U`. -/
noncomputable def pullbackSpan : Submodule k (U.hom.KaehlerStalk (genericPoint U.left)) :=
  LinearMap.range (pullbackAt g (genericPoint U.left))

instance : FiniteDimensional k (pullbackSpan g) :=
  LinearMap.finiteDimensional_range _

omit [LocallyOfFiniteType U.hom] [QuasiCompact U.hom] [CharZero k] in
/-- If `g : U ⟶ B` pulls back invariant differentials injectively, the `k`-span
`V(g) ⊆ Ω[k(U)⁄k]` of the pullbacks `g^* ω` has dimension `dim B`. -/
theorem finrank_pullbackSpan_of_injective
    (hg : Function.Injective (pullbackAt g (genericPoint U.left))) :
    (Module.finrank k (pullbackSpan g) : WithBot ℕ∞) = topologicalKrullDim B.left := by
  rw [pullbackSpan, LinearMap.finrank_range_of_inj hg, finrank_invariant]

/-- **The dimension bound.** If `g : U ⟶ B` generates the abelian variety `B` over an
algebraically closed field of characteristic zero, the `k`-span `V(g) ⊆ Ω[k(U)⁄k]` of the
pullbacks `g^* ω` of invariant differentials has dimension `dim B`. -/
theorem finrank_pullbackSpan_of_isGenerating (hg : Over.IsGenerating g) :
    (Module.finrank k (pullbackSpan g) : WithBot ℕ∞) = topologicalKrullDim B.left :=
  finrank_pullbackSpan_of_injective g (injective_pullbackAt_of_isGenerating g hg)

/-- If `g : U ⟶ B` generates `B`, then `dim B ≤ dim_k V(g)`. -/
theorem topologicalKrullDim_le_finrank_pullbackSpan (hg : Over.IsGenerating g) :
    topologicalKrullDim B.left ≤ Module.finrank k (pullbackSpan g) :=
  (finrank_pullbackSpan_of_isGenerating g hg).ge

omit [LocallyOfFiniteType U.hom] [QuasiCompact U.hom] [CharZero k] in
/-- The pullbacks `g^* ω` are regular at every point of `U`. -/
lemma pullbackSpan_le_regularForms : pullbackSpan g ≤ Over.regularForms U := by
  rintro _ ⟨ω, rfl⟩
  exact Submodule.mem_iInf _ |>.mpr fun x ↦ ⟨pullbackAt g x ω, toGenericKaehler_pullbackAt g x ω⟩

omit [LocallyOfFiniteType U.hom] [QuasiCompact U.hom] [CharZero k] in
/-- If the space of differentials of `U` regular at every point is finite-dimensional, it bounds
the dimension of `B` for every morphism `g : U ⟶ B` pulling back invariant differentials
injectively. -/
theorem topologicalKrullDim_le_finrank_regularForms_of_injective
    [FiniteDimensional k (Over.regularForms U)]
    (hg : Function.Injective (pullbackAt g (genericPoint U.left))) :
    topologicalKrullDim B.left ≤ Module.finrank k (Over.regularForms U) :=
  (finrank_pullbackSpan_of_injective g hg).ge.trans
    (by exact_mod_cast Submodule.finrank_mono (pullbackSpan_le_regularForms g))

/-- If the space of differentials of `U` regular at every point is finite-dimensional, it bounds
the dimension of every abelian variety generated by a morphism from `U`. -/
theorem topologicalKrullDim_le_finrank_regularForms [FiniteDimensional k (Over.regularForms U)]
    (hg : Over.IsGenerating g) :
    topologicalKrullDim B.left ≤ Module.finrank k (Over.regularForms U) :=
  topologicalKrullDim_le_finrank_regularForms_of_injective g
    (injective_pullbackAt_of_isGenerating g hg)

end InvariantDifferential

/-- **Albanese morphisms from finite-dimensional regular differentials.** Over an algebraically
closed field of characteristic zero, a geometrically integral scheme `X` of finite type whose
differentials regular at every point form a finite-dimensional space has an Albanese morphism.
For `X` smooth and proper, these differentials are `Γ(X, Ω¹_{X/k})` (not formalized: mathlib has no
sheaf `Ω¹_{X/k}`), which is finite-dimensional by the finiteness of cohomology of coherent
sheaves. -/
theorem Over.exists_isAlbaneseHom_of_finiteDimensional_regularForms (X : Over (Spec (.of k)))
    [GeometricallyIntegral X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsAlgClosed k] [CharZero k] [FiniteDimensional k (Over.regularForms X)] :
    ∃ (A : Over (Spec (.of k))) (_ : GrpObj A) (α : X ⟶ A), IsAlbaneseHom α :=
  exists_isAlbaneseHom_of_forall_topologicalKrullDim_le X ⟨_, fun _ _ _ g hg ↦
    InvariantDifferential.topologicalKrullDim_le_finrank_regularForms g hg⟩

/-- **Albanese morphisms from finite-dimensional regular differentials, in every characteristic.**
Over an algebraically closed field, a geometrically integral scheme `X` of finite type whose
differentials regular at every point form a finite-dimensional space has an Albanese morphism,
provided that isogeny-maximal generating morphisms `γ : X ⟶ C` pull back invariant differentials
injectively. Every generating `g : X ⟶ B` factors as `γ ≫ q` with `γ` isogeny-maximal and `q` an
isogeny (`AlgebraicGeometry.Over.IsGenerating.exists_isIsogenyMaximal`), so
`dim B = dim C ≤ dim_k Ω¹_reg(X)`. In characteristic zero the hypothesis holds for all generating
morphisms (`AlgebraicGeometry.InvariantDifferential.injective_pullbackAt_of_isGenerating`); in
characteristic `p` it holds for normal `X` by Serre's Théorème 3 (Séminaire Chevalley 1958/59,
exposé 10), which is not formalized. -/
theorem Over.exists_isAlbaneseHom_of_finiteDimensional_regularForms_of_injective
    (X : Over (Spec (.of k))) [GeometricallyIntegral X.hom] [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsAlgClosed k] [FiniteDimensional k (Over.regularForms X)]
    (hinj : ∀ (C : Over (Spec (.of k))) [GrpObj C] [IsAbelianVariety C] (γ : X ⟶ C),
      Over.IsIsogenyMaximal γ →
        Function.Injective (InvariantDifferential.pullbackAt γ (genericPoint X.left))) :
    ∃ (A : Over (Spec (.of k))) (_ : GrpObj A) (α : X ⟶ A), IsAlbaneseHom α := by
  refine exists_isAlbaneseHom_of_forall_topologicalKrullDim_le X
    ⟨Module.finrank k (Over.regularForms X), fun B _ _ g hg ↦ ?_⟩
  obtain ⟨C, _, _, γ, q, _, _, hγ, -, hC⟩ := hg.exists_isIsogenyMaximal
  rw [← hC]
  exact InvariantDifferential.topologicalKrullDim_le_finrank_regularForms_of_injective γ
    (hinj C γ hγ)

/-- **Albanese morphisms from a dominant cover.** Over an algebraically closed field, let
`ν : X' ⟶ X` be a dominant morphism of geometrically integral schemes of finite type, e.g. the
normalization of `X`. If the differentials of `X'` regular at every point form a finite-dimensional
space and isogeny-maximal generating morphisms `γ : X' ⟶ C` pull back invariant differentials
injectively, then `X` has an Albanese morphism: for `g : X ⟶ B` generating, `ν ≫ g` generates
`B` (`AlgebraicGeometry.Over.IsGenerating.comp_of_isDominant`), so `dim B ≤ dim_k Ω¹_reg(X')`.
Serre's Théorème 3 gives the injectivity for normal `X'`, which is why `X'` is the normalization
of `X` in characteristic `p`. -/
theorem Over.exists_isAlbaneseHom_of_isDominant_of_injective (X : Over (Spec (.of k)))
    [GeometricallyIntegral X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsAlgClosed k] {X' : Over (Spec (.of k))} [GeometricallyIntegral X'.hom]
    [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom] (ν : X' ⟶ X) [IsDominant ν.left]
    [FiniteDimensional k (Over.regularForms X')]
    (hinj : ∀ (C : Over (Spec (.of k))) [GrpObj C] [IsAbelianVariety C] (γ : X' ⟶ C),
      Over.IsIsogenyMaximal γ →
        Function.Injective (InvariantDifferential.pullbackAt γ (genericPoint X'.left))) :
    ∃ (A : Over (Spec (.of k))) (_ : GrpObj A) (α : X ⟶ A), IsAlbaneseHom α := by
  refine exists_isAlbaneseHom_of_forall_topologicalKrullDim_le X
    ⟨Module.finrank k (Over.regularForms X'), fun B _ _ g hg ↦ ?_⟩
  obtain ⟨C, _, _, γ, q, _, _, hγ, -, hC⟩ := (hg.comp_of_isDominant ν).exists_isIsogenyMaximal
  rw [← hC]
  exact InvariantDifferential.topologicalKrullDim_le_finrank_regularForms_of_injective γ
    (hinj C γ hγ)

/-- **Albanese morphisms from two separable integral charts.** Over an algebraically closed
field of any characteristic, let `X` be geometrically integral of finite type with two nonempty
affine opens whose rings of sections are integral over the coordinate rings `k[u]` and
`k[chartCoord u i₀]` of two standard charts of projective space, with `k(X)` finite and separable
over `k(u)`. If isogeny-maximal generating morphisms out of `X` pull back invariant differentials
injectively, then `X` has an Albanese morphism. -/
theorem Over.exists_isAlbaneseHom_of_charts_of_isSeparable (X : Over (Spec (.of k)))
    [GeometricallyIntegral X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsAlgClosed k] {σ : Type*} [Finite σ] [DecidableEq σ]
    (u : σ → X.left.functionField) (i₀ : σ) {U₀ U₁ : X.left.Opens} (hU₀ : IsAffineOpen U₀)
    (hU₁ : IsAffineOpen U₁) (hξ₀ : genericPoint X.left ∈ U₀) (hξ₁ : genericPoint X.left ∈ U₁)
    (hinj : ∀ (C : Over (Spec (.of k))) [GrpObj C] [IsAbelianVariety C] (γ : X ⟶ C),
      Over.IsIsogenyMaximal γ →
        Function.Injective (InvariantDifferential.pullbackAt γ (genericPoint X.left))) :
    letI := X.hom.stalkAlgebra (genericPoint X.left)
    AlgebraicIndependent k u →
    FiniteDimensional (IntermediateField.adjoin k (Set.range u)) X.left.functionField →
    Algebra.IsSeparable (IntermediateField.adjoin k (Set.range u)) X.left.functionField →
    (∀ s, _root_.IsIntegral (Algebra.adjoin k (Set.range u)) (X.left.presheaf.germ U₀ _ hξ₀ s)) →
    (∀ s, _root_.IsIntegral (Algebra.adjoin k (Set.range (chartCoord u i₀)))
      (X.left.presheaf.germ U₁ _ hξ₁ s)) →
    ∃ (A : Over (Spec (.of k))) (_ : GrpObj A) (α : X ⟶ A), IsAlbaneseHom α := by
  let := X.hom.stalkAlgebra (genericPoint X.left)
  intro hu _ hsep h₀ h₁
  have : FiniteDimensional k (Over.regularForms X) :=
    Over.finiteDimensional_regularForms_of_charts X u i₀ hU₀ hU₁ hξ₀ hξ₁ hu ‹_› hsep h₀ h₁
  exact Over.exists_isAlbaneseHom_of_finiteDimensional_regularForms_of_injective X hinj

/-- **Albanese morphisms from two integral charts.** Over an algebraically closed field of
characteristic zero, a geometrically integral scheme `X` of finite type with two nonempty affine
opens whose rings of sections are integral over the coordinate rings `k[u]` and
`k[chartCoord u i₀]` of two standard charts of projective space (with `k(X)` finite over `k(u)`)
has an Albanese morphism. For a projective variety, a finite linear projection to projective
space provides such charts. In positive characteristic, see
`AlgebraicGeometry.Over.exists_isAlbaneseHom_of_charts_of_isSeparable`. -/
theorem Over.exists_isAlbaneseHom_of_charts (X : Over (Spec (.of k)))
    [GeometricallyIntegral X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsAlgClosed k] [CharZero k] {σ : Type*} [Finite σ] [DecidableEq σ]
    (u : σ → X.left.functionField) (i₀ : σ) {U₀ U₁ : X.left.Opens} (hU₀ : IsAffineOpen U₀)
    (hU₁ : IsAffineOpen U₁) (hξ₀ : genericPoint X.left ∈ U₀) (hξ₁ : genericPoint X.left ∈ U₁) :
    letI := X.hom.stalkAlgebra (genericPoint X.left)
    AlgebraicIndependent k u →
    FiniteDimensional (IntermediateField.adjoin k (Set.range u)) X.left.functionField →
    (∀ s, _root_.IsIntegral (Algebra.adjoin k (Set.range u)) (X.left.presheaf.germ U₀ _ hξ₀ s)) →
    (∀ s, _root_.IsIntegral (Algebra.adjoin k (Set.range (chartCoord u i₀)))
      (X.left.presheaf.germ U₁ _ hξ₁ s)) →
    ∃ (A : Over (Spec (.of k))) (_ : GrpObj A) (α : X ⟶ A), IsAlbaneseHom α := by
  let := X.hom.stalkAlgebra (genericPoint X.left)
  intro hu _ h₀ h₁
  have : FiniteDimensional k (Over.regularForms X) :=
    Over.finiteDimensional_regularForms_of_charts X u i₀ hU₀ hU₁ hξ₀ hξ₁ hu ‹_›
      (Algebra.IsSeparable.of_integral _ _) h₀ h₁
  exact Over.exists_isAlbaneseHom_of_finiteDimensional_regularForms X

end AlgebraicGeometry
