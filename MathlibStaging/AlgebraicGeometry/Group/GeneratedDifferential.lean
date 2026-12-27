/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.Group.InvariantDifferentialPullback
public import MathlibStaging.AlgebraicGeometry.AlgClosed.Albanese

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

## Main results

* `AlgebraicGeometry.InvariantDifferential.injective_pullbackAt_of_isGenerating`: generating
  morphisms pull back invariant differentials injectively.
* `AlgebraicGeometry.InvariantDifferential.finrank_pullbackSpan_of_isGenerating`: for a
  generating `g : U ⟶ B`, `dim_k V(g) = dim B`.
* `AlgebraicGeometry.Over.exists_isAlbaneseHom_of_finiteDimensional_regularForms`: since `V(g)`
  consists of differentials regular at every point of `U`, an Albanese morphism exists as soon as
  these regular differentials form a finite-dimensional space.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GrpObj

namespace AlgebraicGeometry

universe u

variable {k : Type u} [Field k]

namespace Over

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

end Over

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

/-- **The dimension bound.** If `g : U ⟶ B` generates the abelian variety `B` over an
algebraically closed field of characteristic zero, the `k`-span `V(g) ⊆ Ω[k(U)⁄k]` of the
pullbacks `g^* ω` of invariant differentials has dimension `dim B`. -/
theorem finrank_pullbackSpan_of_isGenerating (hg : Over.IsGenerating g) :
    (Module.finrank k (pullbackSpan g) : WithBot ℕ∞) = topologicalKrullDim B.left := by
  rw [pullbackSpan, LinearMap.finrank_range_of_inj (injective_pullbackAt_of_isGenerating g hg),
    finrank_invariant]

/-- If `g : U ⟶ B` generates `B`, then `dim B ≤ dim_k V(g)`. -/
theorem topologicalKrullDim_le_finrank_pullbackSpan (hg : Over.IsGenerating g) :
    topologicalKrullDim B.left ≤ Module.finrank k (pullbackSpan g) :=
  (finrank_pullbackSpan_of_isGenerating g hg).ge

omit [LocallyOfFiniteType U.hom] [QuasiCompact U.hom] [CharZero k] in
/-- The pullbacks `g^* ω` are regular at every point of `U`. -/
lemma pullbackSpan_le_regularForms : pullbackSpan g ≤ Over.regularForms U := by
  rintro _ ⟨ω, rfl⟩
  exact Submodule.mem_iInf _ |>.mpr fun x ↦ ⟨pullbackAt g x ω, toGenericKaehler_pullbackAt g x ω⟩

/-- If the space of differentials of `U` regular at every point is finite-dimensional, it bounds
the dimension of every abelian variety generated by a morphism from `U`. -/
theorem topologicalKrullDim_le_finrank_regularForms [FiniteDimensional k (Over.regularForms U)]
    (hg : Over.IsGenerating g) :
    topologicalKrullDim B.left ≤ Module.finrank k (Over.regularForms U) :=
  (topologicalKrullDim_le_finrank_pullbackSpan g hg).trans
    (by exact_mod_cast Submodule.finrank_mono (pullbackSpan_le_regularForms g))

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

end AlgebraicGeometry
