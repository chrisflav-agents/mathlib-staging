/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.AlgClosed.AlbaneseGalois
public import MathlibStaging.AlgebraicGeometry.Group.FiniteGaloisLimit
public import MathlibStaging.AlgebraicGeometry.ProjectiveSpectrum.AlbaneseCharP

/-!
# Base change of the Albanese variety along Galois extensions

Let `Ω/K` be a Galois extension, for example `k̄/k` for a perfect field `k`. If `X_L` has an
Albanese cocycle for every finite Galois subextension `L`, then the base change to `Ω` of an
Albanese cocycle of `X` is an Albanese cocycle of `X_Ω`
(`AlgebraicGeometry.IsAlbaneseCocycle.pullback_of_forall_finiteGaloisIntermediateField`).

A cocycle `ε : X_Ω ⊗ X_Ω ⟶ B` into an abelian variety comes from a cocycle `ε_L` over a finite
Galois subextension `L` (`AlgebraicGeometry.Over.exists_isCocycle_of_isGalois`), which factors
through the Albanese cocycle of `X_L`, the base change of the one of `X`
(`AlgebraicGeometry.IsAlbaneseCocycle.pullback_of_isGalois`). Uniqueness holds since the base
change of an Albanese cocycle is generating.

For `Ω` algebraically closed and `X_Ω` projective, this applies to every `X_L`, in every
characteristic (by Serre's criterion in characteristic `p`). Then the base change to `Ω` of the
Albanese morphism of `X` (with a rational point) is the Albanese morphism of `X_Ω`, and the base
change of the Albanese torsor `α : X ⟶ P` is the Albanese torsor of `X_Ω`, which is `A_Ω` itself,
by an isomorphism `P_Ω ≅ A_Ω` turning `α_Ω` into an Albanese morphism.

## Main results

* `AlgebraicGeometry.IsAlbaneseCocycle.pullback_of_forall_finiteGaloisIntermediateField`: base
  change of Albanese cocycles to `Ω`, if every `X_L` has an Albanese cocycle.
* `AlgebraicGeometry.IsAlbaneseCocycle.pullback_of_isAlgClosed_of_pullback_iso_proj`: the same in
  every characteristic, for `Ω` algebraically closed and `X_Ω` projective.
* `AlgebraicGeometry.IsAlbaneseCocycle.pullback_of_iso_proj`: the same in every characteristic,
  for any Galois `Ω/K` (e.g. a separable closure of an imperfect `K`) and `X` projective over `K`.
* `AlgebraicGeometry.IsAlbaneseCocycle.isAlbaneseHom_pullback_of_isAlgClosed_of_pullback_iso_proj`
  and `IsAlbaneseCocycle.isAlbaneseTorsor_pullback_of_isAlgClosed_of_pullback_iso_proj` (in the
  same namespace): base change of the Albanese morphism and of the Albanese torsor to `Ω`.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
  Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry

open FiniteGaloisIntermediateField

variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω] {X : Over (Spec (.of K))}

/-- **Base change of the Albanese variety along Galois extensions.** Let `Ω/K` be a Galois
extension such that `X_L` has an Albanese cocycle for every finite Galois subextension `L`. Then
the base change `δ_Ω` of an Albanese cocycle `δ : X ⊗ X ⟶ A` of `X` is an Albanese cocycle of
`X_Ω`. -/
theorem IsAlbaneseCocycle.pullback_of_forall_finiteGaloisIntermediateField
    [GeometricallyIntegral X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    {A : Over (Spec (.of K))} [GrpObj A] {δ : X ⊗ X ⟶ A}
    (hδ : IsAlbaneseCocycle δ)
    (hL : ∀ L : FiniteGaloisIntermediateField K Ω, ∃ (A' : Over (Spec (.of L))) (_ : GrpObj A')
      (δ' : (Over.pullback (specToBase L)).obj X ⊗ (Over.pullback (specToBase L)).obj X ⟶ A'),
        IsAlbaneseCocycle δ') :
    IsAlbaneseCocycle
      (Functor.LaxMonoidal.μ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))) X X ≫
        (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).map δ) := by
  have := hδ.isAbelianVariety
  -- `X` is quasi-separated, being of finite type over a field.
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have := QuasiCompact.compactSpace_of_compactSpace X.hom
  refine ⟨inferInstance, hδ.isCocycle.pullback _, fun B _ _ ε hε ↦ ?_⟩
  obtain ⟨L, B', _, e, ε', hAV, he, hε', hc⟩ := Over.exists_isCocycle_of_isGalois X B ε hε
  have := hAV
  obtain ⟨A', _, δ', hδ'⟩ := hL L.unop
  obtain ⟨φL, ⟨hφL, hφLε⟩, -⟩ := (hδ.pullback_of_isGalois hδ').existsUnique B' ε' hε'
  let 𝔅L := Over.pullback (specToBase L.unop)
  let 𝔅Ω := Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))
  let Pₗ := Over.pullback (X := Spec (.of Ω)) ((specCone K Ω).π.app L)
  let ξ := specPullbackIso L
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

/-- **Base change of the Albanese variety to an algebraic closure.** Let `K` be a field, `Ω` an
algebraically closed Galois extension of `K` (an algebraic closure, if `K` is perfect), and `X`
geometrically integral of finite type over `K` such that `X_Ω` is
isomorphic to `Proj S` for a graded domain `S` of finite type over `Ω` generated in degree `1`.
Then the base change `δ_Ω` of an Albanese cocycle `δ` of `X` is an Albanese cocycle of `X_Ω`. -/
theorem IsAlbaneseCocycle.pullback_of_isAlgClosed_of_pullback_iso_proj [IsAlgClosed Ω]
    [GeometricallyIntegral X.hom] [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] {S : Type u} [CommRing S] [Algebra Ω S]
    {𝒜 : ℕ → Submodule Ω S} [GradedAlgebra 𝒜] [IsDomain S] [Algebra.FiniteType Ω S]
    (h𝒜 : Algebra.adjoin Ω (𝒜 1 : Set S) = ⊤)
    (e : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).obj X ≅ Proj.over 𝒜)
    {A : Over (Spec (.of K))} [GrpObj A] {δ : X ⊗ X ⟶ A} (hδ : IsAlbaneseCocycle δ) :
    IsAlbaneseCocycle
      (Functor.LaxMonoidal.μ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))) X X ≫
        (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).map δ) := by
  refine hδ.pullback_of_forall_finiteGaloisIntermediateField fun L ↦ ?_
  have : GeometricallyIntegral ((Over.pullback (specToBase L)).obj X).hom :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd X.hom _))
  have : LocallyOfFiniteType ((Over.pullback (specToBase L)).obj X).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd X.hom _))
  have : QuasiCompact ((Over.pullback (specToBase L)).obj X).hom :=
    inferInstanceAs (QuasiCompact (pullback.snd X.hom _))
  exact Over.exists_isAlbaneseCocycle_of_pullback_iso_proj_of_isAlgClosed 𝒜
    ((specCone K Ω).π.app (Opposite.op L)) _ h𝒜
    ((specPullbackIso (Opposite.op L)).app X ≪≫ e)

/-- **Base change of the Albanese variety of a projective variety along Galois extensions.** Let
`X` be a geometrically integral scheme of finite type over `K`, isomorphic over `K` to `Proj S` for
a graded domain `S` of finite type over `K` generated in degree `1`, and `Ω/K` a Galois extension,
for example a separable closure of `K`. Then the base change `δ_Ω` of an Albanese cocycle of `X` is
an Albanese cocycle of `X_Ω`, in every characteristic and for every (possibly imperfect) `K`: every
`X_L` is projective (`AlgebraicGeometry.Proj.pullbackOverIso`), so it has an Albanese cocycle. -/
theorem IsAlbaneseCocycle.pullback_of_iso_proj [GeometricallyIntegral X.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] {S : Type u} [CommRing S] [Algebra K S]
    {𝒜 : ℕ → Submodule K S} [GradedAlgebra 𝒜] [IsDomain S] [Algebra.FiniteType K S]
    (h𝒜 : Algebra.adjoin K (𝒜 1 : Set S) = ⊤) (e : X ≅ Proj.over 𝒜)
    {A : Over (Spec (.of K))} [GrpObj A] {δ : X ⊗ X ⟶ A} (hδ : IsAlbaneseCocycle δ) :
    IsAlbaneseCocycle
      (Functor.LaxMonoidal.μ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))) X X ≫
        (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).map δ) := by
  refine hδ.pullback_of_forall_finiteGaloisIntermediateField fun L ↦ ?_
  have := Over.isDomain_tensorProduct_of_iso_proj X h𝒜 e L
  have : GeometricallyIntegral ((Over.pullback (specToBase L)).obj X).hom :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd X.hom _))
  have : LocallyOfFiniteType ((Over.pullback (specToBase L)).obj X).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd X.hom _))
  have : QuasiCompact ((Over.pullback (specToBase L)).obj X).hom :=
    inferInstanceAs (QuasiCompact (pullback.snd X.hom _))
  exact Over.exists_isAlbaneseCocycle_of_iso_proj (GradedAlgebra.baseChangeGrading 𝒜 L) _
    (Proj.adjoin_baseChange_eq_top 𝒜 L h𝒜)
    ((Over.pullback (specToBase L)).mapIso e ≪≫ Proj.pullbackOverIso 𝒜 L)

section baseChange

open Over

set_option hygiene false in
/-- Base change from `K` to `Ω`. -/
local notation3 "𝔅Ω" => Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))

variable [IsAlgClosed Ω] [GeometricallyIntegral X.hom] [LocallyOfFiniteType X.hom]
  [QuasiCompact X.hom] {S : Type u} [CommRing S] [Algebra Ω S] {𝒜 : ℕ → Submodule Ω S}
  [GradedAlgebra 𝒜] [IsDomain S] [Algebra.FiniteType Ω S]
  (h𝒜 : Algebra.adjoin Ω (𝒜 1 : Set S) = ⊤) (e : (𝔅Ω).obj X ≅ Proj.over 𝒜)

include h𝒜 e

/-- **Base change of the Albanese morphism to an algebraic closure.** Let
`X` be as in `AlgebraicGeometry.IsAlbaneseCocycle.pullback_of_isAlgClosed_of_pullback_iso_proj`,
with a `K`-point `x₀`. Then the base change to `Ω` of the Albanese morphism `x ↦ δ(x, x₀)` of `X`
is the Albanese morphism of `X_Ω`. -/
theorem IsAlbaneseCocycle.isAlbaneseHom_pullback_of_isAlgClosed_of_pullback_iso_proj
    {A : Over (Spec (.of K))} [GrpObj A] {δ : X ⊗ X ⟶ A} (hδ : IsAlbaneseCocycle δ)
    (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) :
    IsAlbaneseHom ((𝔅Ω).map (lift (𝟙 X) (toUnit X ≫ x₀) ≫ δ)) :=
  (hδ.pullback_of_isAlgClosed_of_pullback_iso_proj h𝒜 e).isAlbaneseHom_pullback_map x₀

/-- **Base change of the Albanese torsor to an algebraic closure.** Let
`X` be as in `AlgebraicGeometry.IsAlbaneseCocycle.pullback_of_isAlgClosed_of_pullback_iso_proj`,
and `α : X ⟶ P` a morphism to a torsor under `A` whose differences form an Albanese cocycle. Then
`α_Ω : X_Ω ⟶ P_Ω` is an Albanese torsor of `X_Ω`, and `P_Ω ≅ A_Ω` by an isomorphism of torsors
under `A_Ω` that turns `α_Ω` into an Albanese morphism of `X_Ω`. -/
theorem IsAlbaneseCocycle.isAlbaneseTorsor_pullback_of_isAlgClosed_of_pullback_iso_proj
    {A P : Over (Spec (.of K))} [GrpObj A] [ModObj A P] [IsTorsor A P] {α : X ⟶ P}
    (hα : IsAlbaneseCocycle (torsorDiffHom A α)) :
    IsAlbaneseTorsor ((𝔅Ω).obj A) ((𝔅Ω).map α) ∧
      ∃ i : (𝔅Ω).obj P ≅ (𝔅Ω).obj A,
        (letI := ModObj.regular ((𝔅Ω).obj A)
         haveI := IsTorsor.regular ((𝔅Ω).obj A)
         IsEquivariant (𝟙 ((𝔅Ω).obj A)) i.hom) ∧
        IsAlbaneseHom ((𝔅Ω).map α ≫ i.hom) := by
  have hΩ := hα.pullback_of_isAlgClosed_of_pullback_iso_proj h𝒜 e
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
