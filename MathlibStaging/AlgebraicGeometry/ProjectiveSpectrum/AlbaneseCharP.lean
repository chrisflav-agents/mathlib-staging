/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.ProjectiveSpectrum.Normalization
public import MathlibStaging.AlgebraicGeometry.AlgClosed.SerreCriterion
public import MathlibStaging.AlgebraicGeometry.AlgClosed.AlbaneseTorsor
public import MathlibStaging.AlgebraicGeometry.ProjectiveSpectrum.BaseChange

/-!
# The Albanese variety of projective varieties in positive characteristic

Over an algebraically closed field `k` of characteristic `p`, every geometrically integral scheme
`X` of finite type isomorphic to `Proj S` (for a graded domain `S` of finite type over `k`
generated in degree `1`) has an Albanese morphism. The dimension bound comes from the normalization
`X^ν`: its regular differentials form a finite-dimensional space, and since `X^ν` is normal, it
satisfies Serre's condition `R(V)^p ∩ 𝒪_P = 𝒪_P^p`, so isogeny-maximal generating morphisms out of
`X^ν` pull back invariant differentials injectively by Serre's criterion
(`AlgebraicGeometry.InvariantDifferential.injective_pullbackAt_of_isIsogenyMaximal`).

With the base change machinery, this gives Albanese morphisms (with a rational point), Albanese
cocycles and Albanese torsors over every field of characteristic `p` whose base change to an
algebraically closed extension is projective in this sense. Since `Proj` commutes with base change
and `K̄ ⊗[K] S` is again a graded domain generated in degree `1`
(`AlgebraicGeometry.Proj.pullbackOverIso`,
`AlgebraicGeometry.Over.isDomain_tensorProduct_of_iso_proj`), this applies to every
`X ≅ Proj S` over any field `K`, in every characteristic.

## Main results

* `AlgebraicGeometry.Over.isPowClosed_normalization`: the normalization satisfies Serre's
  condition.
* `AlgebraicGeometry.Over.exists_isAlbaneseHom_of_iso_proj_of_charP`: **Albanese morphisms of
  projective varieties over an algebraically closed field of characteristic `p`.**
* `AlgebraicGeometry.Over.exists_isAlbaneseHom_of_iso_proj_of_isAlgClosed`: the same in every
  characteristic.
* `AlgebraicGeometry.Over.exists_isAlbaneseHom_of_pullback_iso_proj_of_charP`,
  `Over.exists_isAlbaneseCocycle_of_pullback_iso_proj_of_charP`,
  `Over.exists_isAlbaneseTorsor_of_pullback_iso_proj_of_charP`: Albanese morphisms (given a
  rational point), Albanese cocycles and Albanese torsors over any field of characteristic `p`,
  when the base change to an algebraically closed extension is projective;
  `Over.exists_isAlbaneseCocycle_of_pullback_iso_proj_of_isAlgClosed` in every characteristic.
* `AlgebraicGeometry.Over.exists_isAlbaneseHom_of_point_of_iso_proj`,
  `Over.exists_isAlbaneseCocycle_of_iso_proj`, `Over.exists_isAlbaneseTorsor_of_iso_proj`:
  **Albanese morphisms (given a rational point), Albanese cocycles and Albanese torsors of
  projective varieties over any field**, in every characteristic.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonObj

namespace AlgebraicGeometry

universe u

variable {k : Type u} [Field k]

namespace Over

/-- **Serre's condition for the normalization**: on a nonempty affine open of the normalization of
an integral scheme over `k`, the `p`-th roots of sections are sections. -/
lemma isPowClosed_normalization (X : Over (Spec (.of k))) [IsIntegral X.left] (p : ℕ)
    [Fact p.Prime] : IsPowClosed (normalization X) p := by
  intro U hU hne t s hs
  exact @Scheme.exists_germToFunctionField_normalization_eq_of_pow X.left _ U hU (by exact hne) p
    (Fact.out : p.Prime).ne_zero t s hs

variable {S : Type u} [CommRing S] [Algebra k S] (𝒜 : ℕ → Submodule k S) [GradedAlgebra 𝒜]

/-- **Albanese morphisms of projective varieties in characteristic `p`.** Let `k` be
algebraically closed of characteristic `p` and let `X` be geometrically integral of finite type
over `k`, isomorphic over `k` to `Proj S` for a graded domain `S` of finite type over `k` generated
in degree `1`. Then `X` has an Albanese morphism. Smoothness or normality of `X` is not needed. -/
theorem exists_isAlbaneseHom_of_iso_proj_of_charP (p : ℕ) [Fact p.Prime] [CharP k p]
    (X : Over (Spec (.of k))) [GeometricallyIntegral X.hom] [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsAlgClosed k] [IsDomain S] [Algebra.FiniteType k S]
    (h𝒜 : Algebra.adjoin k (𝒜 1 : Set S) = ⊤) (e : X ≅ Proj.over 𝒜) :
    ∃ (A : Over (Spec (.of k))) (_ : GrpObj A) (α : X ⟶ A), IsAlbaneseHom α := by
  have := locallyOfFiniteType_normalization_of_iso_proj X h𝒜 e
  exact exists_isAlbaneseHom_of_iso_proj_of_injective_normalization X h𝒜 e fun _ _ _ _ hγ ↦
    InvariantDifferential.injective_pullbackAt_of_isIsogenyMaximal p hγ
      (isPowClosed_normalization X p)

/-- **Albanese morphisms of projective varieties over algebraically closed fields.** Let `k` be
algebraically closed and let `X` be geometrically integral of finite type over `k`, isomorphic
over `k` to `Proj S` for a graded domain `S` of finite type over `k` generated in degree `1`. Then
`X` has an Albanese morphism. -/
theorem exists_isAlbaneseHom_of_iso_proj_of_isAlgClosed (X : Over (Spec (.of k)))
    [GeometricallyIntegral X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsAlgClosed k] [IsDomain S] [Algebra.FiniteType k S]
    (h𝒜 : Algebra.adjoin k (𝒜 1 : Set S) = ⊤) (e : X ≅ Proj.over 𝒜) :
    ∃ (A : Over (Spec (.of k))) (_ : GrpObj A) (α : X ⟶ A), IsAlbaneseHom α := by
  obtain ⟨p, hp⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hprime | rfl
  · have : Fact p.Prime := ⟨hprime⟩
    exact exists_isAlbaneseHom_of_iso_proj_of_charP 𝒜 p X h𝒜 e
  · have := CharP.charP_to_charZero k
    exact exists_isAlbaneseHom_of_iso_proj 𝒜 X h𝒜 e

variable {K : Type u} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

omit [Fact p.Prime] in
lemma charP_of_specMap (f : Spec (.of k) ⟶ Spec (.of K)) : CharP k p :=
  charP_of_injective_ringHom (Spec.preimage f).hom.injective p

include p in
/-- **Albanese morphisms over fields of characteristic `p`.** Let `K` be a field of
characteristic `p` and `X` a geometrically integral scheme of finite type over `K` with a
`K`-point `x₀`, whose base change to an algebraically closed extension `k` of `K` is isomorphic
over `k` to `Proj S` for a graded domain `S` of finite type over `k` generated in degree `1`. Then
`X` has an Albanese morphism `α` with `α(x₀) = 0`. -/
theorem exists_isAlbaneseHom_of_pullback_iso_proj_of_charP [IsAlgClosed k]
    (f : Spec (.of k) ⟶ Spec (.of K)) (X : Over (Spec (.of K))) [GeometricallyIntegral X.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X)
    [IsDomain S] [Algebra.FiniteType k S] (h𝒜 : Algebra.adjoin k (𝒜 1 : Set S) = ⊤)
    (e : (Over.pullback f).obj X ≅ Proj.over 𝒜) :
    ∃ (A : Over (Spec (.of K))) (_ : GrpObj A) (α : X ⟶ A), IsAlbaneseHom α ∧ x₀ ≫ α = η[A] :=
  have := charP_of_specMap p f
  exists_isAlbaneseHom_of_pullback f X x₀ (exists_isAlbaneseHom_of_iso_proj_of_charP 𝒜 p _ h𝒜 e)

include p in
/-- **Albanese cocycles over fields of characteristic `p`.** Let `K` be a field of
characteristic `p` and `X` a geometrically integral scheme of finite type over `K` whose base
change to an algebraically closed extension `k` of `K` is isomorphic over `k` to `Proj S`, for a
graded domain `S` of finite type over `k` generated in degree `1`. Then `X` has an Albanese
cocycle `δ : X ⊗ X ⟶ A`. `X` need not have a `K`-point. -/
theorem exists_isAlbaneseCocycle_of_pullback_iso_proj_of_charP [IsAlgClosed k]
    (f : Spec (.of k) ⟶ Spec (.of K)) (X : Over (Spec (.of K))) [GeometricallyIntegral X.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsDomain S] [Algebra.FiniteType k S]
    (h𝒜 : Algebra.adjoin k (𝒜 1 : Set S) = ⊤) (e : (Over.pullback f).obj X ≅ Proj.over 𝒜) :
    ∃ (A : Over (Spec (.of K))) (_ : GrpObj A) (δ : X ⊗ X ⟶ A), IsAlbaneseCocycle δ := by
  have := charP_of_specMap p f
  have : IsIntegral ((Over.pullback f).obj X).left :=
    GeometricallyIntegral.isIntegral_of_subsingleton ((Over.pullback f).obj X).hom
  exact exists_isAlbaneseCocycle_of_pullback f X (nonempty_point _).some
    (exists_isAlbaneseHom_of_iso_proj_of_charP 𝒜 p _ h𝒜 e)

include p in
/-- **Albanese torsors over fields of characteristic `p`.** Let `K` be a field of
characteristic `p` and `X` a geometrically integral scheme of finite type over `K` whose base
change to an algebraically closed extension `k` of `K` is isomorphic over `k` to `Proj S`, for a
graded domain `S` of finite type over `k` generated in degree `1`. Then `X` has an Albanese torsor
`α : X ⟶ P` under an abelian variety `A` over `K`. `X` need not have a `K`-point. -/
theorem exists_isAlbaneseTorsor_of_pullback_iso_proj_of_charP [IsAlgClosed k]
    (f : Spec (.of k) ⟶ Spec (.of K)) (X : Over (Spec (.of K))) [GeometricallyIntegral X.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsDomain S] [Algebra.FiniteType k S]
    (h𝒜 : Algebra.adjoin k (𝒜 1 : Set S) = ⊤) (e : (Over.pullback f).obj X ≅ Proj.over 𝒜) :
    ∃ (A P : Over (Spec (.of K))) (_ : GrpObj A) (_ : ModObj A P) (α : X ⟶ P),
      IsAlbaneseTorsor A α := by
  have := charP_of_specMap p f
  have : IsIntegral ((Over.pullback f).obj X).left :=
    GeometricallyIntegral.isIntegral_of_subsingleton ((Over.pullback f).obj X).hom
  exact exists_isAlbaneseTorsor_of_pullback f X (nonempty_point _).some
    (exists_isAlbaneseHom_of_iso_proj_of_charP 𝒜 p _ h𝒜 e)

end Over

namespace Over

variable {S : Type u} [CommRing S] [Algebra k S] (𝒜 : ℕ → Submodule k S) [GradedAlgebra 𝒜]
  {K : Type u} [Field K]

/-- **Albanese cocycles in every characteristic.** Let `X` be a geometrically integral scheme of
finite type over a field `K` whose base change to an algebraically closed extension `k` of `K` is
isomorphic over `k` to `Proj S`, for a graded domain `S` of finite type over `k` generated in
degree `1`. Then `X` has an Albanese cocycle. -/
theorem exists_isAlbaneseCocycle_of_pullback_iso_proj_of_isAlgClosed [IsAlgClosed k]
    (f : Spec (.of k) ⟶ Spec (.of K)) (X : Over (Spec (.of K))) [GeometricallyIntegral X.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsDomain S] [Algebra.FiniteType k S]
    (h𝒜 : Algebra.adjoin k (𝒜 1 : Set S) = ⊤) (e : (Over.pullback f).obj X ≅ Proj.over 𝒜) :
    ∃ (A : Over (Spec (.of K))) (_ : GrpObj A) (δ : X ⊗ X ⟶ A), IsAlbaneseCocycle δ := by
  obtain ⟨p, hp⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K p with hprime | rfl
  · have : Fact p.Prime := ⟨hprime⟩
    exact exists_isAlbaneseCocycle_of_pullback_iso_proj_of_charP 𝒜 p f X h𝒜 e
  · have := CharP.charP_to_charZero K
    exact exists_isAlbaneseCocycle_of_pullback_iso_proj 𝒜 f X h𝒜 e

end Over

namespace Over

variable {K S : Type u} [Field K] [CommRing S] [Algebra K S] (𝒜 : ℕ → Submodule K S)
  [GradedAlgebra 𝒜]

open TensorProduct in
/-- **Albanese morphisms of the base change of a projective variety to an algebraic closure.**
Let `X` be geometrically integral of finite type over a field `K`, isomorphic over `K` to `Proj S`
for a graded domain `S` of finite type over `K` generated in degree `1`. Then `X_{K̄}` is
isomorphic to `Proj (K̄ ⊗[K] S)`, again a graded domain of finite type generated in degree `1`, so
it has an Albanese morphism. -/
theorem exists_isAlbaneseHom_pullback_of_iso_proj (X : Over (Spec (.of K)))
    [GeometricallyIntegral X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsDomain S]
    [Algebra.FiniteType K S] (h𝒜 : Algebra.adjoin K (𝒜 1 : Set S) = ⊤) (e : X ≅ Proj.over 𝒜) :
    ∃ (A : Over (Spec (.of (AlgebraicClosure K)))) (_ : GrpObj A)
      (α : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))).obj X
        ⟶ A), IsAlbaneseHom α := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
  have := isDomain_tensorProduct_of_iso_proj X h𝒜 e (AlgebraicClosure K)
  have : GeometricallyIntegral ((Over.pullback f).obj X).hom :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd X.hom _))
  have : LocallyOfFiniteType ((Over.pullback f).obj X).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd X.hom _))
  have : QuasiCompact ((Over.pullback f).obj X).hom :=
    inferInstanceAs (QuasiCompact (pullback.snd X.hom _))
  exact exists_isAlbaneseHom_of_iso_proj_of_isAlgClosed
    (GradedAlgebra.baseChangeGrading 𝒜 (AlgebraicClosure K)) ((Over.pullback f).obj X)
    (Proj.adjoin_baseChange_eq_top 𝒜 _ h𝒜)
    ((Over.pullback f).mapIso e ≪≫ Proj.pullbackOverIso 𝒜 (AlgebraicClosure K))

/-- **Albanese morphisms of projective varieties** (TB1). Let `X` be a geometrically integral
scheme of finite type over a field `K` with a `K`-point `x₀`, isomorphic over `K` to `Proj S` for a
graded domain `S` of finite type over `K` generated in degree `1`. Then `X` has an Albanese morphism
`α` with `α(x₀) = 0`. No assumption on `K` (characteristic, perfectness) is needed. -/
theorem exists_isAlbaneseHom_of_point_of_iso_proj (X : Over (Spec (.of K)))
    [GeometricallyIntegral X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X) [IsDomain S] [Algebra.FiniteType K S]
    (h𝒜 : Algebra.adjoin K (𝒜 1 : Set S) = ⊤) (e : X ≅ Proj.over 𝒜) :
    ∃ (A : Over (Spec (.of K))) (_ : GrpObj A) (α : X ⟶ A), IsAlbaneseHom α ∧ x₀ ≫ α = η[A] :=
  exists_isAlbaneseHom_of_pullback _ X x₀ (exists_isAlbaneseHom_pullback_of_iso_proj 𝒜 X h𝒜 e)

/-- **Albanese cocycles of projective varieties** (TB2-diff). Let `X` be a geometrically integral
scheme of finite type over a field `K`, isomorphic over `K` to `Proj S` for a graded domain `S` of
finite type over `K` generated in degree `1`. Then `X` has an Albanese cocycle `δ : X ⊗ X ⟶ A`: the
differences `(x, y) ↦ β x - β y` of every morphism `β` from `X` to a torsor under an abelian
variety `B` factor uniquely through `δ`, by a homomorphism `A ⟶ B`
(`AlgebraicGeometry.IsAlbaneseCocycle.existsUnique_torsor`). `X` need not have a `K`-point; if it
has one, `x₀`, then `x ↦ δ(x, x₀)` is an Albanese morphism
(`AlgebraicGeometry.IsAlbaneseCocycle.isAlbaneseHom`). -/
theorem exists_isAlbaneseCocycle_of_iso_proj (X : Over (Spec (.of K)))
    [GeometricallyIntegral X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsDomain S]
    [Algebra.FiniteType K S] (h𝒜 : Algebra.adjoin K (𝒜 1 : Set S) = ⊤) (e : X ≅ Proj.over 𝒜) :
    ∃ (A : Over (Spec (.of K))) (_ : GrpObj A) (δ : X ⊗ X ⟶ A), IsAlbaneseCocycle δ := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
  have : IsIntegral ((Over.pullback f).obj X).left :=
    GeometricallyIntegral.isIntegral_of_subsingleton ((Over.pullback f).obj X).hom
  exact exists_isAlbaneseCocycle_of_pullback f X (nonempty_point _).some
    (exists_isAlbaneseHom_pullback_of_iso_proj 𝒜 X h𝒜 e)

/-- **The Albanese torsor of a projective variety** (TB2). Let `X` be a geometrically integral
scheme of finite type over a field `K`, isomorphic over `K` to `Proj S` for a graded domain `S` of
finite type over `K` generated in degree `1`. Then `X` has an Albanese torsor: a torsor `P` under
an abelian variety `A` with a morphism `α : X ⟶ P` such that every morphism `β : X ⟶ T` to a
torsor under an abelian variety `B` is `α ≫ u` for a unique `u : P ⟶ T` equivariant along a
homomorphism `A ⟶ B`. `X` need not have a `K`-point. `P` is constructed by Galois descent from a
point of `X` over a finite Galois extension of `K`, which exists since `X` is geometrically
reduced (`AlgebraicGeometry.IsAlbaneseCocycle.exists_isAlbaneseTorsor_of_geometricallyReduced`). -/
theorem exists_isAlbaneseTorsor_of_iso_proj (X : Over (Spec (.of K)))
    [GeometricallyIntegral X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsDomain S]
    [Algebra.FiniteType K S] (h𝒜 : Algebra.adjoin K (𝒜 1 : Set S) = ⊤) (e : X ≅ Proj.over 𝒜) :
    ∃ (A P : Over (Spec (.of K))) (_ : GrpObj A) (_ : ModObj A P) (α : X ⟶ P),
      IsAlbaneseTorsor A α := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
  have : IsIntegral ((Over.pullback f).obj X).left :=
    GeometricallyIntegral.isIntegral_of_subsingleton ((Over.pullback f).obj X).hom
  exact exists_isAlbaneseTorsor_of_pullback f X (nonempty_point _).some
    (exists_isAlbaneseHom_pullback_of_iso_proj 𝒜 X h𝒜 e)

end Over

end AlgebraicGeometry
