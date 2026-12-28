/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight

/-!
# Effective descent of modules and algebras along flat ring maps

Let `S` be an `R`-algebra. A *descent datum* on an `S`-module `M` relative to `R → S` is an
`S`-linear coaction `c : M →ₗ[S] S ⊗[R] M` (with `S` acting on the left factor) that is counital,
`s ⊗ m ↦ s • m` sends `c m` back to `m`, and coassociative, the two maps
`S ⊗[R] M → S ⊗[R] S ⊗[R] M` given by `s ⊗ m ↦ s ⊗ c m` and `s ⊗ m ↦ s ⊗ 1 ⊗ m` agree on `c m`.
These are the coalgebras for the comonad `S ⊗[R] -` on `S`-modules of the adjunction between
extension and restriction of scalars (see `ModuleCat.comonadicExtendScalars`). Classically they
correspond to descent data in the sense of an isomorphism `φ : M ⊗[R] S ≅ S ⊗[R] M` of
`S ⊗[R] S`-modules satisfying the cocycle condition (Stacks, Tag 023F), via `c m = φ (m ⊗ 1)`,
and, for a finite Galois extension of fields `R → S` with group `G`, to semilinear actions of `G`
on `M`. The first comparison is not formalised; for the second, see `IsGaloisGroup.descentDatum`
in `MathlibStaging.FieldTheory.Galois.Descent`, which attaches a descent datum with descended
module `M^G` to a semilinear action.

The *descended module* `D.descent` is the `R`-submodule of `M` of the `m` with `c m = 1 ⊗ m`.

## Main results

* `Module.DescentDatum.isBaseChange`: if `S` is flat over `R`, every descent datum is effective:
  `M` is the base change of `D.descent`, i.e. `S ⊗[R] D.descent ≃ₗ[S] M`
  (`Module.DescentDatum.descentEquiv`).
* `Module.DescentDatum.isHomEquiv`: if `S` is flat over `R`, the `S`-linear maps compatible with
  descent data are the base changes of the `R`-linear maps between the descended modules.
* `Module.DescentDatum.bijective_toDescentBaseChange`: if `S` is faithfully flat over `R`, an
  `R`-module `N` is the descended module of the canonical descent datum on `S ⊗[R] N`
  (exactness of the Amitsur complex `N → S ⊗[R] N ⇉ S ⊗[R] S ⊗[R] N`).
* `Module.DescentDatum.isHomBaseChangeEquiv`: if `S` is faithfully flat over `R`, the
  `S`-linear maps `S ⊗[R] N → S ⊗[R] N'` compatible with the canonical descent data are the base
  changes of `R`-linear maps `N → N'`.
* `Algebra.DescentDatum.descentEquiv`, `Algebra.DescentDatum.isPushout`: the same for algebras,
  where the coaction is multiplicative; the descended module is then an `R`-subalgebra.
* `Algebra.DescentDatum.descentBaseChangeEquiv`: faithfully flat descent of algebras.
* `Module.DescentDatum.ofLinearEquiv`, `Algebra.DescentDatum.ofAlgEquiv`: transport of descent
  data along isomorphisms, with `Module.DescentDatum.mem_descent_ofLinearEquiv`.
* `Module.DescentDatum.isHom_descentEquiv`, `Algebra.DescentDatum.isHom_descentEquiv`: the
  isomorphisms `S ⊗[R] D.descent ≅ M` are compatible with the descent data, so they are
  isomorphisms of descent data.

Together, for `S` faithfully flat over `R`, `N ↦ (S ⊗[R] N, s ⊗ n ↦ s ⊗ 1 ⊗ n)` is an equivalence
between `R`-modules and `S`-modules with descent data (Stacks, Tag 023N), and similarly for
algebras. Effectiveness only needs flatness: the coaction identifies `M` with the equalizer of
`S ⊗[R] M ⇉ S ⊗[R] S ⊗[R] M`, a split equalizer, and base change along `R → S` preserves the
equalizer defining `D.descent`. Faithful flatness is needed for the comparison with `R`-modules.

The case `N = R` of `Module.DescentDatum.bijective_toDescentBaseChange` is the exactness of
`R → S ⇉ S ⊗[R] S`, which mathlib already has as `Algebra.IsEffective.of_faithfullyFlat` and
`Algebra.codRestrictEqLocusPushoutCocone.bijective_of_faithfullyFlat`; see
`Module.DescentDatum.isEffective`, which rederives it from the results here.

## References

* [Stacks: Descent for modules](https://stacks.math.columbia.edu/tag/023F)
-/

@[expose] public section

open TensorProduct

namespace Module

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
variable (M : Type*) [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]

/-- The action map `S ⊗[R] M →ₗ[S] M`, `s ⊗ m ↦ s • m`, i.e. `LinearMap.liftBaseChange S id`. -/
noncomputable def DescentDatum.smulMap : S ⊗[R] M →ₗ[S] M :=
  ((LinearMap.id : M →ₗ[S] M).restrictScalars R).liftBaseChange S

@[simp]
lemma DescentDatum.smulMap_tmul (s : S) (m : M) : DescentDatum.smulMap R S M (s ⊗ₜ m) = s • m :=
  rfl

/-- A descent datum on an `S`-module `M` relative to `R → S`, in comodule form: an `S`-linear
coaction `M →ₗ[S] S ⊗[R] M` that is counital and coassociative. -/
structure DescentDatum where
  /-- The coaction `M →ₗ[S] S ⊗[R] M`. -/
  coaction : M →ₗ[S] S ⊗[R] M
  /-- The coaction is counital: `s ⊗ m ↦ s • m` is a retraction. -/
  counit (m : M) : DescentDatum.smulMap R S M (coaction m) = m
  /-- The coaction is coassociative. -/
  coassoc (m : M) : (coaction.restrictScalars R).lTensor S (coaction m) =
    (TensorProduct.mk R S M 1).lTensor S (coaction m)

namespace DescentDatum

variable {R S M} (D : DescentDatum R S M)

/-- The descended module of a descent datum: the `R`-submodule of `m : M` with coaction
`1 ⊗ m`. -/
def descent : Submodule R M :=
  LinearMap.eqLocus (D.coaction.restrictScalars R) (TensorProduct.mk R S M 1)

lemma mem_descent {m : M} : m ∈ D.descent ↔ D.coaction m = 1 ⊗ₜ m := Iff.rfl

lemma coaction_injective : Function.Injective D.coaction :=
  Function.LeftInverse.injective (g := smulMap R S M) D.counit

lemma smulMap_lTensor_coaction (x : S ⊗[R] M) :
    smulMap R S (S ⊗[R] M) ((D.coaction.restrictScalars R).lTensor S x) =
      D.coaction (smulMap R S M x) := by
  induction x with
  | tmul s m => simp
  | add x y hx hy => simp only [map_add, hx, hy]

omit [Module S M] [IsScalarTower R S M] in
lemma smulMap_lTensor_mk_one (x : S ⊗[R] M) :
    smulMap R S (S ⊗[R] M) ((TensorProduct.mk R S M 1).lTensor S x) = x := by
  induction x with
  | tmul s m => simp [smul_tmul']
  | add x y hx hy => simp only [map_add, hx, hy]

/-- An element of `S ⊗[R] M` on which the two maps to `S ⊗[R] S ⊗[R] M` agree is the coaction of
its image in `M`: the coaction identifies `M` with this equalizer. -/
lemma eq_coaction_smulMap {x : S ⊗[R] M}
    (hx : (D.coaction.restrictScalars R).lTensor S x = (TensorProduct.mk R S M 1).lTensor S x) :
    x = D.coaction (smulMap R S M x) := by
  simpa [smulMap_lTensor_coaction, smulMap_lTensor_mk_one] using
    (congrArg (smulMap R S (S ⊗[R] M)) hx).symm

lemma lTensor_coaction_lTensor_subtype (x : S ⊗[R] D.descent) :
    (D.coaction.restrictScalars R).lTensor S (D.descent.subtype.lTensor S x) =
      (TensorProduct.mk R S M 1).lTensor S (D.descent.subtype.lTensor S x) := by
  induction x with
  | tmul s m => simpa using congrArg (s ⊗ₜ[R] ·) m.property
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **Effective descent of modules along flat maps.** If `S` is flat over `R`, every `S`-module
with a descent datum is the base change of its descended module. -/
theorem isBaseChange [Module.Flat R S] : IsBaseChange S D.descent.subtype := by
  let u : S ⊗[R] D.descent →ₗ[S] M := D.descent.subtype.liftBaseChange S
  have hu (x : S ⊗[R] D.descent) : smulMap R S M (D.descent.subtype.lTensor S x) = u x := by
    induction x with
    | tmul s m => simp [u]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hrange (m : M) : D.coaction m ∈ LinearMap.range (D.descent.subtype.lTensor S) := by
    have h : D.coaction m ∈ LinearMap.eqLocus
        (AlgebraTensorModule.lTensor S S (D.coaction.restrictScalars R))
        (AlgebraTensorModule.lTensor S S (TensorProduct.mk R S M 1)) := by
      simpa [LinearMap.mem_eqLocus] using D.coassoc m
    rw [Module.Flat.eqLocus_lTensor_eq] at h
    obtain ⟨x, hx⟩ := h
    exact ⟨x, hx⟩
  have hbij : Function.Bijective u := by
    constructor
    · intro x y hxy
      apply Module.Flat.lTensor_preserves_injective_linearMap (M := S) D.descent.subtype
        D.descent.injective_subtype
      rw [D.eq_coaction_smulMap (D.lTensor_coaction_lTensor_subtype x),
        D.eq_coaction_smulMap (D.lTensor_coaction_lTensor_subtype y), hu, hu, hxy]
    · intro m
      obtain ⟨x, hx⟩ := hrange m
      refine ⟨x, ?_⟩
      rw [← hu, hx, D.counit]
  refine IsBaseChange.of_equiv (LinearEquiv.ofBijective u hbij) fun x ↦ ?_
  simp [u]

/-- If `S` is flat over `R`, an `S`-module with a descent datum is `S ⊗[R]` its descended
module. -/
noncomputable def descentEquiv [Module.Flat R S] : S ⊗[R] D.descent ≃ₗ[S] M :=
  D.isBaseChange.equiv

@[simp]
lemma descentEquiv_tmul [Module.Flat R S] (s : S) (m : D.descent) :
    D.descentEquiv (s ⊗ₜ m) = s • (m : M) :=
  rfl

section Hom

variable {M' : Type*} [AddCommGroup M'] [Module R M'] [Module S M'] [IsScalarTower R S M']
  (D' : DescentDatum R S M')

/-- An `S`-linear map `f : M →ₗ[S] M'` is compatible with descent data `D` on `M` and `D'` on
`M'` if it commutes with the coactions. -/
def IsHom (f : M →ₗ[S] M') : Prop :=
  ∀ m, D'.coaction (f m) = (f.restrictScalars R).lTensor S (D.coaction m)

variable {D D'}

lemma IsHom.id : D.IsHom D LinearMap.id := fun m ↦ by simp

lemma IsHom.comp {M'' : Type*} [AddCommGroup M''] [Module R M''] [Module S M'']
    [IsScalarTower R S M''] {D'' : DescentDatum R S M''} {f : M →ₗ[S] M'} {g : M' →ₗ[S] M''}
    (hf : D.IsHom D' f) (hg : D'.IsHom D'' g) : D.IsHom D'' (g ∘ₗ f) := fun m ↦ by
  simp only [LinearMap.coe_comp, Function.comp_apply, hg (f m), hf m]
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  rfl

lemma IsHom.map_mem_descent {f : M →ₗ[S] M'} (hf : D.IsHom D' f) {m : M}
    (hm : m ∈ D.descent) : f m ∈ D'.descent := by
  rw [mem_descent] at hm ⊢
  simp [hf m, hm]

/-- The `R`-linear map between descended modules induced by a map compatible with descent data. -/
def IsHom.descentMap {f : M →ₗ[S] M'} (hf : D.IsHom D' f) : D.descent →ₗ[R] D'.descent :=
  ((f.restrictScalars R).domRestrict D.descent).codRestrict D'.descent
    fun m ↦ hf.map_mem_descent m.property

@[simp]
lemma IsHom.coe_descentMap_apply {f : M →ₗ[S] M'} (hf : D.IsHom D' f) (m : D.descent) :
    (hf.descentMap m : M') = f m :=
  rfl

variable (D D')

/-- The `S`-linear map `M →ₗ[S] M'` obtained by base change from an `R`-linear map between the
descended modules. -/
noncomputable def liftDescent [Module.Flat R S] (g : D.descent →ₗ[R] D'.descent) : M →ₗ[S] M' :=
  D.isBaseChange.lift (D'.descent.subtype ∘ₗ g)

@[simp]
lemma liftDescent_apply [Module.Flat R S] (g : D.descent →ₗ[R] D'.descent) (m : D.descent) :
    D.liftDescent D' g m = g m :=
  D.isBaseChange.lift_eq _ m

lemma isHom_liftDescent [Module.Flat R S] (g : D.descent →ₗ[R] D'.descent) :
    D.IsHom D' (D.liftDescent D' g) := by
  intro m
  have := D.isBaseChange.algHom_ext
    (D'.coaction ∘ₗ D.liftDescent D' g)
    (AlgebraTensorModule.lTensor S S ((D.liftDescent D' g).restrictScalars R) ∘ₗ D.coaction)
    fun x ↦ by simp [(mem_descent _).mp x.property, (mem_descent _).mp (g x).property]
  exact LinearMap.congr_fun this m

/-- **Descent of morphisms.** If `S` is flat over `R`, the `S`-linear maps compatible with
descent data are in bijection with the `R`-linear maps between the descended modules. -/
@[simps]
noncomputable def isHomEquiv [Module.Flat R S] :
    {f : M →ₗ[S] M' // D.IsHom D' f} ≃ (D.descent →ₗ[R] D'.descent) where
  toFun f := f.property.descentMap
  invFun g := ⟨D.liftDescent D' g, D.isHom_liftDescent D' g⟩
  left_inv f := by
    ext1
    exact D.isBaseChange.algHom_ext _ _ fun x ↦ by simp
  right_inv g := by
    ext x
    simp

end Hom

section ofLinearEquiv

variable {M' : Type*} [AddCommGroup M'] [Module R M'] [Module S M'] [IsScalarTower R S M']

lemma smulMap_lTensor (f : M →ₗ[S] M') (x : S ⊗[R] M) :
    smulMap R S M' ((f.restrictScalars R).lTensor S x) = f (smulMap R S M x) := by
  induction x with
  | tmul s m => simp
  | add x y hx hy => simp only [map_add, hx, hy]

omit [Module S M] [IsScalarTower R S M] [Module S M'] [IsScalarTower R S M'] in
lemma congr_refl_apply (e : M ≃ₗ[R] M') (x : S ⊗[R] M) :
    AlgebraTensorModule.congr (LinearEquiv.refl S S) e x = e.toLinearMap.lTensor S x := by
  induction x with
  | tmul s m => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Transport of a descent datum along an `S`-linear isomorphism `e : M ≃ₗ[S] M'`: the coaction
is `m' ↦ (id ⊗ e) (c (e⁻¹ m'))`. -/
noncomputable def ofLinearEquiv (e : M ≃ₗ[S] M') : DescentDatum R S M' where
  coaction := (AlgebraTensorModule.congr (LinearEquiv.refl S S) (e.restrictScalars R)).toLinearMap
    ∘ₗ D.coaction ∘ₗ e.symm.toLinearMap
  counit m' := by
    obtain ⟨m, rfl⟩ := e.surjective m'
    simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      LinearEquiv.symm_apply_apply, congr_refl_apply]
    exact (smulMap_lTensor e.toLinearMap (D.coaction m)).trans (congrArg e (D.counit m))
  coassoc m' := by
    obtain ⟨m, rfl⟩ := e.surjective m'
    let E : M →ₗ[R] M' := e.toLinearMap.restrictScalars R
    let c' : M' →ₗ[R] S ⊗[R] M' := E.lTensor S ∘ₗ D.coaction.restrictScalars R ∘ₗ
      e.symm.toLinearMap.restrictScalars R
    have hc' : ((AlgebraTensorModule.congr (LinearEquiv.refl S S) (e.restrictScalars R)).toLinearMap
        ∘ₗ D.coaction ∘ₗ e.symm.toLinearMap).restrictScalars R = c' := by
      ext m'
      simp [c', E, congr_refl_apply]
    have h1 : c' ∘ₗ E = E.lTensor S ∘ₗ D.coaction.restrictScalars R := by
      ext m
      simp [c', E]
    have h2 : E.lTensor S ∘ₗ TensorProduct.mk R S M 1 = TensorProduct.mk R S M' 1 ∘ₗ E := by
      ext m
      rfl
    have hm : ((AlgebraTensorModule.congr (LinearEquiv.refl S S) (e.restrictScalars R)).toLinearMap
        ∘ₗ D.coaction ∘ₗ e.symm.toLinearMap) (e m) = E.lTensor S (D.coaction m) := by
      simp [E, congr_refl_apply]
    rw [hc', hm, ← LinearMap.lTensor_comp_apply,
      h1, LinearMap.lTensor_comp_apply, D.coassoc, ← LinearMap.lTensor_comp_apply, h2,
      LinearMap.lTensor_comp_apply]

lemma ofLinearEquiv_coaction_apply (e : M ≃ₗ[S] M') (m : M) :
    (D.ofLinearEquiv e).coaction (e m) =
      (e.toLinearMap.restrictScalars R).lTensor S (D.coaction m) := by
  simp [ofLinearEquiv, congr_refl_apply]

/-- The isomorphism `e` is an isomorphism from `D` to the transported descent datum. -/
lemma isHom_ofLinearEquiv (e : M ≃ₗ[S] M') : D.IsHom (D.ofLinearEquiv e) e.toLinearMap :=
  D.ofLinearEquiv_coaction_apply e

lemma mem_descent_ofLinearEquiv (e : M ≃ₗ[S] M') {m' : M'} :
    m' ∈ (D.ofLinearEquiv e).descent ↔ e.symm m' ∈ D.descent := by
  obtain ⟨m, rfl⟩ := e.surjective m'
  have h : (1 : S) ⊗ₜ[R] e m = (e.toLinearMap.restrictScalars R).lTensor S (1 ⊗ₜ m) := rfl
  rw [mem_descent, mem_descent, ofLinearEquiv_coaction_apply, LinearEquiv.symm_apply_apply, h]
  exact (LinearEquiv.lTensor S (e.restrictScalars R)).injective.eq_iff

end ofLinearEquiv

section baseChange

variable (R S) (N : Type*) [AddCommGroup N] [Module R N]

/-- The canonical descent datum on `S ⊗[R] N`, with coaction `s ⊗ n ↦ s ⊗ 1 ⊗ n`. -/
noncomputable def baseChange : DescentDatum R S (S ⊗[R] N) where
  coaction := (TensorProduct.mk R S N 1).baseChange S
  counit x := by
    induction x with
    | tmul s n => simp [smul_tmul']
    | add x y hx hy => simp only [map_add, hx, hy]
  coassoc x := by
    induction x with
    | tmul s n => simp
    | add x y hx hy => simp only [map_add, hx, hy]

@[simp]
lemma baseChange_coaction_tmul (s : S) (n : N) :
    (baseChange R S N).coaction (s ⊗ₜ n) = s ⊗ₜ (1 ⊗ₜ n) :=
  rfl

lemma one_tmul_mem_descent_baseChange (n : N) :
    (1 : S) ⊗ₜ[R] n ∈ (baseChange R S N).descent := by
  simp [mem_descent]

/-- The map from `N` to the descended module of the canonical descent datum on `S ⊗[R] N`. -/
noncomputable def toDescentBaseChange : N →ₗ[R] (baseChange R S N).descent :=
  (TensorProduct.mk R S N 1).codRestrict _ (one_tmul_mem_descent_baseChange R S N)

@[simp]
lemma coe_toDescentBaseChange (n : N) :
    (toDescentBaseChange R S N n : S ⊗[R] N) = 1 ⊗ₜ n :=
  rfl

/-- **Faithfully flat descent of modules** (exactness of the Amitsur complex). If `S` is
faithfully flat over `R`, an `R`-module `N` is the descended module of the canonical descent
datum on `S ⊗[R] N`: the elements of `S ⊗[R] N` whose two images in `S ⊗[R] S ⊗[R] N` agree are
exactly the `1 ⊗ n`. -/
theorem bijective_toDescentBaseChange [Module.FaithfullyFlat R S] :
    Function.Bijective (toDescentBaseChange R S N) := by
  refine (Module.FaithfullyFlat.lTensor_bijective_iff_bijective R S (N := N)
    (N' := (baseChange R S N).descent)
    (toDescentBaseChange R S N)).mp ?_
  have : ((baseChange R S N).descentEquiv.restrictScalars R : _ →ₗ[R] _) ∘ₗ
      (toDescentBaseChange R S N).lTensor S = LinearMap.id := by
    ext s n
    simp [smul_tmul']
  rw [← ((baseChange R S N).descentEquiv.restrictScalars R).bijective.of_comp_iff',
    ← LinearEquiv.coe_toLinearMap, ← LinearMap.coe_comp, this]
  exact Function.bijective_id

lemma isHom_baseChange {N' : Type*} [AddCommGroup N'] [Module R N'] (g : N →ₗ[R] N') :
    (baseChange R S N).IsHom (baseChange R S N') (g.baseChange S) := by
  intro x
  induction x with
  | tmul s n => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **Effective descent of modules, as descent data.** The isomorphism
`S ⊗[R] D.descent ≃ₗ[S] M` is compatible with the canonical descent datum on the source and `D`
on the target. -/
lemma isHom_descentEquiv {M : Type*} [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] (D : DescentDatum R S M) [Module.Flat R S] :
    (baseChange R S D.descent).IsHom D D.descentEquiv.toLinearMap := by
  intro x
  induction x with
  | tmul s m => simp [(mem_descent _).mp m.property, smul_tmul']
  | add x y hx hy => simp only [map_add, hx, hy]

/-- If `S` is faithfully flat over `R`, an `R`-module is linearly equivalent to the descended
module of the canonical descent datum on `S ⊗[R] N`. -/
noncomputable def descentBaseChangeEquiv [Module.FaithfullyFlat R S] :
    N ≃ₗ[R] (baseChange R S N).descent :=
  LinearEquiv.ofBijective _ (bijective_toDescentBaseChange R S N)

/-- **Faithfully flat descent of morphisms of modules.** If `S` is faithfully flat over `R`, the
`S`-linear maps `S ⊗[R] N →ₗ[S] S ⊗[R] N'` compatible with the canonical descent data are exactly
the base changes of `R`-linear maps `N →ₗ[R] N'`. -/
noncomputable def isHomBaseChangeEquiv [Module.FaithfullyFlat R S] (N' : Type*) [AddCommGroup N']
    [Module R N'] :
    {f : S ⊗[R] N →ₗ[S] S ⊗[R] N' // (baseChange R S N).IsHom (baseChange R S N') f} ≃
      (N →ₗ[R] N') :=
  ((baseChange R S N).isHomEquiv (baseChange R S N')).trans
    ((descentBaseChangeEquiv R S N).arrowCongr (descentBaseChangeEquiv R S N')).symm.toEquiv

@[simp]
lemma isHomBaseChangeEquiv_symm_apply [Module.FaithfullyFlat R S] (N' : Type*)
    [AddCommGroup N'] [Module R N'] (g : N →ₗ[R] N') :
    ((isHomBaseChangeEquiv R S N N').symm g : S ⊗[R] N →ₗ[S] S ⊗[R] N') = g.baseChange S := by
  have : isHomBaseChangeEquiv R S N N' ⟨g.baseChange S, isHom_baseChange R S N g⟩ = g := by
    ext n
    apply (descentBaseChangeEquiv R S N').injective
    ext1
    simp [isHomBaseChangeEquiv, descentBaseChangeEquiv]
  conv_lhs => rw [← this, Equiv.symm_apply_apply]

/-- The case `N = R` of `bijective_toDescentBaseChange`: if `S` is faithfully flat over `R`,
then `R → S ⇉ S ⊗[R] S` is exact. This is `Algebra.IsEffective.of_faithfullyFlat`. -/
theorem isEffective (S : Type*) [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S] :
    Algebra.IsEffective R S := by
  rw [Algebra.IsEffective, LinearMap.exact_iff]
  refine le_antisymm (fun s hs ↦ ?_) ?_
  · rw [LinearMap.mem_ker, Algebra.TensorProduct.includeLeftSubRight_apply, sub_eq_zero] at hs
    have hmem : s ⊗ₜ[R] (1 : R) ∈ (baseChange R S R).descent := by
      rw [mem_descent, baseChange_coaction_tmul]
      have := congrArg ((TensorProduct.rid R S).symm.toLinearMap.lTensor S) hs
      simpa using this
    obtain ⟨r, hr⟩ := (bijective_toDescentBaseChange R S R).surjective ⟨_, hmem⟩
    have := congrArg (TensorProduct.rid R S) (congrArg Subtype.val hr)
    simp only [coe_toDescentBaseChange, TensorProduct.rid_tmul, one_smul] at this
    exact ⟨r, by simpa [Algebra.smul_def] using this⟩
  · rintro _ ⟨r, rfl⟩
    exact Algebra.TensorProduct.includeLeftSubRight_algebraMap_zero r

end baseChange

end DescentDatum

end Module

namespace Algebra

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
variable (T : Type*) [Ring T] [Algebra S T] [Algebra R T] [IsScalarTower R S T]

/-- A descent datum on an `S`-algebra `T` relative to `R → S`: a descent datum on the
`S`-module `T` whose coaction `T → S ⊗[R] T` is multiplicative and unital. -/
structure DescentDatum extends Module.DescentDatum R S T where
  /-- The coaction is unital. -/
  coaction_one : coaction 1 = 1
  /-- The coaction is multiplicative. -/
  coaction_mul (x y : T) : coaction (x * y) = coaction x * coaction y

namespace DescentDatum

variable {R S T} (D : DescentDatum R S T)

/-- The coaction of an algebra descent datum, as an `S`-algebra homomorphism. -/
def coactionAlgHom : T →ₐ[S] S ⊗[R] T :=
  AlgHom.ofLinearMap D.coaction D.coaction_one D.coaction_mul

@[simp]
lemma coactionAlgHom_apply (x : T) : D.coactionAlgHom x = D.coaction x :=
  rfl

/-- The descended algebra: the `R`-subalgebra of `T` on which the coaction is `x ↦ 1 ⊗ x`. -/
def descent : Subalgebra R T :=
  D.toDescentDatum.descent.toSubalgebra
    (by simp [Module.DescentDatum.mem_descent, D.coaction_one, Algebra.TensorProduct.one_def])
    fun {x y} hx hy ↦ by
      rw [Module.DescentDatum.mem_descent] at hx hy ⊢
      simp [D.coaction_mul, hx, hy]

lemma mem_descent {x : T} : x ∈ D.descent ↔ D.coaction x = 1 ⊗ₜ x := Iff.rfl

@[simp]
lemma toSubmodule_descent : Subalgebra.toSubmodule D.descent = D.toDescentDatum.descent :=
  rfl

/-- **Effective descent of algebras along flat maps.** If `S` is flat over `R`, an `S`-algebra
with a descent datum is the base change of its descended algebra. -/
noncomputable def descentEquiv [Module.Flat R S] : S ⊗[R] D.descent ≃ₐ[S] T :=
  let e : S ⊗[R] D.descent ≃ₗ[S] T := D.toDescentDatum.descentEquiv
  have he (s : S) (x : D.descent) : e (s ⊗ₜ x) = s • (x : T) := rfl
  AlgEquiv.ofLinearEquiv e fun x y ↦ by
    induction x with
    | tmul s m =>
      induction y with
      | tmul t n => simp [he, mul_smul, smul_comm s t]
      | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']
    | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']

@[simp]
lemma descentEquiv_tmul [Module.Flat R S] (s : S) (x : D.descent) :
    D.descentEquiv (s ⊗ₜ x) = s • (x : T) :=
  rfl

/-- **Effective descent of commutative algebras along flat maps**, as a pushout square: if `S`
is flat over `R`, a commutative `S`-algebra `T` with a descent datum is `S ⊗[R]` its descended
algebra. -/
theorem isPushout {T : Type*} [CommRing T] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (D : DescentDatum R S T) [Module.Flat R S] : Algebra.IsPushout R S D.descent T :=
  ⟨D.toDescentDatum.isBaseChange⟩

section ofAlgEquiv

variable {T' : Type*} [Ring T'] [Algebra S T'] [Algebra R T'] [IsScalarTower R S T']

omit [Algebra S T] [IsScalarTower R S T] [Algebra S T'] [IsScalarTower R S T'] in
lemma lTensor_algHom_apply (f : T →ₐ[R] T') (x : S ⊗[R] T) :
    f.toLinearMap.lTensor S x = Algebra.TensorProduct.map (AlgHom.id S S) f x := by
  induction x with
  | tmul s t => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Transport of an algebra descent datum along an `S`-algebra isomorphism. -/
noncomputable def ofAlgEquiv (e : T ≃ₐ[S] T') : DescentDatum R S T' where
  __ := D.toDescentDatum.ofLinearEquiv e.toLinearEquiv
  coaction_one := by
    rw [← map_one e, ← AlgEquiv.toLinearEquiv_apply,
      Module.DescentDatum.ofLinearEquiv_coaction_apply, D.coaction_one]
    exact (lTensor_algHom_apply ((e : T →ₐ[S] T').restrictScalars R) 1).trans (map_one _)
  coaction_mul x y := by
    obtain ⟨a, rfl⟩ := e.surjective x
    obtain ⟨b, rfl⟩ := e.surjective y
    rw [← map_mul e]
    simp only [← AlgEquiv.toLinearEquiv_apply, Module.DescentDatum.ofLinearEquiv_coaction_apply,
      D.coaction_mul]
    simp only [AlgEquiv.toLinearEquiv_toLinearMap]
    exact (lTensor_algHom_apply ((e : T →ₐ[S] T').restrictScalars R) _).trans (map_mul _ _ _)

lemma ofAlgEquiv_coaction_apply (e : T ≃ₐ[S] T') (x : T) :
    (D.ofAlgEquiv e).coaction (e x) = (e.toLinearMap.restrictScalars R).lTensor S (D.coaction x) :=
  D.toDescentDatum.ofLinearEquiv_coaction_apply e.toLinearEquiv x

lemma mem_descent_ofAlgEquiv (e : T ≃ₐ[S] T') {x : T'} :
    x ∈ (D.ofAlgEquiv e).descent ↔ e.symm x ∈ D.descent :=
  D.toDescentDatum.mem_descent_ofLinearEquiv e.toLinearEquiv

end ofAlgEquiv

section baseChange

variable (R S) (A : Type*) [Ring A] [Algebra R A]

/-- The canonical descent datum on the `S`-algebra `S ⊗[R] A`, with coaction
`s ⊗ a ↦ s ⊗ 1 ⊗ a`. -/
noncomputable def baseChange : DescentDatum R S (S ⊗[R] A) where
  __ := Module.DescentDatum.baseChange R S A
  coaction_one := rfl
  coaction_mul x y := by
    induction x with
    | tmul s a =>
      induction y with
      | tmul t b => simp [Algebra.TensorProduct.tmul_mul_tmul]
      | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']
    | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']

@[simp]
lemma baseChange_coaction_tmul (s : S) (a : A) :
    (baseChange R S A).coaction (s ⊗ₜ a) = s ⊗ₜ (1 ⊗ₜ a) :=
  rfl

/-- **Faithfully flat descent of algebras.** If `S` is faithfully flat over `R`, an `R`-algebra
`A` is isomorphic to the descended algebra of the canonical descent datum on `S ⊗[R] A`. -/
noncomputable def descentBaseChangeEquiv [Module.FaithfullyFlat R S] :
    A ≃ₐ[R] (baseChange R S A).descent :=
  AlgEquiv.ofBijective
    ((Algebra.TensorProduct.includeRight (R := R) (A := S) (B := A)).codRestrict _
      fun a ↦ Module.DescentDatum.one_tmul_mem_descent_baseChange R S A a)
    (Module.DescentDatum.bijective_toDescentBaseChange R S A)

/-- **Effective descent of algebras, as descent data.** The isomorphism
`S ⊗[R] D.descent ≃ₐ[S] T` is compatible with the canonical descent datum on the source and `D`
on the target. -/
lemma isHom_descentEquiv {T : Type*} [Ring T] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (D : DescentDatum R S T) [Module.Flat R S] :
    (baseChange R S D.descent).IsHom D.toDescentDatum
      D.descentEquiv.toLinearEquiv.toLinearMap := by
  intro x
  induction x with
  | tmul s m =>
    simp [(mem_descent _).mp m.property, smul_tmul']
  | add x y hx hy => simp only [map_add, hx, hy]

@[simp]
lemma coe_descentBaseChangeEquiv_apply [Module.FaithfullyFlat R S] (a : A) :
    (descentBaseChangeEquiv R S A a : S ⊗[R] A) = 1 ⊗ₜ a :=
  rfl

end baseChange

end DescentDatum

end Algebra
