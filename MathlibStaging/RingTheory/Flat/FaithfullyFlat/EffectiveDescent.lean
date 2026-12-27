/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# Test
-/

@[expose] public section

open TensorProduct

namespace Module

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
variable (M : Type*) [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]

/-- The action map `S ⊗[R] M →ₗ[S] M`, `s ⊗ m ↦ s • m`. -/
noncomputable def DescentDatum.smulMap : S ⊗[R] M →ₗ[S] M :=
  ((LinearMap.id : M →ₗ[S] M).restrictScalars R).liftBaseChange S

@[simp]
lemma DescentDatum.smulMap_tmul (s : S) (m : M) : DescentDatum.smulMap R S M (s ⊗ₜ m) = s • m :=
  rfl

/-- A descent datum. -/
structure DescentDatum where
  /-- The coaction. -/
  coaction : M →ₗ[S] S ⊗[R] M
  counit (m : M) : DescentDatum.smulMap R S M (coaction m) = m
  coassoc (m : M) : (coaction.restrictScalars R).lTensor S (coaction m) =
    (TensorProduct.mk R S M 1).lTensor S (coaction m)

namespace DescentDatum

variable {R S M} (D : DescentDatum R S M)

/-- The descended module. -/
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
  | tmul s m => simpa using congrArg (s ⊗ₜ[R] ·) m.2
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

/-- If `S` is faithfully flat over `R`, an `R`-module is linearly equivalent to the descended
module of the canonical descent datum on `S ⊗[R] N`. -/
noncomputable def descentBaseChangeEquiv [Module.FaithfullyFlat R S] :
    N ≃ₗ[R] (baseChange R S N).descent :=
  LinearEquiv.ofBijective _ (bijective_toDescentBaseChange R S N)

end baseChange

end DescentDatum

end Module
