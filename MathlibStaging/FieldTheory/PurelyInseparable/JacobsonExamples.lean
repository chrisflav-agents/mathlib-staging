/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.FieldTheory.PurelyInseparable.Jacobson

/-!
# Examples: Jacobson's correspondence

Usage examples (tests) for `MathlibStaging.FieldTheory.PurelyInseparable.Jacobson`.
-/

open IntermediateField Module

variable {k K : Type*} [Field k] [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- An intermediate field `E ⊇ K ^ p k` of finite codimension is the field of constants of the
derivations vanishing on it, and `[K : E] = p ^ dim_K Der_E(K)`. -/
example (E : IntermediateField k K) (hE : ∀ x : K, x ^ p ∈ E) [FiniteDimensional E K] :
    constants (derivations E : Set (Derivation k K K)) = E ∧
      finrank E K = p ^ finrank K (derivations E) :=
  ⟨constants_derivations p hE, finrank_eq_pow_finrank_derivations p hE⟩

/-- A finite-dimensional restricted `K`-subspace `𝔤` of `Der_k(K)` is `Der_{K^𝔤}(K)`, and
`[K : K^𝔤] = p ^ dim_K 𝔤`. -/
example (𝔤 : Submodule K (Derivation k K K)) (h𝔤 : Derivation.IsRestrictedLieSubmodule p 𝔤)
    [FiniteDimensional K 𝔤] :
    derivations (constants (𝔤 : Set (Derivation k K K))) = 𝔤 ∧
      finrank (constants (𝔤 : Set (Derivation k K K))) K = p ^ finrank K 𝔤 :=
  ⟨h𝔤.derivations_constants, h𝔤.finrank_constants⟩

/-- Derivations separate the elements of `K` from those of `E`. -/
example (E : IntermediateField k K) (hE : ∀ x : K, x ^ p ∈ E) [FiniteDimensional E K] {y : K}
    (hy : y ∉ E) : ∃ D ∈ derivations E, D y = 1 :=
  exists_mem_derivations_apply_eq_one p hE hy

/-- Jacobson's correspondence reverses inclusions. -/
example (E E' : {E : IntermediateField k K // (∀ x : K, x ^ p ∈ E) ∧ FiniteDimensional E K}) :
    jacobsonOrderIso k K p E ≤ jacobsonOrderIso k K p E' ↔ E ≤ E' :=
  (jacobsonOrderIso k K p).le_iff_le

/-- For finite `K / k` with `K ^ p ⊆ k`, all intermediate fields are fields of constants. -/
example [FiniteDimensional k K] (hk : ∀ x : K, x ^ p ∈ (⊥ : IntermediateField k K))
    (E : IntermediateField k K) :
    (jacobsonOrderIsoOfFiniteDimensional k K p hk).symm
      (jacobsonOrderIsoOfFiniteDimensional k K p hk E) = E :=
  (jacobsonOrderIsoOfFiniteDimensional k K p hk).symm_apply_apply E

/-- The `K`-span of commuting derivations that contains their `p`-th powers is restricted, with
the same constants. This is the form in which a commutative restricted Lie algebra over `k`
enters (for instance the Lie algebra of an abelian variety, acting on its function field). -/
example (S : Set (Derivation k K K)) (hS : ∀ D ∈ S, ∀ D' ∈ S, ⁅D, D'⁆ = 0)
    (hpS : ∀ D ∈ S, D.iterateExpChar p ∈ Submodule.span K S) :
    Derivation.IsRestrictedLieSubmodule p (Submodule.span K S) ∧
      constants (Submodule.span K S : Set (Derivation k K K)) = constants S :=
  ⟨Derivation.isRestrictedLieSubmodule_span p hS hpS, constants_span S⟩

/-- A simple extension by a `p`-th root has degree `p`. -/
example {F L : Type*} [Field F] [Field L] [Algebra F L] [CharP L p] {x : L} {a : F}
    (ha : algebraMap F L a = x ^ p) (hx : x ∉ (⊥ : IntermediateField F L)) :
    finrank F F⟮x⟯ = p :=
  finrank_adjoin_simple_of_pow_mem p ha hx

/-- An element lies in the bottom intermediate field of `K / E` if and only if it lies in `E`,
and the bottom subspace of derivations has all of `K` as constants. -/
example (E : IntermediateField k K) (y : K) :
    (y ∈ (⊥ : IntermediateField E K) ↔ y ∈ E) ∧
      constants (((⊥ : Submodule K (Derivation k K K)) : Set (Derivation k K K))) = ⊤ :=
  ⟨mem_bot_iff_mem, constants_bot⟩

/-- Evaluation of derivations is linear, and the commutator is a derivation in each argument with
respect to scalars. -/
example (x c : K) (D D' : Derivation k K K) :
    Derivation.evalLinearMap k K x D = D x ∧
      ⁅D, c • D'⁆ = c • ⁅D, D'⁆ + D c • D' ∧ ⁅c • D, D'⁆ = c • ⁅D, D'⁆ - D' c • D :=
  ⟨rfl, D.commutator_smul_right D' c, D.commutator_smul_left D' c⟩

/-- If `D x = 1`, then `D ^ m (x ^ m) = m!`. -/
example (D : Derivation k K K) {x : K} (hx : D x = 1) (m : ℕ) :
    (⇑D)^[m] (x ^ m) = m.factorial :=
  D.iterate_pow_self_of_apply_eq_one hx m

/-- Over a perfect field, an element of a field essentially of finite type killed by all
derivations is a `p`-th power; such a field is finite over every intermediate field containing
`K ^ p`. -/
example [PerfectField k] [Algebra.EssFiniteType k K] {x : K}
    (hx : ∀ D : Derivation k K K, D x = 0) (E : IntermediateField k K) (hE : ∀ y : K, y ^ p ∈ E) :
    (∃ y : K, y ^ p = x) ∧ FiniteDimensional E K :=
  ⟨exists_pow_eq_of_forall_derivation_apply_eq_zero p hx, finiteDimensional_of_forall_pow_mem p hE⟩
