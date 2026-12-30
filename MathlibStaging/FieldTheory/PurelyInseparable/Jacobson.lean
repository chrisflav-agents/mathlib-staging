/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.RingTheory.Derivation.Hochschild
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.FieldTheory.Relrank
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.Algebra.CharP.Algebra
public import MathlibStaging.RingTheory.Derivation.Lie
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.Perfect

/-!
# Jacobson's Galois correspondence for purely inseparable extensions of exponent one

Let `K` be a field of prime characteristic `p` and `k` a subfield. Jacobson's theorem is a Galois
correspondence for the intermediate fields `E` of `K / k` containing `K ^ p`, with the
derivations of `K` in place of the automorphisms: the maps `E ↦ Der_E(K)` and
`𝔤 ↦ K^𝔤 = {x | D x = 0 for all D ∈ 𝔤}` are mutually inverse order-reversing bijections between
the intermediate fields `K ^ p k ⊆ E ⊆ K` with `[K : E]` finite and the finite-dimensional
`K`-subspaces of `Der_k(K)` that are restricted Lie subalgebras (stable under the bracket and under
`D ↦ D ^ p`), and `[K : K^𝔤] = p ^ dim_K 𝔤`.

## Main definitions

* `IntermediateField.constants S`: the common constants `K^S` of a set `S` of derivations.
* `IntermediateField.derivations E`: the derivations of `K` vanishing on `E`, as a `K`-subspace of
  `Der_k(K)`.
* `Derivation.IsRestrictedLieSubmodule p 𝔤`: `𝔤` is stable under the bracket and `D ↦ D ^ p`.
* `IntermediateField.jacobsonOrderIso`: Jacobson's correspondence, as an order isomorphism.
* `IntermediateField.jacobsonOrderIsoOfFiniteDimensional`: the correspondence between all
  intermediate fields and all restricted `K`-subspaces when `K / k` is finite and `K ^ p ⊆ k`.

## Main results

* `IntermediateField.exists_mem_derivations_apply_eq_one`: if `K ^ p ⊆ E` and `[K : E]` is finite,
  every `y ∉ E` has a derivation `D` vanishing on `E` with `D y = 1`.
* `IntermediateField.constants_derivations`: `K^{Der_E(K)} = E`.
* `Derivation.IsRestrictedLieSubmodule.derivations_constants`: `Der_{K^𝔤}(K) = 𝔤`.
* `Derivation.IsRestrictedLieSubmodule.finrank_constants`,
  `IntermediateField.finrank_eq_pow_finrank_derivations`: the degree formula
  `[K : K^𝔤] = p ^ dim_K 𝔤`.
* `Derivation.isRestrictedLieSubmodule_span`: the `K`-span of pairwise commuting derivations is
  restricted if it contains their `p`-th powers (by Hochschild's formula).

## Implementation notes

The degree formula and `Der_{K^𝔤}(K) = 𝔤` are proved by induction on `dim_K 𝔤`, without
`p`-bases or the Jacobson–Bourbaki theorem. Choose `D₀ ∈ 𝔤` and `x` with `D₀ x = 1`; then
`𝔥 = {D ∈ 𝔤 | D x = 0}` is restricted of codimension one. `D₀` preserves `F = K^𝔥` (as
`⁅D₀, 𝔥⁆ ⊆ 𝔥`), its constants in `F` are `K^𝔤`, and `D₀ ^ p` vanishes on `F` (as `D₀ ^ p ∈ 𝔥`).
Peeling off the top term `(D₀^m y / m!) x^m` shows that `F = K^𝔤⟮x⟯`, of degree `p` over `K^𝔤`
(`IntermediateField.mem_adjoin_simple_of_iterate_eq_zero`). The existence of derivations is
proved by induction on `[K : E]`: if `K ≠ E⟮y⟯`, pass to `E⟮z⟯` for some `z ∉ E⟮y⟯`, which does
not contain `y` by comparing degrees; if `K = E⟮y⟯ = E[X] / (X ^ p - y ^ p)`, lift `d / dX`.

## References

* N. Jacobson, *Galois theory of purely inseparable fields of exponent one*, Amer. J. Math. 66
  (1944), 645–648.
-/

@[expose] public section

open Module Polynomial

section simple

variable {F L : Type*} [Field F] [Field L] [Algebra F L] (p : ℕ) [Fact p.Prime] [CharP L p]
  {x : L} {a : F}

namespace IntermediateField

/-- If `x ∉ F` and `x ^ p = a ∈ F`, the minimal polynomial of `x` over `F` is `X ^ p - a`.
See `IsPurelyInseparable.minpoly_eq_X_pow_sub_C` for the general form `X ^ (p ^ n) - a` in a purely
inseparable extension. -/
lemma minpoly_eq_X_pow_sub_C_of_notMem_bot (ha : algebraMap F L a = x ^ p)
    (hx : x ∉ (⊥ : IntermediateField F L)) : minpoly F x = X ^ p - C a := by
  have hp := (Fact.out : p.Prime)
  refine (minpoly.eq_of_irreducible_of_monic (irreducible_X_pow_sub_C_of_prime hp fun b hb ↦ hx ?_)
    (by simp [ha]) (monic_X_pow_sub_C a hp.ne_zero)).symm
  have : algebraMap F L b = x := frobenius_inj L p (by simp [frobenius_def, ← map_pow, hb, ha])
  exact this ▸ algebraMap_mem _ b

/-- If `x ∉ F` and `x ^ p ∈ F`, then `[F⟮x⟯ : F] = p`. -/
lemma finrank_adjoin_simple_of_pow_mem (ha : algebraMap F L a = x ^ p)
    (hx : x ∉ (⊥ : IntermediateField F L)) : finrank F F⟮x⟯ = p := by
  have hp := (Fact.out : p.Prime)
  have hint : IsIntegral F x := ⟨X ^ p - C a, monic_X_pow_sub_C a hp.ne_zero, by simp [ha]⟩
  rw [adjoin.finrank hint, minpoly_eq_X_pow_sub_C_of_notMem_bot p ha hx,
    natDegree_X_pow_sub_C]

/-- If `L = F⟮x⟯` with `x ∉ F` and `x ^ p ∈ F`, then there is an `F`-derivation `d / dx` of `L`
with `D x = 1`. -/
lemma exists_derivation_apply_eq_one_of_adjoin_eq_top (ha : algebraMap F L a = x ^ p)
    (hx : x ∉ (⊥ : IntermediateField F L)) (htop : F⟮x⟯ = ⊤) :
    ∃ D : Derivation F L L, D x = 1 := by
  have hp := (Fact.out : p.Prime)
  have hint : IsIntegral F x := ⟨X ^ p - C a, monic_X_pow_sub_C a hp.ne_zero, by simp [ha]⟩
  have hsurj : Function.Surjective (aeval (R := F) x) := fun z ↦ by
    have hz : z ∈ (F⟮x⟯).toSubalgebra := htop ▸ mem_top
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hz
    exact hz
  have : CharP F p := ((algebraMap F L).charP_iff_charP p).mpr ‹_›
  refine ⟨Derivation.liftOfSurjective hsurj (d := derivative') fun g hg ↦ ?_, ?_⟩
  · obtain ⟨h, rfl⟩ := minpoly.dvd F x hg
    rw [minpoly_eq_X_pow_sub_C_of_notMem_bot p ha hx] at hg ⊢
    simp [derivative_X_pow, ha]
  · simpa using Derivation.liftOfSurjective_apply hsurj (d := derivative') _ X

end IntermediateField

end simple

namespace IntermediateField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The common constants `K^S = {x | D x = 0 for all D ∈ S}` of a set `S` of derivations of `K`,
an intermediate field of `K / k`. -/
def constants (S : Set (Derivation k K K)) : IntermediateField k K where
  carrier := {x | ∀ D ∈ S, D x = 0}
  mul_mem' {x y} hx hy D hD := by simp [hx D hD, hy D hD]
  add_mem' {x y} hx hy D hD := by simp [hx D hD, hy D hD]
  algebraMap_mem' c D _ := D.map_algebraMap c
  inv_mem' x hx D hD := by simp [Derivation.leibniz_inv, hx D hD]

lemma mem_constants {S : Set (Derivation k K K)} {x : K} :
    x ∈ constants S ↔ ∀ D ∈ S, D x = 0 := Iff.rfl

/-- The derivations of `K` vanishing on an intermediate field `E`, a `K`-subspace of the
`k`-derivations of `K`. -/
def derivations (E : IntermediateField k K) : Submodule K (Derivation k K K) where
  carrier := {D | ∀ x ∈ E, D x = 0}
  add_mem' {D D'} hD hD' x hx := by simp [hD x hx, hD' x hx]
  zero_mem' _ _ := rfl
  smul_mem' c D hD x hx := by simp [hD x hx]

lemma mem_derivations {E : IntermediateField k K} {D : Derivation k K K} :
    D ∈ derivations E ↔ ∀ x ∈ E, D x = 0 := Iff.rfl

lemma le_constants_iff {E : IntermediateField k K} {S : Set (Derivation k K K)} :
    E ≤ constants S ↔ S ⊆ derivations E :=
  ⟨fun h D hD _ hx ↦ h hx D hD, fun h _ hx _ hD ↦ h hD _ hx⟩

/-- `E ↦ Der_E(K)` and `S ↦ K^S` form an antitone Galois connection. -/
lemma gc_derivations_constants :
    GaloisConnection (fun E : IntermediateField k K ↦ OrderDual.toDual (derivations E))
      (fun 𝔤 ↦ constants ((OrderDual.ofDual 𝔤 : Submodule K (Derivation k K K)) :
        Set (Derivation k K K))) :=
  fun _ _ ↦ le_constants_iff.symm

lemma le_constants_derivations (E : IntermediateField k K) :
    E ≤ constants (derivations E : Set (Derivation k K K)) :=
  le_constants_iff.mpr subset_rfl

lemma le_derivations_constants (𝔤 : Submodule K (Derivation k K K)) :
    𝔤 ≤ derivations (constants (𝔤 : Set (Derivation k K K))) :=
  le_constants_iff.mp le_rfl

lemma derivations_antitone : Antitone (derivations (k := k) (K := K)) :=
  fun _ _ h _ hD x hx ↦ hD x (h hx)

lemma constants_antitone : Antitone (constants (k := k) (K := K)) :=
  fun _ _ h _ hx D hD ↦ hx D (h hD)

lemma constants_span (S : Set (Derivation k K K)) :
    constants (Submodule.span K S : Set (Derivation k K K)) = constants S := by
  refine le_antisymm (constants_antitone Submodule.subset_span) fun x hx D hD ↦ ?_
  induction hD using Submodule.span_induction with
  | mem D hD => exact hx D hD
  | zero => rfl
  | add _ _ _ _ h h' => rw [add_apply, h, h', add_zero]
  | smul c _ _ h => rw [smul_apply, h, smul_zero]

lemma constants_bot :
    constants (((⊥ : Submodule K (Derivation k K K)) : Set (Derivation k K K))) = ⊤ :=
  eq_top_iff.mpr fun x _ D hD ↦ by rw [(Submodule.mem_bot K).mp hD, zero_apply]

@[simp]
lemma derivations_top : derivations (⊤ : IntermediateField k K) = ⊥ := by
  ext D
  simp only [mem_derivations, mem_top, true_implies, Submodule.mem_bot]
  exact ⟨fun h ↦ Derivation.ext h, fun h _ ↦ by simp [h]⟩

variable (p : ℕ) [CharP K p]

lemma pow_mem_constants (S : Set (Derivation k K K)) (x : K) : x ^ p ∈ constants S := by
  intro D _
  simp [Derivation.leibniz_pow, nsmul_eq_mul]

end IntermediateField

namespace IntermediateField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- An element of `K` lies in the bottom intermediate field of `K / E` if and only if it lies in
`E`. -/
@[simp]
lemma mem_bot_iff_mem {E : IntermediateField k K} {y : K} :
    y ∈ (⊥ : IntermediateField E K) ↔ y ∈ E :=
  ⟨fun ⟨e, he⟩ ↦ he ▸ e.property, fun hy ↦ ⟨⟨y, hy⟩, rfl⟩⟩

lemma finrank_adjoin_simple_of_forall_pow_mem {E : IntermediateField k K} (hE : ∀ x : K, x ^ p ∈ E)
    {y : K} (hy : y ∉ E) : finrank E E⟮y⟯ = p :=
  finrank_adjoin_simple_of_pow_mem p (a := ⟨y ^ p, hE y⟩) rfl (mem_bot_iff_mem.not.mpr hy)

/-- **Existence of derivations.** If `K ^ p ⊆ E` and `K / E` is finite, then for `y ∉ E` there is a
derivation of `K` vanishing on `E` with `D y = 1`. -/
theorem exists_mem_derivations_apply_eq_one {E : IntermediateField k K}
    (hE : ∀ x : K, x ^ p ∈ E) [FiniteDimensional E K] {y : K} (hy : y ∉ E) :
    ∃ D ∈ derivations E, D y = 1 := by
  induction h : finrank E K using Nat.strong_induction_on generalizing E with
  | _ n ih =>
  by_cases htop : E⟮y⟯ = ⊤
  · obtain ⟨D, hD⟩ := exists_derivation_apply_eq_one_of_adjoin_eq_top p (a := ⟨y ^ p, hE y⟩) rfl
      (mem_bot_iff_mem.not.mpr hy) htop
    exact ⟨D.restrictScalars k, fun x hx ↦ D.map_algebraMap ⟨x, hx⟩, hD⟩
  obtain ⟨z, hz⟩ : ∃ z, z ∉ E⟮y⟯ := by
    by_contra! H
    exact htop (eq_top_iff.mpr fun z _ ↦ H z)
  have hzE : z ∉ E := fun h ↦ hz (algebraMap_mem E⟮y⟯ ⟨z, h⟩)
  set E₂ := (E⟮z⟯).restrictScalars k
  have hle : E ≤ E₂ := fun x hx ↦ algebraMap_mem E⟮z⟯ ⟨x, hx⟩
  have hrel : relfinrank E E₂ = p := by
    have : extendScalars hle = E⟮z⟯ := IntermediateField.ext fun _ ↦ Iff.rfl
    rw [relfinrank_eq_finrank_of_le hle, this, finrank_adjoin_simple_of_forall_pow_mem p hE hzE]
  have : FiniteDimensional E₂ K := FiniteDimensional.right E E₂ K
  have hy₂ : y ∉ E₂ := by
    intro hyz
    have hle' : E⟮y⟯ ≤ E⟮z⟯ := adjoin_simple_le_iff.mpr hyz
    have := eq_of_le_of_finrank_eq hle' (by
      rw [finrank_adjoin_simple_of_forall_pow_mem p hE hy,
        finrank_adjoin_simple_of_forall_pow_mem p hE hzE])
    exact hz (this ▸ mem_adjoin_simple_self E z)
  obtain ⟨D, hD, hDy⟩ := ih (finrank E₂ K) (by
    rw [← h, ← relfinrank_mul_finrank_top hle, hrel]
    have := (Fact.out : p.Prime).one_lt
    have : 0 < finrank E₂ K := finrank_pos
    nlinarith) (fun x ↦ hle (hE x)) hy₂ rfl
  exact ⟨D, derivations_antitone hle hD, hDy⟩

/-- **Jacobson's correspondence, first half.** If `K ^ p ⊆ E` and `K / E` is finite, then `E` is
the field of constants of the derivations of `K` vanishing on `E`. -/
theorem constants_derivations {E : IntermediateField k K} (hE : ∀ x : K, x ^ p ∈ E)
    [FiniteDimensional E K] : constants (derivations E : Set (Derivation k K K)) = E := by
  refine le_antisymm (fun y hy ↦ ?_) (le_constants_derivations E)
  by_contra hyE
  obtain ⟨D, hD, hDy⟩ := exists_mem_derivations_apply_eq_one p hE hyE
  exact one_ne_zero (hDy ▸ hy D hD)

omit [Fact p.Prime] [CharP K p] in
/-- If `K / E` is finite, the derivations of `K` vanishing on `E` form a finite-dimensional
`K`-vector space. -/
instance finiteDimensional_derivations (E : IntermediateField k K) [FiniteDimensional E K] :
    FiniteDimensional K (derivations E) := by
  let b := Module.finBasis E K
  let Φ : derivations E →ₗ[K] (Fin (finrank E K) → K) :=
    { toFun D i := D.val (b i)
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
  refine Module.Finite.of_injective Φ fun D D' hDD' ↦ Subtype.ext <| Derivation.ext fun z ↦ ?_
  rw [← sub_eq_zero, ← sub_apply]
  have hb (i) : (D.val - D'.val) (b i) = 0 := by
    simpa [sub_eq_zero, Φ] using congr_fun hDD' i
  rw [← b.sum_repr z, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Algebra.smul_def, Derivation.leibniz, hb, smul_zero, zero_add, sub_apply, algebraMap_apply,
    D.property _ (b.repr z i).property, D'.property _ (b.repr z i).property, sub_zero, smul_zero]

end IntermediateField

namespace Derivation

variable {k K : Type*} [Field k] [Field K] [Algebra k K] (p : ℕ) [ExpChar K p]

/-- A `K`-subspace `𝔤` of the `k`-derivations of `K` is a *restricted Lie subalgebra* if it is
stable under the Lie bracket and under `D ↦ D ^ p`. -/
structure IsRestrictedLieSubmodule (𝔤 : Submodule K (Derivation k K K)) : Prop where
  lie_mem {D D' : Derivation k K K} : D ∈ 𝔤 → D' ∈ 𝔤 → ⁅D, D'⁆ ∈ 𝔤
  iterateExpChar_mem {D : Derivation k K K} : D ∈ 𝔤 → D.iterateExpChar p ∈ 𝔤

end Derivation

namespace IntermediateField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] (p : ℕ) [ExpChar K p]

/-- The derivations of `K` vanishing on `E` form a restricted Lie subalgebra. -/
lemma isRestrictedLieSubmodule_derivations (E : IntermediateField k K) :
    Derivation.IsRestrictedLieSubmodule p (derivations E) where
  lie_mem {D D'} hD hD' x hx := by rw [Derivation.commutator_apply, hD x hx, hD' x hx]; simp
  iterateExpChar_mem {D} hD x hx := by
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel (expChar_pos K p)).symm⟩
    rw [Derivation.iterateExpChar_apply, hq, Function.iterate_succ_apply, hD x hx,
      iterate_map_zero]

end IntermediateField

namespace IntermediateField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- Let `D` be a derivation of `K` with `D x = 1` preserving an intermediate field `F ∋ x`, such
that the constants of `D` in `F` lie in `E`, and `E` is made of constants of `D`. Then the
elements `y ∈ F` with `D ^ p y = 0` lie in `E⟮x⟯`. -/
lemma mem_adjoin_simple_of_iterate_eq_zero {E F : IntermediateField k K}
    {D : Derivation k K K} {x : K} (hx : D x = 1) (hxF : x ∈ F) (hE : ∀ c ∈ E, D c = 0)
    (hEF : E ≤ F) (hF : ∀ y ∈ F, D y ∈ F) (hFE : ∀ y ∈ F, D y = 0 → y ∈ E) {y : K}
    (hy : y ∈ F) (hy₀ : (⇑D)^[p] y = 0) : y ∈ E⟮x⟯ := by
  have hp := (Fact.out : p.Prime)
  have hiter (m : ℕ) : ∀ y ∈ F, (⇑D)^[m] y ∈ F := by
    induction m with
    | zero => exact fun y hy ↦ hy
    | succ m ih => exact fun y hy ↦ Function.iterate_succ_apply' (⇑D) m y ▸ hF _ (ih y hy)
  suffices ∀ m ≤ p, ∀ y ∈ F, (⇑D)^[m] y = 0 → y ∈ E⟮x⟯ from this p le_rfl y hy hy₀
  intro m
  induction m with
  | zero =>
    intro _ y _ hy₀
    rw [Function.iterate_zero_apply] at hy₀
    exact hy₀ ▸ zero_mem _
  | succ m ih =>
    intro hm y hy hy₀
    have hzF : (⇑D)^[m] y ∈ F := hiter m y hy
    have hzE : (⇑D)^[m] y ∈ E := hFE _ hzF (by rwa [← Function.iterate_succ_apply' (⇑D) m y])
    have hfac : (m.factorial : K) ≠ 0 := by
      rw [ne_eq, CharP.cast_eq_zero_iff K p, hp.dvd_factorial]
      omega
    set c := (⇑D)^[m] y / m.factorial
    have hcE : c ∈ E := div_mem hzE (natCast_mem E _)
    have hy' : y - x ^ m * c ∈ E⟮x⟯ := by
      refine ih (by omega) _ (sub_mem hy (mul_mem (pow_mem hxF m) (hEF hcE))) ?_
      rw [iterate_map_sub, Derivation.iterate_mul_of_apply_eq_zero _ (hE c hcE),
        Derivation.iterate_pow_self_of_apply_eq_one _ hx, mul_div_cancel₀ _ hfac, sub_self]
    have hxc : x ^ m * c ∈ E⟮x⟯ :=
      mul_mem (pow_mem (mem_adjoin_simple_self E x) m) (algebraMap_mem E⟮x⟯ ⟨c, hcE⟩)
    simpa using add_mem hy' hxc

/-- The induction step of Jacobson's correspondence: the statement for `𝔤` follows from the
statement for the restricted subspace `𝔥 = {D ∈ 𝔤 | D x = 0}` of codimension one. -/
private lemma jacobson_aux (n : ℕ) : ∀ 𝔤 : Submodule K (Derivation k K K),
    Derivation.IsRestrictedLieSubmodule p 𝔤 →
    FiniteDimensional K 𝔤 → finrank K 𝔤 = n →
    FiniteDimensional (constants (𝔤 : Set (Derivation k K K))) K ∧
      finrank (constants (𝔤 : Set (Derivation k K K))) K = p ^ n ∧
      derivations (constants (𝔤 : Set (Derivation k K K))) = 𝔤 := by
  have hp := (Fact.out : p.Prime)
  induction n with
  | zero =>
    intro 𝔤 _ _ h
    rw [Submodule.finrank_eq_zero] at h
    subst h
    rw [constants_bot, derivations_top, pow_zero]
    exact ⟨Module.finite_of_finrank_eq_succ IntermediateField.finrank_top,
      IntermediateField.finrank_top, rfl⟩
  | succ n ih =>
  intro 𝔤 h𝔤 _ hn
  -- a derivation `D₀ ∈ 𝔤` and an element `x` with `D₀ x = 1`
  obtain ⟨D₁, hD₁, hD₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := 𝔤) fun h ↦ by
    rw [h, finrank_bot] at hn
    exact Nat.succ_ne_zero n hn.symm
  obtain ⟨x, hx⟩ : ∃ x, D₁ x ≠ 0 := by
    by_contra! H
    exact hD₁0 (Derivation.ext H)
  set D₀ := (D₁ x)⁻¹ • D₁
  have hD₀ : D₀ ∈ 𝔤 := 𝔤.smul_mem _ hD₁
  have hD₀x : D₀ x = 1 := by simp [D₀, hx]
  -- the subspace `𝔥 = {D ∈ 𝔤 | D x = 0}`
  set 𝔥 := 𝔤 ⊓ LinearMap.ker (Derivation.evalLinearMap k K x)
  have mem_𝔥 {D : Derivation k K K} : D ∈ 𝔥 ↔ D ∈ 𝔤 ∧ D x = 0 := Iff.rfl
  have hproj {D : Derivation k K K} (hD : D ∈ 𝔤) : D - D x • D₀ ∈ 𝔥 :=
    mem_𝔥.mpr ⟨sub_mem hD (𝔤.smul_mem _ hD₀), by simp [hD₀x]⟩
  have h𝔥 : Derivation.IsRestrictedLieSubmodule p 𝔥 :=
    { lie_mem := fun {D D'} hD hD' ↦ mem_𝔥.mpr ⟨h𝔤.lie_mem hD.1 hD'.1, by
        rw [Derivation.commutator_apply, (mem_𝔥.mp hD).2, (mem_𝔥.mp hD').2, map_zero, map_zero,
          sub_zero]⟩
      iterateExpChar_mem := fun {D} hD ↦ mem_𝔥.mpr ⟨h𝔤.iterateExpChar_mem hD.1, by
        obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.pos).symm⟩
        rw [Derivation.iterateExpChar_apply, hq, Function.iterate_succ_apply, (mem_𝔥.mp hD).2,
          iterate_map_zero]⟩ }
  have : FiniteDimensional K 𝔥 := Submodule.finiteDimensional_of_le (inf_le_left : 𝔥 ≤ 𝔤)
  have hfin𝔥 : finrank K 𝔥 = n := by
    have hsup : 𝔥 ⊔ K ∙ D₀ = 𝔤 := le_antisymm
      (sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).mpr hD₀)) fun D hD ↦
        Submodule.mem_sup.mpr ⟨_, hproj hD, _, Submodule.smul_mem _ _
          (Submodule.mem_span_singleton_self D₀), sub_add_cancel D _⟩
    have hinf : 𝔥 ⊓ K ∙ D₀ = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun D ⟨hD, hD'⟩ ↦ ?_
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hD'
      have : c = 0 := by simpa [hD₀x] using (mem_𝔥.mp hD).2
      simp [this]
    have h := Submodule.finrank_sup_add_finrank_inf_eq 𝔥 (K ∙ D₀)
    rw [hsup, hinf, finrank_bot, add_zero, hn,
      finrank_span_singleton fun h ↦ by simp [h] at hD₀x] at h
    omega
  obtain ⟨hFfin, hFrank, hFder⟩ := ih 𝔥 h𝔥 this hfin𝔥
  set E := constants (𝔤 : Set (Derivation k K K))
  set F := constants (𝔥 : Set (Derivation k K K))
  have hEF : E ≤ F := constants_antitone fun _ hD ↦ hD.1
  have hxF : x ∈ F := fun D hD ↦ (mem_𝔥.mp hD).2
  have hE : ∀ c ∈ E, D₀ c = 0 := fun c hc ↦ hc D₀ hD₀
  -- `D₀` preserves `F`, its constants in `F` lie in `E`, and `D₀ ^ p` vanishes on `F`
  have hF : ∀ y ∈ F, D₀ y ∈ F := by
    intro y hy D hD
    have hlie : ⁅D₀, D⁆ ∈ 𝔥 := mem_𝔥.mpr ⟨h𝔤.lie_mem hD₀ hD.1, by
      rw [Derivation.commutator_apply, (mem_𝔥.mp hD).2, hD₀x, map_zero, D.map_one_eq_zero,
        sub_zero]⟩
    have := hy _ hlie
    rwa [Derivation.commutator_apply, hy D hD, map_zero, zero_sub, neg_eq_zero] at this
  have hFE : ∀ y ∈ F, D₀ y = 0 → y ∈ E := by
    intro y hy hy₀ D hD
    have := hy _ (hproj hD)
    rwa [sub_apply, smul_apply, hy₀, smul_zero, sub_zero] at this
  have hpF : ∀ y ∈ F, (⇑D₀)^[p] y = 0 := by
    intro y hy
    obtain ⟨q, hq⟩ : ∃ q, p = q + 2 := ⟨p - 2, (Nat.sub_add_cancel hp.two_le).symm⟩
    have : D₀.iterateExpChar p ∈ 𝔥 := mem_𝔥.mpr ⟨h𝔤.iterateExpChar_mem hD₀, by
      rw [Derivation.iterateExpChar_apply, hq, Function.iterate_succ_apply,
        Function.iterate_succ_apply, hD₀x, D₀.map_one_eq_zero, iterate_map_zero]⟩
    rw [← Derivation.iterateExpChar_apply]
    exact hy _ this
  -- hence `F = E⟮x⟯` has degree `p` over `E`
  have hext : extendScalars hEF = E⟮x⟯ := le_antisymm
    (fun y hy ↦ mem_adjoin_simple_of_iterate_eq_zero p hD₀x hxF hE hEF hF hFE hy (hpF y hy))
    (adjoin_simple_le_iff.mpr hxF)
  have hxE : x ∉ E := fun h ↦ by simpa [hD₀x] using h D₀ hD₀
  have hrel : relfinrank E F = p := by
    rw [relfinrank_eq_finrank_of_le hEF, hext,
      finrank_adjoin_simple_of_forall_pow_mem p (pow_mem_constants p _) hxE]
  have hErank : finrank E K = p ^ (n + 1) := by
    rw [← relfinrank_mul_finrank_top hEF, hrel, hFrank, pow_succ, mul_comm]
  refine ⟨Module.finite_of_finrank_pos (hErank ▸ pow_pos hp.pos _), hErank,
    le_antisymm (fun D hD ↦ ?_) (le_derivations_constants 𝔤)⟩
  -- a derivation vanishing on `E` is `D x • D₀` plus a derivation vanishing on `F = E⟮x⟯`
  have hD' : D - D x • D₀ ∈ derivations F := by
    have hle : E ≤ constants {D - D x • D₀} := by
      rintro c hc _ rfl
      simp [hD c hc, hE c hc]
    have : E⟮x⟯ ≤ extendScalars hle := adjoin_simple_le_iff.mpr <| by
      rintro _ rfl
      simp [hD₀x]
    intro y hy
    exact this (hext ▸ hy : y ∈ E⟮x⟯) _ rfl
  rw [hFder] at hD'
  simpa using add_mem hD'.1 (𝔤.smul_mem (D x) hD₀)

end IntermediateField

namespace Derivation.IsRestrictedLieSubmodule

open IntermediateField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ} [Fact p.Prime] [CharP K p]
  {𝔤 : Submodule K (Derivation k K K)}

/-- **Jacobson's correspondence, second half.** The field of constants of a finite-dimensional
restricted Lie subalgebra `𝔤` has finite codimension. -/
theorem finiteDimensional_constants (h𝔤 : IsRestrictedLieSubmodule p 𝔤)
    [FiniteDimensional K 𝔤] :
    FiniteDimensional (constants (𝔤 : Set (Derivation k K K))) K :=
  (jacobson_aux p _ 𝔤 h𝔤 ‹_› rfl).1

/-- **Jacobson's degree formula.** For a finite-dimensional restricted Lie subalgebra `𝔤`,
`[K : K^𝔤] = p ^ dim_K 𝔤`. -/
theorem finrank_constants (h𝔤 : IsRestrictedLieSubmodule p 𝔤)
    [FiniteDimensional K 𝔤] :
    finrank (constants (𝔤 : Set (Derivation k K K))) K = p ^ finrank K 𝔤 :=
  (jacobson_aux p _ 𝔤 h𝔤 ‹_› rfl).2.1

/-- **Jacobson's correspondence, second half.** A finite-dimensional restricted Lie subalgebra `𝔤`
is the space of all derivations vanishing on its field of constants `K^𝔤`. -/
theorem derivations_constants (h𝔤 : IsRestrictedLieSubmodule p 𝔤)
    [FiniteDimensional K 𝔤] :
    derivations (constants (𝔤 : Set (Derivation k K K))) = 𝔤 :=
  (jacobson_aux p _ 𝔤 h𝔤 ‹_› rfl).2.2

end Derivation.IsRestrictedLieSubmodule

namespace IntermediateField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- **Jacobson's degree formula.** If `K ^ p ⊆ E` and `K / E` is finite, then
`[K : E] = p ^ dim_K Der_E(K)`. -/
theorem finrank_eq_pow_finrank_derivations {E : IntermediateField k K} (hE : ∀ x : K, x ^ p ∈ E)
    [FiniteDimensional E K] : finrank E K = p ^ finrank K (derivations E) := by
  have := (isRestrictedLieSubmodule_derivations p E).finrank_constants
  rwa [constants_derivations p hE] at this

variable (k K) in
/-- **Jacobson's Galois correspondence** for purely inseparable extensions of exponent one:
`E ↦ Der_E(K)` is an order-reversing bijection from the intermediate fields `E` of `K / k` with
`K ^ p ⊆ E` and `[K : E]` finite onto the finite-dimensional restricted Lie subalgebras of the
`k`-derivations of `K` that are `K`-subspaces. Its inverse is `𝔤 ↦ K^𝔤`. -/
def jacobsonOrderIso :
    {E : IntermediateField k K // (∀ x : K, x ^ p ∈ E) ∧ FiniteDimensional E K} ≃o
      {𝔤 : Submodule K (Derivation k K K) //
        Derivation.IsRestrictedLieSubmodule p 𝔤 ∧ FiniteDimensional K 𝔤}ᵒᵈ where
  toFun E := OrderDual.toDual ⟨derivations E.val, isRestrictedLieSubmodule_derivations p E.val,
    have := E.property.2; inferInstance⟩
  invFun 𝔤 := ⟨constants ((OrderDual.ofDual 𝔤).val : Set (Derivation k K K)),
    pow_mem_constants p _, have := (OrderDual.ofDual 𝔤).property.2;
      (OrderDual.ofDual 𝔤).property.1.finiteDimensional_constants⟩
  left_inv E := by
    have := E.property.2
    exact Subtype.ext (constants_derivations p E.property.1)
  right_inv 𝔤 := by
    have := (OrderDual.ofDual 𝔤).property.2
    exact congrArg OrderDual.toDual
      (Subtype.ext (OrderDual.ofDual 𝔤).property.1.derivations_constants)
  map_rel_iff' {E E'} := by
    have := E.property.2
    have := E'.property.2
    refine ⟨fun h ↦ ?_, fun h ↦ derivations_antitone h⟩
    have := constants_antitone (k := k) (K := K) (show (derivations E'.val : Set _) ⊆
      derivations E.val from h)
    rwa [constants_derivations p E.property.1, constants_derivations p E'.property.1] at this

@[simp]
lemma jacobsonOrderIso_apply (E : {E : IntermediateField k K //
    (∀ x : K, x ^ p ∈ E) ∧ FiniteDimensional E K}) :
    (OrderDual.ofDual (jacobsonOrderIso k K p E)).val = derivations E.val := rfl

@[simp]
lemma jacobsonOrderIso_symm_apply (𝔤 : {𝔤 : Submodule K (Derivation k K K) //
    Derivation.IsRestrictedLieSubmodule p 𝔤 ∧ FiniteDimensional K 𝔤}ᵒᵈ) :
    ((jacobsonOrderIso k K p).symm 𝔤).val =
      constants ((OrderDual.ofDual 𝔤).val : Set (Derivation k K K)) := rfl

omit [Fact p.Prime] [CharP K p] in
@[simp]
lemma derivations_bot : derivations (⊥ : IntermediateField k K) = ⊤ :=
  eq_top_iff.mpr fun D _ x hx ↦ by
    obtain ⟨c, rfl⟩ := mem_bot.mp hx
    exact D.map_algebraMap c

omit [Fact p.Prime] [CharP K p] in
/-- If `K / k` is finite, then `Der_k(K)` is a finite-dimensional `K`-vector space. -/
instance finiteDimensional_derivation [FiniteDimensional k K] :
    FiniteDimensional K (Derivation k K K) := by
  have := finiteDimensional_derivations (⊥ : IntermediateField k K)
  rw [derivations_bot] at this
  exact Module.Finite.equiv (LinearEquiv.ofTop _ rfl)

variable (k K) in
/-- **Jacobson's Galois correspondence** for a finite extension `K / k` with `K ^ p ⊆ k`:
`E ↦ Der_E(K)` is an order-reversing bijection from the intermediate fields of `K / k` onto the
restricted Lie subalgebras of `Der_k(K)` that are `K`-subspaces, with inverse `𝔤 ↦ K^𝔤`. -/
def jacobsonOrderIsoOfFiniteDimensional [FiniteDimensional k K]
    (hk : ∀ x : K, x ^ p ∈ (⊥ : IntermediateField k K)) :
    IntermediateField k K ≃o
      {𝔤 : Submodule K (Derivation k K K) // Derivation.IsRestrictedLieSubmodule p 𝔤}ᵒᵈ where
  toFun E := OrderDual.toDual ⟨derivations E, isRestrictedLieSubmodule_derivations p E⟩
  invFun 𝔤 := constants ((OrderDual.ofDual 𝔤).val : Set (Derivation k K K))
  left_inv E := constants_derivations p fun x ↦ (bot_le : ⊥ ≤ E) (hk x)
  right_inv 𝔤 :=
    congrArg OrderDual.toDual (Subtype.ext (OrderDual.ofDual 𝔤).property.derivations_constants)
  map_rel_iff' {E E'} := by
    refine ⟨fun h ↦ ?_, fun h ↦ derivations_antitone h⟩
    have := constants_antitone (k := k) (K := K) (show (derivations E' : Set _) ⊆
      derivations E from h)
    rwa [constants_derivations p fun x ↦ (bot_le : ⊥ ≤ E) (hk x),
      constants_derivations p fun x ↦ (bot_le : ⊥ ≤ E') (hk x)] at this

end IntermediateField

namespace Derivation

open Submodule

variable {k K : Type*} [Field k] [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- **The `K`-span of commuting derivations is restricted** if it contains their `p`-th powers.
This uses Hochschild's formula `(∑ cᵢ Dᵢ)^p = ∑ cᵢ^p Dᵢ^p + ∑ (∑ cᵢ Dᵢ)^{p-1}(cᵢ) Dᵢ`. -/
theorem isRestrictedLieSubmodule_span {S : Set (Derivation k K K)}
    (hS : ∀ D ∈ S, ∀ D' ∈ S, ⁅D, D'⁆ = 0) (hpS : ∀ D ∈ S, D.iterateExpChar p ∈ span K S) :
    IsRestrictedLieSubmodule p (span K S) where
  lie_mem {D D'} hD hD' := by
    have key : ∀ D ∈ S, ⁅D, D'⁆ ∈ span K S := by
      intro D hD
      induction hD' using span_induction with
      | mem D' hD' => rw [hS D hD D' hD']; exact zero_mem _
      | zero => rw [lie_zero]; exact zero_mem _
      | add _ _ _ _ h h' => rw [lie_add]; exact add_mem h h'
      | smul c D' hD' h =>
        rw [commutator_smul_right]
        exact add_mem (smul_mem _ c h) (smul_mem _ _ hD')
    induction hD using span_induction with
    | mem D hD => exact key D hD
    | zero => rw [zero_lie]; exact zero_mem _
    | add _ _ _ _ h h' => rw [add_lie]; exact add_mem h h'
    | smul c D hD h =>
      rw [commutator_smul_left]
      exact sub_mem (smul_mem _ c h) (smul_mem _ _ hD)
  iterateExpChar_mem {D} hD := by
    obtain ⟨n, c, D, rfl⟩ := mem_span_set'.mp hD
    rw [iterateExpChar_sum_smul (D := fun i ↦ (D i).val)
      (fun i j ↦ hS _ (D i).property _ (D j).property) p c]
    exact add_mem (sum_mem fun i _ ↦ smul_mem _ _ (hpS _ (D i).property))
      (sum_mem fun i _ ↦ smul_mem _ _ (subset_span (D i).property))

end Derivation

namespace IntermediateField

section frobenius

variable {k K : Type*} [Field k] [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- Over a perfect field `k`, the `p`-th powers of an extension field `K` form an intermediate
field `K ^ p = K ^ p · k`. -/
noncomputable def frobeniusRange [PerfectField k] : IntermediateField k K :=
  { (frobenius K p).fieldRange with
    algebraMap_mem' c := by
      have : CharP k p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr
        ((algebraMap k K).injective (by rw [map_natCast, CharP.cast_eq_zero, map_zero]))
      refine ⟨algebraMap k K ((frobeniusEquiv k p).symm c), ?_⟩
      rw [frobenius_def, ← map_pow, frobeniusEquiv_symm_pow_p] }

lemma mem_frobeniusRange [PerfectField k] {x : K} :
    x ∈ frobeniusRange (k := k) p ↔ ∃ y : K, y ^ p = x :=
  RingHom.mem_fieldRange

omit [CharP K p] in
/-- If `K` is essentially of finite type over `k`, it is finite over every intermediate field
containing `K ^ p`. -/
theorem finiteDimensional_of_forall_pow_mem [Algebra.EssFiniteType k K]
    {E : IntermediateField k K} (hE : ∀ y : K, y ^ p ∈ E) : FiniteDimensional E K := by
  obtain ⟨s, hs⟩ := fg_top (F := k) (E := K)
  have h : adjoin E (s : Set K) = ⊤ := by
    refine eq_top_iff.mpr fun z _ ↦ ?_
    have hz : z ∈ adjoin k (s : Set K) := hs ▸ mem_top
    exact (adjoin_le_iff.mpr (subset_adjoin E (s : Set K)) :
      adjoin k (s : Set K) ≤ (adjoin E (s : Set K)).restrictScalars k) hz
  have : FiniteDimensional E (adjoin E (s : Set K)) := finiteDimensional_adjoin fun y _ ↦
    .of_pow (Fact.out : p.Prime).pos (isIntegral_algebraMap (x := (⟨y ^ p, hE y⟩ : E)))
  rw [h] at this
  exact (topEquiv (F := E) (E := K)).toLinearEquiv.finiteDimensional

/-- **Functions with vanishing differential are `p`-th powers.** If `K` is essentially of finite
type over a perfect field `k` of characteristic `p`, the elements of `K` killed by all
`k`-derivations are the `p`-th powers. This is Jacobson's correspondence
(`IntermediateField.constants_derivations`) for `K ^ p · k = K ^ p`, which has finite index. -/
theorem exists_pow_eq_of_forall_derivation_apply_eq_zero [PerfectField k]
    [Algebra.EssFiniteType k K] {x : K} (hx : ∀ D : Derivation k K K, D x = 0) :
    ∃ y : K, y ^ p = x := by
  have hE (y : K) : y ^ p ∈ frobeniusRange (k := k) (K := K) p :=
    (mem_frobeniusRange p).mpr ⟨y, rfl⟩
  have := finiteDimensional_of_forall_pow_mem p hE
  have hxE : x ∈ constants
      (derivations (frobeniusRange (k := k) (K := K) p) : Set (Derivation k K K)) :=
    fun D _ ↦ hx D
  rw [constants_derivations p hE] at hxE
  exact (mem_frobeniusRange p).mp hxE

end frobenius

end IntermediateField
