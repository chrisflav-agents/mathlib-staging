/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.RingTheory.Smooth.Field
public import Mathlib.RingTheory.Discriminant
public import Mathlib.RingTheory.Adjoin.PowerBasis
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Differentials over two charts of projective space

Let `K` be a finite separable extension of the rational function field `F = k(u)` in variables
`u = (uᵢ)_{i ∈ ι}`, the function field of the chart `y₀ ≠ 0` of projective space `ℙ^ι`. A second
chart `y_{i₀} ≠ 0` has coordinate ring `k[w]` with `w = chartCoord u i₀`, i.e.
`w_{i₀} = 1 / u_{i₀}` and `wᵢ = uᵢ / u_{i₀}` otherwise. For a projective variety with function
field `K`, finite over `ℙ^ι` by a linear projection, the coordinate rings of the preimages of the
two charts are integral over `k[u]` and `k[w]`. We show that the rational differentials coming from
both coordinate rings form a finite-dimensional `k`-space: these contain the global differentials
of the variety.

The proof bounds poles along the hyperplane `y₀ = 0`:
* derivatives of elements integral over an integrally closed domain `R` have a common
  denominator in `R` (`Derivation.exists_mul_isIntegral`, via the discriminant of a primitive
  element);
* the elements `x ∈ K` integral over `k[u]` with `x / u_{i₀}^N` integral over `k[w]` (sections of
  `𝒪(N)`) embed, via traces against a power basis, into finitely many of the corresponding spaces
  of `F` (`finiteDimensional_twoChartSubmodule`);
* in `F`, these are the polynomials of total degree at most `N`.

## Main results

* `Derivation.exists_mul_isIntegral`: common denominators for derivatives of integral elements.
* `finiteDimensional_twoChartSubmodule`: finiteness through the trace.
-/

@[expose] public section

open Algebra IntermediateField Set

section Derivation

variable {R : Type*} (F : Type*) {L : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
  [Field F] [Field L]
  [Algebra R F] [IsFractionRing R F] [Algebra F L] [Algebra R L] [IsScalarTower R F L]
  [FiniteDimensional F L] [Algebra.IsSeparable F L]

include F in
/-- Let `L` be a finite separable extension of the fraction field of an integrally closed domain
`R`, and `∂` an additive derivation of `L` mapping `R` to elements integral over `R`. Then the
derivatives of elements integral over `R` have a common denominator in `R`. -/
theorem Derivation.exists_mul_isIntegral (δ : Derivation ℤ L L)
    (hδ : ∀ r : R, IsIntegral R (δ (algebraMap R L r))) :
    ∃ D : R, D ≠ 0 ∧ ∀ b : L, IsIntegral R b → IsIntegral R (algebraMap R L D * δ b) := by
  have hinj : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R F L]
    exact (algebraMap F L).injective.comp (IsFractionRing.injective R F)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F L
  obtain ⟨y, hy0, hy⟩ :=
    ((Algebra.IsAlgebraic.isAlgebraic (R := F) α).restrictScalars R).exists_integral_multiple
  set θ := y • α
  have hθtop : F⟮θ⟯ = ⊤ := by
    rw [_root_.eq_top_iff, ← hα]
    refine IntermediateField.adjoin_simple_le_iff.mpr ?_
    have hy' : (algebraMap R F y) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hy0
    have : α = (algebraMap R F y)⁻¹ • θ := by
      rw [eq_comm, inv_smul_eq_iff₀ hy', algebraMap_smul]
    rw [this]
    exact smul_mem _ (IntermediateField.mem_adjoin_simple_self F θ)
  have hθF : IsIntegral F θ := Algebra.IsIntegral.isIntegral θ
  have hadj : Algebra.adjoin F {θ} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hθF.isAlgebraic, hθtop]
    rfl
  let pb := PowerBasis.ofAdjoinEqTop hθF hadj
  have hpb : pb.gen = θ := rfl
  -- the discriminant
  obtain ⟨δ₀, hδ₀⟩ := (IsIntegrallyClosed.isIntegral_iff (R := R) (K := F)).mp
    (Algebra.discr_isIntegral F (b := pb.basis) fun i ↦ by
      rw [PowerBasis.coe_basis]; exact (hpb ▸ hy).pow _)
  have hδ₀0 : δ₀ ≠ 0 := by
    rintro rfl
    exact Algebra.discr_not_zero_of_basis F pb.basis (by rw [← hδ₀, map_zero])
  -- the derivative of `θ`
  -- derivatives of elements of `R[θ]`
  have key (p : Polynomial R) : ∃ a : L, IsIntegral R a ∧
      δ (Polynomial.aeval θ p) = a + Polynomial.aeval θ (Polynomial.derivative p) * δ θ := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨a, ha, e⟩ := hp
      obtain ⟨a', ha', e'⟩ := hq
      exact ⟨a + a', ha.add ha', by simp only [map_add, e, e']; ring⟩
    | monomial n r =>
      refine ⟨θ ^ n * δ (algebraMap R L r), (hy.pow n).mul (hδ r), ?_⟩
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_C_mul_X_pow]
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Derivation.leibniz,
        Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
      have hn : (algebraMap R L) (n : R) = (n : L) := _root_.map_natCast _ n
      rw [hn]
      ring
  -- the derivative of `θ` has a denominator
  obtain ⟨a, ha, e⟩ := key (minpoly R θ)
  have hsep : Polynomial.aeval θ (Polynomial.derivative (minpoly R θ)) ≠ 0 := by
    have h := (Algebra.IsSeparable.isSeparable F θ).aeval_derivative_ne_zero (minpoly.aeval F θ)
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions' F hy, Polynomial.derivative_map,
      Polynomial.aeval_map_algebraMap] at h
  obtain ⟨N, hN0, hN⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := F)
    (Polynomial.aeval θ (Polynomial.derivative (minpoly R θ)))⁻¹).restrictScalars R
    |>.exists_integral_multiple
  have hNθ : IsIntegral R (algebraMap R L N * δ θ) := by
    have h1 : algebraMap R L N * δ θ = (N • (Polynomial.aeval θ
        (Polynomial.derivative (minpoly R θ)))⁻¹) * (-a) := by
      rw [minpoly.aeval, map_zero] at e
      rw [Algebra.smul_def, eq_neg_of_add_eq_zero_left e.symm]
      field_simp
    rw [h1]
    exact hN.mul ha.neg
  refine ⟨N * δ₀, mul_ne_zero hN0 hδ₀0, fun b hb ↦ ?_⟩
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin (R := R) F (B := pb) hy hb
  rw [Algebra.adjoin_singleton_eq_range_aeval, ← hδ₀, algebraMap_smul] at hmem
  obtain ⟨p, hp⟩ := hmem
  obtain ⟨a', ha', e'⟩ := key p
  have hp' : Polynomial.aeval θ p = algebraMap R L δ₀ * b := by
    rw [← Algebra.smul_def]; exact hp
  rw [hp', Derivation.leibniz, smul_eq_mul, smul_eq_mul] at e'
  have : algebraMap R L (N * δ₀) * δ b = algebraMap R L N * a' +
      Polynomial.aeval θ (Polynomial.derivative p) * (algebraMap R L N * δ θ) -
      algebraMap R L N * (b * δ (algebraMap R L δ₀)) := by
    rw [map_mul, mul_assoc, ← sub_eq_zero]
    linear_combination (algebraMap R L N) * e'
  rw [this]
  exact ((isIntegral_algebraMap.mul ha').add
    ((adjoin_le_integralClosure hy (Polynomial.aeval_mem_adjoin_singleton R θ)).mul hNθ)).sub
    (isIntegral_algebraMap.mul (hb.mul (hδ δ₀)))

end Derivation

section Trace

section

variable (k R R' L : Type*) [Field k] [CommRing R] [CommRing R'] [CommRing L] [Algebra k R]
  [Algebra k R'] [Algebra k L] [Algebra R L] [Algebra R' L] [IsScalarTower k R L]
  [IsScalarTower k R' L]

/-- The `k`-subspace of elements `x` of `L` integral over `R` such that `x * c ^ N` is integral
over `R'`. For `R` and `R'` the coordinate rings of two affine charts of a projective variety
and `c` a quotient of the two coordinates, these are the sections of `𝒪(N)` over the union of
the two charts. -/
def twoChartSubmodule (c : L) (N : ℕ) : Submodule k L where
  carrier := {x | IsIntegral R x ∧ IsIntegral R' (x * c ^ N)}
  add_mem' hx hy := ⟨hx.1.add hy.1, by rw [add_mul]; exact hx.2.add hy.2⟩
  zero_mem' := ⟨isIntegral_zero, by rw [zero_mul]; exact isIntegral_zero⟩
  smul_mem' a x hx := by
    refine ⟨?_, ?_⟩
    · rw [← IsScalarTower.algebraMap_smul R a x, Algebra.smul_def]
      exact isIntegral_algebraMap.mul hx.1
    · rw [smul_mul_assoc, ← IsScalarTower.algebraMap_smul R' a, Algebra.smul_def]
      exact isIntegral_algebraMap.mul hx.2

variable {k R R' L}

lemma mem_twoChartSubmodule {c : L} {N : ℕ} {x : L} :
    x ∈ twoChartSubmodule k R R' L c N ↔ IsIntegral R x ∧ IsIntegral R' (x * c ^ N) :=
  Iff.rfl

end

variable {k R R' F L : Type*} [Field k] [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R']
  [Field F] [Field L]
  [Algebra R F] [IsFractionRing R F] [Algebra R' F] [IsFractionRing R' F]
  [Algebra F L] [Algebra R L] [IsScalarTower R F L] [Algebra R' L] [IsScalarTower R' F L]
  [FiniteDimensional F L] [Algebra.IsSeparable F L]
  [Algebra k R] [Algebra k R'] [Algebra k F] [Algebra k L] [IsScalarTower k R F]
  [IsScalarTower k R' F] [IsScalarTower k F L] [IsScalarTower k R L] [IsScalarTower k R' L]

/-- **Finiteness through the trace.** Let `L / F` be finite separable, with `F` the fraction field
of two integrally closed `k`-algebras `R` and `R'`, and let `c ∈ F` be such that every element of
`R'` is an element of `R` times a power of `c`. If the spaces of `t ∈ F` integral over `R` with
`t c^N` integral over `R'` are finite-dimensional over `k`, then so are the corresponding spaces
in `L`: the trace pairing with a power basis embeds the latter into finitely many of the former. -/
theorem finiteDimensional_twoChartSubmodule (c : F)
    (hc : ∀ r' : R', ∃ (r : R) (D : ℕ), algebraMap R' F r' = algebraMap R F r * c ^ D)
    (hF : ∀ N, FiniteDimensional k (twoChartSubmodule k R R' F c N)) (M : ℕ) :
    FiniteDimensional k (twoChartSubmodule k R R' L (algebraMap F L c) M) := by
  -- a primitive element integral over `R`, whose product with a power of `c` is integral over `R'`
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F L
  obtain ⟨y, hy0, hy⟩ :=
    ((Algebra.IsAlgebraic.isAlgebraic (R := F) α).restrictScalars R).exists_integral_multiple
  obtain ⟨y', hy'0, hy'⟩ := ((Algebra.IsAlgebraic.isAlgebraic (R := F)
    (y • α)).restrictScalars R').exists_integral_multiple
  obtain ⟨r, D, hr⟩ := hc y'
  have hr0 : algebraMap R F r ≠ 0 := by
    intro h0
    rw [h0, zero_mul, map_eq_zero_iff _ (IsFractionRing.injective R' F)] at hr
    exact hy'0 hr
  have hyF : algebraMap R F y ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hy0
  set θ := (algebraMap R F r * algebraMap R F y) • α with hθ
  have hθR : IsIntegral R θ := by
    rw [hθ, mul_smul, algebraMap_smul, algebraMap_smul, Algebra.smul_def]
    exact isIntegral_algebraMap.mul hy
  have hθR' : IsIntegral R' (θ * algebraMap F L c ^ D) := by
    have : θ * algebraMap F L c ^ D = y' • y • α := by
      simp only [hθ, Algebra.smul_def, IsScalarTower.algebraMap_apply R F L,
        IsScalarTower.algebraMap_apply R' F L, hr, map_mul, map_pow]
      ring
    rw [this]
    exact hy'
  have hθtop : F⟮θ⟯ = ⊤ := by
    rw [_root_.eq_top_iff, ← hα]
    refine IntermediateField.adjoin_simple_le_iff.mpr ?_
    have : α = (algebraMap R F r * algebraMap R F y)⁻¹ • θ := by
      rw [eq_comm, inv_smul_eq_iff₀ (mul_ne_zero hr0 hyF)]
    rw [this]
    exact smul_mem _ (IntermediateField.mem_adjoin_simple_self F θ)
  have hθF : IsIntegral F θ := Algebra.IsIntegral.isIntegral θ
  have hadj : Algebra.adjoin F {θ} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hθF.isAlgebraic, hθtop]
    rfl
  let pb := PowerBasis.ofAdjoinEqTop hθF hadj
  have hpb : pb.gen = θ := rfl
  -- the traces against powers of `θ`
  let T (i : Fin pb.dim) := twoChartSubmodule k R R' F c (M + D * i)
  have hmem (x : twoChartSubmodule k R R' L (algebraMap F L c) M) (i : Fin pb.dim) :
      Algebra.trace F L (x * θ ^ (i : ℕ)) ∈ T i := by
    obtain ⟨hx, hx'⟩ := x.property
    refine ⟨Algebra.isIntegral_trace (hx.mul (hθR.pow _)), ?_⟩
    have : Algebra.trace F L (x * θ ^ (i : ℕ)) * c ^ (M + D * i) =
        Algebra.trace F L (x * algebraMap F L c ^ M * (θ * algebraMap F L c ^ D) ^ (i : ℕ)) := by
      have e : x * algebraMap F L c ^ M * (θ * algebraMap F L c ^ D) ^ (i : ℕ) =
          (c ^ (M + D * i)) • ((x : L) * θ ^ (i : ℕ)) := by
        rw [Algebra.smul_def, map_pow, pow_add, pow_mul]
        ring
      rw [e, LinearMap.map_smul, smul_eq_mul, mul_comm]
    rw [this]
    exact Algebra.isIntegral_trace (hx'.mul (hθR'.pow _))
  let φ : twoChartSubmodule k R R' L (algebraMap F L c) M →ₗ[k] ((i : Fin pb.dim) → T i) :=
    { toFun x i := ⟨_, hmem x i⟩
      map_add' x y := by ext; simp [add_mul]
      map_smul' a x := by
        ext
        simp only [SetLike.val_smul, smul_mul_assoc, Pi.smul_apply, RingHom.id_apply]
        rw [← algebraMap_smul F a, LinearMap.map_smul, algebraMap_smul] }
  have hφ : Function.Injective φ := by
    intro x x' e
    rw [← sub_eq_zero] at e ⊢
    rw [← map_sub] at e
    set z := x - x'
    have hz (i : Fin pb.dim) : Algebra.trace F L ((z : L) * θ ^ (i : ℕ)) = 0 :=
      congrArg Subtype.val (congrFun e i)
    refine Subtype.ext ((traceForm_nondegenerate F L).1 _ fun w ↦ ?_)
    rw [traceForm_apply, ← pb.basis.sum_repr w, Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [mul_smul_comm, LinearMap.map_smul, PowerBasis.coe_basis, hpb, hz, smul_zero]
  exact Module.Finite.of_injective φ hφ

end Trace

section Charts

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {ι : Type*} [DecidableEq ι]

/-- The coordinates of the second standard chart: for coordinates `u` of the chart `y₀ ≠ 0` of
projective space (`u i = yᵢ / y₀`) and an index `i₀`, the coordinates of the chart `y_{i₀} ≠ 0`
are `1 / u i₀` (at `i₀`) and `u i / u i₀` (at `i ≠ i₀`). -/
noncomputable def chartCoord (u : ι → K) (i₀ : ι) (i : ι) : K :=
  Function.update u i₀ 1 i * (u i₀)⁻¹

variable {u : ι → K} {i₀ : ι}

lemma chartCoord_self : chartCoord u i₀ i₀ = (u i₀)⁻¹ := by
  simp [chartCoord]

lemma chartCoord_of_ne {i : ι} (h : i ≠ i₀) : chartCoord u i₀ i = u i * (u i₀)⁻¹ := by
  simp [chartCoord, h]

/-- The ring `k[chartCoord u i₀]` contains `u i / u i₀` for every `i`. -/
lemma mul_inv_mem_adjoin_chartCoord (i : ι) :
    u i * (u i₀)⁻¹ ∈ Algebra.adjoin k (range (chartCoord u i₀)) := by
  by_cases h : i = i₀
  · subst h
    by_cases h0 : u i = 0
    · rw [h0, zero_mul]; exact zero_mem _
    · rw [mul_inv_cancel₀ h0]; exact one_mem _
  · rw [← chartCoord_of_ne h]; exact Algebra.subset_adjoin ⟨i, rfl⟩

variable (hu : AlgebraicIndependent k u)
include hu

omit [DecidableEq ι] in
lemma AlgebraicIndependent.ne_zero' (i : ι) : u i ≠ 0 :=
  fun h ↦ (hu.transcendental i).ne_zero h

/-- Every element of `k[chartCoord u i₀]` is a polynomial in `u` of total degree at most `D`
divided by `(u i₀) ^ D`, for some `D`. -/
lemma exists_aeval_chartCoord_mul_pow_eq (Q : MvPolynomial ι k) :
    ∃ (D : ℕ) (Q' : MvPolynomial ι k), Q'.totalDegree ≤ D ∧
      MvPolynomial.aeval (chartCoord u i₀) Q * u i₀ ^ D = MvPolynomial.aeval u Q' := by
  have h0 := hu.ne_zero' i₀
  induction Q using MvPolynomial.induction_on with
  | C a => exact ⟨0, MvPolynomial.C a, by simp, by simp⟩
  | add p q hp hq =>
    obtain ⟨D, P, hP, e⟩ := hp
    obtain ⟨D', P', hP', e'⟩ := hq
    refine ⟨D + D', P * MvPolynomial.X i₀ ^ D' + P' * MvPolynomial.X i₀ ^ D, ?_, ?_⟩
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_X_pow]; omega
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_X_pow]; omega
    · simp only [map_add, map_mul, map_pow, MvPolynomial.aeval_X, ← e, ← e']
      ring
  | mul_X p i hp =>
    obtain ⟨D, P, hP, e⟩ := hp
    refine ⟨D + 1, P * MvPolynomial.X i ^ (if i = i₀ then 0 else 1), ?_, ?_⟩
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_X_pow]; split_ifs <;> omega
    · simp only [map_mul, map_pow, MvPolynomial.aeval_X, ← e, pow_succ]
      by_cases h : i = i₀
      · subst h
        simp only [chartCoord_self, ↓reduceIte, pow_zero, mul_one]
        field_simp
      · simp only [chartCoord_of_ne h, h, ↓reduceIte, pow_one]
        field_simp

/-- A polynomial in `u` of total degree at most `D`, divided by `(u i₀) ^ D`, lies in
`k[chartCoord u i₀]`. -/
lemma aeval_mul_inv_pow_mem_adjoin_chartCoord {Q : MvPolynomial ι k} {D : ℕ}
    (hQ : Q.totalDegree ≤ D) :
    MvPolynomial.aeval u Q * (u i₀)⁻¹ ^ D ∈ Algebra.adjoin k (range (chartCoord u i₀)) := by
  have h0 := hu.ne_zero' i₀
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.sum_mul]
  refine Subalgebra.sum_mem _ fun d hd ↦ ?_
  have hdeg : d.degree ≤ D := (MvPolynomial.le_totalDegree hd).trans hQ
  have h1 : ∏ i ∈ d.support, (u i * (u i₀)⁻¹) ^ d i =
      (∏ i ∈ d.support, u i ^ d i) * (u i₀)⁻¹ ^ d.degree := by
    rw [Finset.prod_congr rfl fun i _ ↦ mul_pow (u i) (u i₀)⁻¹ (d i), Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  have : (algebraMap k K (Q.coeff d) * ∏ i ∈ d.support, u i ^ d i) * (u i₀)⁻¹ ^ D =
      algebraMap k K (Q.coeff d) * ((u i₀)⁻¹ ^ (D - d.degree) *
        ∏ i ∈ d.support, (u i * (u i₀)⁻¹) ^ d i) := by
    rw [h1, ← Nat.sub_add_cancel hdeg, pow_add, Nat.add_sub_cancel]
    ring
  rw [this]
  refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
    (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ ?_ _)
      (Subalgebra.prod_mem _ fun i _ ↦ Subalgebra.pow_mem _ (mul_inv_mem_adjoin_chartCoord i) _))
  rw [← chartCoord_self]
  exact Algebra.subset_adjoin ⟨i₀, rfl⟩

/-- The two charts have the same function field. -/
lemma adjoin_range_chartCoord :
    IntermediateField.adjoin k (range (chartCoord u i₀)) =
      IntermediateField.adjoin k (range u) := by
  classical
  have hu' (i : ι) : u i ∈ IntermediateField.adjoin k (range u) :=
    IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_)
    (IntermediateField.adjoin_le_iff.mpr ?_)
  · rintro _ ⟨i, rfl⟩
    refine mul_mem ?_ (inv_mem (hu' i₀))
    by_cases h : i = i₀
    · subst h; rw [Function.update_self]; exact one_mem _
    · rw [Function.update_of_ne h]; exact hu' i
  · rintro _ ⟨i, rfl⟩
    have h0 := hu.ne_zero' i₀
    have hi₀ : u i₀ ∈ IntermediateField.adjoin k (range (chartCoord u i₀)) := by
      have e : u i₀ = (chartCoord u i₀ i₀)⁻¹ := by rw [chartCoord_self, inv_inv]
      rw [e]
      exact inv_mem
        (IntermediateField.subset_adjoin k (range (chartCoord u i₀)) (mem_range_self i₀))
    rw [show u i = u i * (u i₀)⁻¹ * u i₀ by field_simp]
    exact mul_mem (IntermediateField.algebra_adjoin_le_adjoin k _
      (mul_inv_mem_adjoin_chartCoord i)) hi₀

/-- The coordinates of the second chart are algebraically independent. -/
lemma AlgebraicIndependent.chartCoord [Finite ι]
    [FiniteDimensional (IntermediateField.adjoin k (range u)) K] :
    AlgebraicIndependent k (_root_.chartCoord u i₀) := by
  have : Algebra.IsAlgebraic (IntermediateField.adjoin k (range (_root_.chartCoord u i₀))) K := by
    rw [adjoin_range_chartCoord hu]; infer_instance
  have := IntermediateField.isAlgebraic_adjoin_iff_top.mp this
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite _
    (_root_.chartCoord u i₀) hu.lift_cardinalMk_le_trdeg).1

end Charts
