/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.RingTheory.GradedAlgebra.NoetherNormalization
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Mathlib.Algebra.Ring.Hom.InjSurj

/-!
-/

@[expose] public section

open MvPolynomial

namespace HomogeneousLocalization

section Algebra

variable {ι R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [DecidableEq ι]
  [AddCommMonoid ι] (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜] (x : Submonoid A)

lemma val_fromZeroRingHom (a : 𝒜 0) :
    (fromZeroRingHom 𝒜 x a).val = algebraMap A (Localization x) a := by
  rw [← Localization.mk_one_eq_algebraMap]
  rfl

/-- For a graded `R`-algebra, the homogeneous localization is an `R`-algebra, through the
`R`-algebra `𝒜 0`.

Scoped: for `R = ℤ` it is not defeq to `Ring.toIntAlgebra`, so a global instance would create a
diamond. -/
scoped instance algebraOfGradeZero : Algebra R (HomogeneousLocalization 𝒜 x) where
  algebraMap := (fromZeroRingHom 𝒜 x).comp (algebraMap R (𝒜 0))
  commutes' _ _ := mul_comm _ _
  smul_def' c z := by
    ext
    simp only [val_smul, RingHom.coe_comp, Function.comp_apply, val_mul]
    rw [Algebra.smul_def, val_fromZeroRingHom, SetLike.GradeZero.coe_algebraMap,
      ← IsScalarTower.algebraMap_apply]

lemma algebraMap_eq_comp : algebraMap R (HomogeneousLocalization 𝒜 x) =
    (fromZeroRingHom 𝒜 x).comp (algebraMap R (𝒜 0)) :=
  rfl

@[simp]
lemma val_algebraMap (c : R) :
    (algebraMap R (HomogeneousLocalization 𝒜 x) c).val = algebraMap R (Localization x) c := by
  rw [algebraMap_eq_comp, RingHom.comp_apply, val_fromZeroRingHom,
    SetLike.GradeZero.coe_algebraMap, ← IsScalarTower.algebraMap_apply]

instance : IsScalarTower R (HomogeneousLocalization 𝒜 x) (Localization x) :=
  ⟨fun c z w ↦ by
    rw [Algebra.smul_def (c • z), algebraMap_apply, val_smul, smul_mul_assoc, ← algebraMap_apply,
      ← Algebra.smul_def]⟩

lemma val_aeval {σ : Type*} (v : σ → HomogeneousLocalization 𝒜 x) (Q : MvPolynomial σ R) :
    (aeval v Q).val = aeval (fun i ↦ (v i).val) Q := by
  simpa using MvPolynomial.comp_aeval_apply
    (IsScalarTower.toAlgHom R (HomogeneousLocalization 𝒜 x) (Localization x)) Q (f := v)

end Algebra

section Away

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (𝒜 : ℕ → Submodule R A)
  [GradedAlgebra 𝒜] {f : A} (hf : f ∈ 𝒜 1)

omit [GradedAlgebra 𝒜] in
lemma Away.mk_mem_one_smul {n : ℕ} {a : A} (ha : a ∈ 𝒜 n) : a ∈ 𝒜 (n • 1) := by
  simpa using ha

/-- For `f` of degree `1` and a homogeneous polynomial `Q` of degree `n` evaluated at elements `y`
of degree `1`, `Q(y) / fⁿ = Q(y / f)`. -/
lemma Away.mk_aeval {σ : Type*} {y : σ → A} (hy : ∀ i, y i ∈ 𝒜 1) {Q : MvPolynomial σ R}
    {n : ℕ} (hQ : Q.IsHomogeneous n) :
    Away.mk 𝒜 hf n (aeval y Q) (Away.mk_mem_one_smul 𝒜 (hQ.aeval_mem 𝒜 hy)) =
      aeval (fun i ↦ Away.mk 𝒜 hf 1 (y i) (Away.mk_mem_one_smul 𝒜 (hy i))) Q := by
  ext
  rw [Away.val_mk, val_aeval]
  simp only [Away.val_mk]
  set t : Localization.Away f := Localization.mk 1 ⟨f, 1, pow_one f⟩
  have ht (a : A) (m : ℕ) (h : f ^ m ∈ Submonoid.powers f) :
      Localization.mk a ⟨f ^ m, h⟩ = t ^ m * algebraMap A _ a := by
    rw [Localization.mk_pow, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul]
    simp only [one_pow, one_mul, mul_one]
    rfl
  simp_rw [ht]
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, eval₂_eq, eval₂_eq, map_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, pow_one]
  rw [← hQ.degree_eq_sum_deg_support hd, IsScalarTower.algebraMap_apply R A (Localization.Away f),
    map_mul, map_prod]
  simp only [map_pow]
  ring

lemma Away.mk_congr {n n' : ℕ} (h : n = n') {a : A} (ha : a ∈ 𝒜 (n • 1)) :
    Away.mk 𝒜 hf n a ha = Away.mk 𝒜 hf n' a (h ▸ ha) := by
  subst h; rfl

lemma Away.mk_mul {n m : ℕ} {a b : A} (ha : a ∈ 𝒜 (n • 1)) (hb : b ∈ 𝒜 (m • 1)) :
    Away.mk 𝒜 hf n a ha * Away.mk 𝒜 hf m b hb =
      Away.mk 𝒜 hf (n + m) (a * b) (by rw [add_smul]; exact SetLike.mul_mem_graded ha hb) := by
  ext
  simp only [val_mul, Away.val_mk, Localization.mk_mul]
  congr 1
  exact Subtype.ext (pow_add f n m).symm

lemma Away.mk_pow {n : ℕ} {a : A} (ha : a ∈ 𝒜 (n • 1)) (N : ℕ) :
    Away.mk 𝒜 hf n a ha ^ N =
      Away.mk 𝒜 hf (n * N) (a ^ N) (by
        rw [smul_eq_mul, mul_comm n, ← smul_eq_mul, mul_smul]
        exact SetLike.pow_mem_graded N ha) := by
  ext
  simp only [val_pow, Away.val_mk, Localization.mk_pow]
  congr 1
  exact Subtype.ext (pow_mul f n N).symm

lemma Away.sum_mk {ι : Type*} (s : Finset ι) {n : ℕ} (a : ι → A) (ha : ∀ i, a i ∈ 𝒜 (n • 1)) :
    ∑ i ∈ s, Away.mk 𝒜 hf n (a i) (ha i) =
      Away.mk 𝒜 hf n (∑ i ∈ s, a i) (Submodule.sum_mem _ fun i _ ↦ ha i) := by
  ext
  rw [← algebraMap_apply, map_sum]
  simp [Localization.mk_sum]

lemma Away.mk_add {n : ℕ} {a b : A} (ha : a ∈ 𝒜 (n • 1)) (hb : b ∈ 𝒜 (n • 1)) :
    Away.mk 𝒜 hf n a ha + Away.mk 𝒜 hf n b hb = Away.mk 𝒜 hf n (a + b) (add_mem ha hb) := by
  ext
  simp [Localization.add_mk_self]

lemma Away.mk_zero {n : ℕ} : Away.mk 𝒜 hf n 0 (zero_mem _) = 0 := by
  ext
  simp [Localization.mk_zero]

variable {σ : Type*} {y : σ → A} (hy : ∀ i, y i ∈ 𝒜 1)

/-- **Charts of a finite projection.** Let `A` be integral over `R[y]` for elements `y` of degree
`1`, and let `f` have degree `1`. Then the degree zero part `A_(f)` of `A_f` is integral over
`R[y / f]`. -/
theorem Away.isIntegral_of_isIntegral (hint : Algebra.IsIntegral (Algebra.adjoin R (Set.range y)) A)
    (z : Away 𝒜 f) :
    IsIntegral (Algebra.adjoin R (Set.range fun i ↦
      Away.mk 𝒜 hf 1 (y i) (Away.mk_mem_one_smul 𝒜 (hy i)))) z := by
  obtain ⟨m, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hf z
  have ha' : a ∈ 𝒜 m := by simpa using ha
  obtain ⟨N, Q, hQ, heq⟩ :=
    GradedAlgebra.exists_aeval_isHomogeneous_eq_zero 𝒜 hy ha' (hint.isIntegral a)
  set v := fun i ↦ Away.mk 𝒜 hf 1 (y i) (Away.mk_mem_one_smul 𝒜 (hy i))
  set B := Algebra.adjoin R (Set.range v)
  have hc (l : ℕ) : aeval v (Q l) ∈ B := by
    simp only [B, Algebra.adjoin_range_eq_range_aeval]; exact ⟨Q l, rfl⟩
  refine ⟨Polynomial.X ^ N + ∑ l : Fin N, Polynomial.C (⟨_, hc l⟩ : B) * Polynomial.X ^ (l : ℕ),
    Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _), ?_⟩
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
  rw [Fin.sum_univ_eq_sum_range (fun l ↦ algebraMap B (Away 𝒜 f) ⟨_, hc l⟩ *
    Away.mk 𝒜 hf m a ha ^ l)]
  have hdeg (l : Finset.range N) : m * N = m * (N - l) + m * l := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (Finset.mem_range.mp l.property).le]
  have hmem (l : Finset.range N) : aeval y (Q l) * a ^ (l : ℕ) ∈ 𝒜 ((m * N) • 1) := by
    have := SetLike.mul_mem_graded ((hQ l).aeval_mem 𝒜 hy) (SetLike.pow_mem_graded l ha')
    rwa [smul_eq_mul, mul_one, hdeg l, mul_comm m (l : ℕ), ← smul_eq_mul]
  have hterm (l : Finset.range N) :
      algebraMap B (Away 𝒜 f) ⟨_, hc l⟩ * Away.mk 𝒜 hf m a ha ^ (l : ℕ) =
        Away.mk 𝒜 hf (m * N) (aeval y (Q l) * a ^ (l : ℕ)) (hmem l) := by
    have : algebraMap B (Away 𝒜 f) ⟨_, hc l⟩ = aeval v (Q l) := rfl
    rw [this, ← Away.mk_aeval 𝒜 hf hy (hQ l), Away.mk_pow, Away.mk_mul]
    exact Away.mk_congr 𝒜 hf (hdeg l).symm _
  rw [← Finset.sum_attach, Finset.sum_congr rfl fun l _ ↦ hterm l, Away.sum_mk, Away.mk_pow,
    Away.mk_add]
  simp_rw [Finset.sum_attach (Finset.range N) fun l ↦ aeval y (Q l) * a ^ l, heq]
  exact Away.mk_zero 𝒜 hf

/-- If `A` is generated by elements `x` of degree `1`, then `A_(f)` is generated by `x / f`. -/
theorem Away.adjoin_mk_eq_top {x : σ → A} (hx : ∀ i, x i ∈ 𝒜 1)
    (htop : Algebra.adjoin R (Set.range x) = ⊤) :
    Algebra.adjoin R (Set.range fun i ↦ Away.mk 𝒜 hf 1 (x i) (Away.mk_mem_one_smul 𝒜 (hx i))) =
      ⊤ := by
  refine eq_top_iff.mpr fun z _ ↦ ?_
  obtain ⟨m, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hf z
  have ha' : a ∈ 𝒜 m := by simpa using ha
  obtain ⟨P, hP⟩ : a ∈ (aeval (R := R) x).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval, htop]; trivial
  replace hP : aeval x P = a := hP
  have e : aeval x (homogeneousComponent m P) = a := by
    rw [← MvPolynomial.decompose_aeval 𝒜 hx, hP, DirectSum.decompose_of_mem_same 𝒜 ha']
  subst e
  rw [Away.mk_aeval 𝒜 hf hx (homogeneousComponent_isHomogeneous m P),
    Algebra.adjoin_range_eq_range_aeval]
  exact ⟨_, rfl⟩

lemma Away.mk_self : Away.mk 𝒜 hf 1 f (Away.mk_mem_one_smul 𝒜 hf) = 1 := by
  ext
  simp only [Away.val_mk, pow_one, val_one]
  exact Localization.mk_self (⟨f, 1, pow_one f⟩ : Submonoid.powers f)

/-- If `y₀, …, y_d` of degree `1` are algebraically independent in a domain `A`, so are
`y₁ / y₀, …, y_d / y₀` in `A_(y₀)`: homogenize a relation. -/
theorem Away.algebraicIndependent_mk [Nontrivial R] [IsDomain A] {d : ℕ} {y : Fin (d + 1) → A}
    (hy : ∀ i, y i ∈ 𝒜 1) (hind : AlgebraicIndependent R y) :
    AlgebraicIndependent R
      (fun i : Fin d ↦ Away.mk 𝒜 (hy 0) 1 (y i.succ) (Away.mk_mem_one_smul 𝒜 (hy i.succ))) := by
  set v := fun i : Fin d ↦ Away.mk 𝒜 (hy 0) 1 (y i.succ) (Away.mk_mem_one_smul 𝒜 (hy i.succ))
  rw [algebraicIndependent_iff]
  intro P hP
  set e := P.totalDegree
  set g : Fin (d + 1) → MvPolynomial (Fin d) R := Fin.cons 1 X
  set ρ : MvPolynomial (Fin (d + 1)) R →ₐ[R] MvPolynomial (Fin d) R := aeval g
  set P' : MvPolynomial (Fin (d + 1)) R := ∑ s ∈ Finset.range (e + 1),
    X 0 ^ (e - s) * rename Fin.succ (homogeneousComponent s P)
  have hP' : P'.IsHomogeneous e := by
    refine IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
    have := (isHomogeneous_X_pow (R := R) (0 : Fin (d + 1)) (e - s)).mul
      ((homogeneousComponent_isHomogeneous s P).rename_isHomogeneous (f := Fin.succ))
    rwa [Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))] at this
  have hρ : ρ P' = P := by
    have hX : g ∘ Fin.succ = X := by
      funext i; simp [g]
    simp only [P', ρ, map_sum, map_mul, map_pow, aeval_X, g, Fin.cons_zero, one_pow, one_mul,
      aeval_rename, hX, aeval_X_left_apply]
    exact sum_homogeneousComponent P
  have hv : (fun j ↦ Away.mk 𝒜 (hy 0) 1 (y j) (Away.mk_mem_one_smul 𝒜 (hy j))) =
      fun j ↦ aeval v (g j) := by
    funext j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp [g, Away.mk_self]
    · simp [g, v]
  have h0 : Away.mk 𝒜 (hy 0) e (aeval y P') (Away.mk_mem_one_smul 𝒜 (hP'.aeval_mem 𝒜 hy)) = 0 := by
    rw [Away.mk_aeval 𝒜 (hy 0) hy hP', hv, ← MvPolynomial.comp_aeval_apply]
    simpa [ρ] using congrArg (aeval v) hρ |>.trans hP
  have h1 : aeval y P' = 0 := by
    have := congrArg val h0
    rw [Away.val_mk, val_zero, Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff] at this
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := this
    exact (mul_eq_zero.mp hk).resolve_left (pow_ne_zero _ (hind.ne_zero 0))
  rw [← hρ, hind.eq_zero_of_aeval_eq_zero _ h1, map_zero]

lemma Away.mk_eq_mk {n n' : ℕ} {a a' : A} (hn : n = n') (ha : a = a') (h : a ∈ 𝒜 (n • 1)) :
    Away.mk 𝒜 hf n a h = Away.mk 𝒜 hf n' a' (hn ▸ ha ▸ h) := by
  subst hn ha; rfl

/-- Cancelling `f` from numerator and denominator. -/
lemma Away.mk_mul_self {n : ℕ} {a : A} (ha : a ∈ 𝒜 (n • 1)) :
    Away.mk 𝒜 hf (n + 1) (a * f) (by rw [add_smul, one_smul]; exact SetLike.mul_mem_graded ha hf) =
      Away.mk 𝒜 hf n a ha := by
  rw [← Away.mk_mul 𝒜 hf ha (Away.mk_mem_one_smul 𝒜 hf), Away.mk_self, mul_one]

lemma Away.mk_smul {n : ℕ} (c : R) {a : A} (ha : a ∈ 𝒜 (n • 1)) :
    Away.mk 𝒜 hf n (c • a) (Submodule.smul_mem _ c ha) = c • Away.mk 𝒜 hf n a ha := by
  ext
  simp [Localization.smul_mk]

lemma Away.mk_sub {n : ℕ} {a b : A} (ha : a ∈ 𝒜 (n • 1)) (hb : b ∈ 𝒜 (n • 1)) :
    Away.mk 𝒜 hf n (a - b) (sub_mem ha hb) = Away.mk 𝒜 hf n a ha - Away.mk 𝒜 hf n b hb :=
  eq_sub_of_add_eq ((Away.mk_add 𝒜 hf (sub_mem ha hb) hb).trans
    (Away.mk_eq_mk 𝒜 hf rfl (sub_add_cancel a b) _))

/-- In a domain, `a / fⁿ ≠ 0` for `a ≠ 0` and `f ≠ 0`. -/
lemma Away.mk_ne_zero [IsDomain A] (hf0 : f ≠ 0) {n : ℕ} {a : A} (ha : a ∈ 𝒜 (n • 1))
    (ha0 : a ≠ 0) : Away.mk 𝒜 hf n a ha ≠ 0 := by
  intro h
  have h' := congrArg val h
  rw [Away.val_mk, val_zero, Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff] at h'
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := h'
  exact ha0 ((mul_eq_zero.mp hm).resolve_left (pow_ne_zero _ hf0))

/-- In a domain, the homogeneous localization at a nonzero element is a domain. -/
theorem Away.isDomain [IsDomain A] (hf0 : f ≠ 0) : IsDomain (Away 𝒜 f) :=
  have : IsDomain (Localization.Away f) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hf0)
  Function.Injective.isDomain (algebraMap (Away 𝒜 f) (Localization.Away f))
    (HomogeneousLocalization.val_injective _)

end Away

end HomogeneousLocalization
