/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.RingHom.StandardSmooth
public import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
public import Mathlib.RingTheory.Spectrum.Prime.Chevalley
public import Mathlib.RingTheory.Unramified.LocalRing
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.FieldTheory.Perfect

/-!
# Separable points of smooth algebras over a field

Let `K` be a field. Every nonzero smooth `K`-algebra `S` has a maximal ideal whose residue field is
a finite separable extension of `K`; applied to localizations, the maximal ideals with this
property are dense in `Spec S`. Geometrically: a smooth scheme over `K` has a point with a finite
separable residue field in every nonempty open, so it acquires a rational point in every
nonempty open over some finite Galois extension of `K` (see
`MathlibStaging/AlgebraicGeometry/SeparablePoints.lean`).

The proof: for finite `K` every maximal ideal works, as `K` is perfect and residue fields at
maximal ideals of finite type `K`-algebras are finite over `K` (Nullstellensatz). For infinite
`K`, a localization `S_f ≠ 0` is étale over a polynomial ring `K[X₁, …, Xₙ]`; the image of
`Spec S_f` is a nonempty open of `𝔸ⁿ`, so it contains a rational point, and the residue fields
above a rational point are finite separable over `K` as `K[X] → S_f` is unramified.

## Main results

* `Ideal.ResidueField.finite_isSeparable_of_formallyUnramified`: finiteness and separability of
  residue fields over `K` go up along unramified algebras.
* `Ideal.isMaximal_of_finite_residueField`: a prime whose residue field is finite over a field
  `K` is maximal.
* `Algebra.Etale.exists_isPrime_finite_isSeparable_of_mvPolynomial`: a nonzero étale algebra over
  `K[X₁, …, Xₙ]`, `K` infinite, has a prime with finite separable residue field over `K`.
* `Algebra.Smooth.exists_isMaximal_finite_isSeparable`: a nonzero smooth `K`-algebra has a
  maximal ideal with finite separable residue field over `K`.
* `Algebra.Smooth.exists_isMaximal_notMem_finite_isSeparable`: such maximal ideals are dense.
-/

@[expose] public section

open Algebra

variable {K : Type*} [Field K]

section Transfer

variable {P T : Type*} [CommRing P] [CommRing T] [Algebra K P] [Algebra P T] [Algebra K T]
  [IsScalarTower K P T]

/-- Finiteness and separability of residue fields over `K` go up along unramified algebras. -/
lemma Ideal.ResidueField.finite_isSeparable_of_formallyUnramified [EssFiniteType P T]
    [FormallyUnramified P T] (q : Ideal T) [q.IsPrime]
    [Module.Finite K (q.under P).ResidueField] [Algebra.IsSeparable K (q.under P).ResidueField] :
    Module.Finite K q.ResidueField ∧ Algebra.IsSeparable K q.ResidueField := by
  let := Localization.AtPrime.algebraOfLiesOver (q.under P) q
  exact ⟨.trans (q.under P).ResidueField _, .trans K (q.under P).ResidueField _⟩

/-- The residue fields of `q` and of its preimage along a `K`-algebra map that is surjective on
stalks (e.g. a localization) are isomorphic. -/
noncomputable def Ideal.ResidueField.algEquivOfSurjectiveOnStalks (f : P →ₐ[K] T)
    (hf : f.toRingHom.SurjectiveOnStalks) (q : Ideal T) [q.IsPrime] :
    (q.comap (f : P →+* T)).ResidueField ≃ₐ[K] q.ResidueField :=
  .ofBijective (Ideal.ResidueField.mapₐ _ q f rfl) (hf.residueFieldMap_bijective _ q rfl)

end Transfer

/-- A prime ideal whose residue field is finite over a field `K` is maximal. -/
lemma Ideal.isMaximal_of_finite_residueField {S : Type*} [CommRing S] [Algebra K S]
    (q : Ideal S) [q.IsPrime] [Module.Finite K q.ResidueField] : q.IsMaximal := by
  have : Algebra.IsIntegral K (S ⧸ q) :=
    .of_injective (IsScalarTower.toAlgHom K (S ⧸ q) q.ResidueField)
      q.injective_algebraMap_quotient_residueField
  exact Ideal.Quotient.maximal_of_isField _ <|
    isField_of_isIntegral_of_isField' (Field.toIsField K)

/-- If the algebra map `K → L` to a field is surjective, then `L` is finite and separable over
`K`. -/
lemma Algebra.finite_isSeparable_of_surjective {L : Type*} [Field L] [Algebra K L]
    (h : Function.Surjective (algebraMap K L)) :
    Module.Finite K L ∧ Algebra.IsSeparable K L := by
  let e : K ≃ₐ[K] L := .ofBijective (Algebra.ofId K L) ⟨(algebraMap K L).injective, h⟩
  exact ⟨.equiv e.toLinearEquiv, .of_algHom K K e.symm.toAlgHom⟩

section Etale

variable {n : ℕ} {T : Type*} [CommRing T] [Algebra K T] [Algebra (MvPolynomial (Fin n) K) T]
  [IsScalarTower K (MvPolynomial (Fin n) K) T]

/-- Let `K` be an infinite field and `T` a nonzero étale algebra over `K[X₁, …, Xₙ]`. Then `T` has
a prime ideal lying over a rational point, whose residue field is finite and separable over `K`.
-/
theorem Algebra.Etale.exists_isPrime_finite_isSeparable_of_mvPolynomial [Infinite K]
    [Nontrivial T] [Etale (MvPolynomial (Fin n) K) T] :
    ∃ (q : Ideal T) (_ : q.IsPrime), Module.Finite K q.ResidueField ∧
      Algebra.IsSeparable K q.ResidueField := by
  set P := MvPolynomial (Fin n) K
  have hopen :=
    PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation (R := P) (S := T)
  obtain ⟨q₀⟩ := (inferInstance : Nonempty (PrimeSpectrum T))
  obtain ⟨-, ⟨h, rfl⟩, hq₀h, hh⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (Set.mem_range_self q₀) hopen.isOpen_range
  have h0 : h ≠ 0 := by
    rintro rfl
    simp at hq₀h
  obtain ⟨a, ha⟩ : ∃ a : Fin n → K, MvPolynomial.eval a h ≠ 0 := by
    by_contra! H
    exact h0 (MvPolynomial.funext fun x ↦ by simpa using H x)
  have hsurj : Function.Surjective (MvPolynomial.eval a) := fun x ↦
    ⟨MvPolynomial.C x, MvPolynomial.eval_C x⟩
  let m₀ : PrimeSpectrum P := ⟨RingHom.ker (MvPolynomial.eval a),
    (RingHom.ker_isMaximal_of_surjective _ hsurj).isPrime⟩
  obtain ⟨q, hq⟩ := hh (show m₀ ∈ PrimeSpectrum.basicOpen h from ha)
  have hqm : q.asIdeal.under P = RingHom.ker (MvPolynomial.eval a) :=
    congr_arg PrimeSpectrum.asIdeal hq
  have : (q.asIdeal.under P).IsMaximal := hqm ▸ RingHom.ker_isMaximal_of_surjective _ hsurj
  have hK : Function.Surjective (algebraMap K (q.asIdeal.under P).ResidueField) := by
    intro x
    obtain ⟨y, rfl⟩ := (q.asIdeal.under P).algebraMap_residueField_surjective x
    refine ⟨MvPolynomial.eval a y, ?_⟩
    rw [IsScalarTower.algebraMap_apply K P, ← sub_eq_zero, ← map_sub,
      Ideal.algebraMap_residueField_eq_zero, hqm, RingHom.mem_ker, map_sub,
      MvPolynomial.algebraMap_eq, MvPolynomial.eval_C, sub_self]
  obtain ⟨_, _⟩ := Algebra.finite_isSeparable_of_surjective hK
  exact ⟨q.asIdeal, inferInstance,
    Ideal.ResidueField.finite_isSeparable_of_formallyUnramified (P := P) q.asIdeal⟩

end Etale

variable {S : Type*} [CommRing S] [Algebra K S]

/-- Over a perfect field, the residue field at a maximal ideal of a finite type algebra is finite
and separable. -/
lemma Ideal.ResidueField.finite_isSeparable_of_perfectField [PerfectField K] [FiniteType K S]
    (m : Ideal S) [m.IsMaximal] :
    Module.Finite K m.ResidueField ∧ Algebra.IsSeparable K m.ResidueField := by
  let := Ideal.Quotient.field m
  have : Module.Finite K (S ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (S ⧸ m)
  let e : (S ⧸ m) ≃ₐ[K] m.ResidueField :=
    .ofBijective (IsScalarTower.toAlgHom K _ _) m.bijective_algebraMap_quotient_residueField
  have : Module.Finite K m.ResidueField := .equiv e.toLinearEquiv
  exact ⟨this, inferInstance⟩

/-- The localization of a ring away from an element outside a prime ideal is nontrivial. -/
lemma Localization.Away.nontrivial_of_notMem {R : Type*} [CommRing R] (p : Ideal R) [p.IsPrime]
    {f : R} (hf : f ∉ p) : Nontrivial (Localization.Away f) := by
  have := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers f) (Localization.Away f) p
    inferInstance ((Ideal.disjoint_powers_iff_notMem_of_isPrime f).mpr hf)
  rcases subsingleton_or_nontrivial (Localization.Away f) with h | h
  · exact (this.ne_top (Subsingleton.elim _ _)).elim
  · exact h

/-- A nonzero smooth algebra over a field `K` has a prime ideal whose residue field is finite and
separable over `K`. -/
theorem Algebra.Smooth.exists_isPrime_finite_isSeparable [Smooth K S] [Nontrivial S] :
    ∃ (q : Ideal S) (_ : q.IsPrime), Module.Finite K q.ResidueField ∧
      Algebra.IsSeparable K q.ResidueField := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  cases finite_or_infinite K
  · exact ⟨m, hm.isPrime, Ideal.ResidueField.finite_isSeparable_of_perfectField m⟩
  obtain ⟨s, hs, hsm⟩ := Smooth.exists_span_eq_top_isStandardSmooth K S
  obtain ⟨x, hxs, hxm⟩ : ∃ x ∈ s, x ∉ m := by
    by_contra! H
    exact hm.ne_top (top_le_iff.mp (hs ▸ Ideal.span_le.mpr H))
  have hx := hsm x hxs
  have := Localization.Away.nontrivial_of_notMem m hxm
  obtain ⟨n, g, hgC, hg⟩ := RingHom.IsStandardSmooth.exists_etale_mvPolynomial
    (RingHom.isStandardSmooth_algebraMap.mpr hx)
  algebraize [g]
  have : IsScalarTower K (MvPolynomial (Fin n) K) (Localization.Away x) :=
    .of_algebraMap_eq' hgC.symm
  obtain ⟨q, _, _, _⟩ :=
    Etale.exists_isPrime_finite_isSeparable_of_mvPolynomial (K := K) (n := n)
      (T := Localization.Away x)
  let e := Ideal.ResidueField.algEquivOfSurjectiveOnStalks
    (IsScalarTower.toAlgHom K S (Localization.Away x))
    (RingHom.surjectiveOnStalks_of_isLocalization (Submonoid.powers x) _) q
  exact ⟨_, inferInstance, .equiv e.symm.toLinearEquiv, .of_algHom K _ e.toAlgHom⟩

/-- A nonzero smooth algebra over a field `K` has a maximal ideal whose residue field is finite
and separable over `K`. -/
theorem Algebra.Smooth.exists_isMaximal_finite_isSeparable [Smooth K S] [Nontrivial S] :
    ∃ (m : Ideal S) (_ : m.IsMaximal), Module.Finite K m.ResidueField ∧
      Algebra.IsSeparable K m.ResidueField := by
  obtain ⟨q, _, _, _⟩ := exists_isPrime_finite_isSeparable (K := K) (S := S)
  exact ⟨q, Ideal.isMaximal_of_finite_residueField (K := K) q, inferInstance, inferInstance⟩

/-- **Density of separable points.** Let `S` be a smooth algebra over a field `K`. Every nonempty
basic open `D(f)` of `Spec S` contains a maximal ideal whose residue field is finite and
separable over `K`. -/
theorem Algebra.Smooth.exists_isMaximal_notMem_finite_isSeparable [Smooth K S] {f : S}
    (hf : ¬IsNilpotent f) :
    ∃ (m : Ideal S) (_ : m.IsMaximal), f ∉ m ∧ Module.Finite K m.ResidueField ∧
      Algebra.IsSeparable K m.ResidueField := by
  obtain ⟨p, hp, hfp⟩ : ∃ p : Ideal S, p.IsPrime ∧ f ∉ p := by
    simpa [nilpotent_iff_mem_prime] using hf
  have := Localization.Away.nontrivial_of_notMem p hfp
  have : Smooth S (Localization.Away f) := .of_isLocalization_Away f
  have : Smooth K (Localization.Away f) := .comp K S _
  obtain ⟨q, _, _, _⟩ := exists_isPrime_finite_isSeparable (K := K) (S := Localization.Away f)
  let e := Ideal.ResidueField.algEquivOfSurjectiveOnStalks
    (IsScalarTower.toAlgHom K S (Localization.Away f))
    (RingHom.surjectiveOnStalks_of_isLocalization (Submonoid.powers f) _) q
  have : Module.Finite K (q.comap (algebraMap S (Localization.Away f))).ResidueField :=
    .equiv e.symm.toLinearEquiv
  have : Algebra.IsSeparable K (q.comap (algebraMap S (Localization.Away f))).ResidueField :=
    .of_algHom K _ e.toAlgHom
  refine ⟨q.comap (algebraMap S (Localization.Away f)),
    Ideal.isMaximal_of_finite_residueField (K := K) _, fun h ↦ ?_, inferInstance, inferInstance⟩
  exact (inferInstance : q.IsPrime).ne_top
    (Ideal.eq_top_of_isUnit_mem _ h (IsLocalization.Away.algebraMap_isUnit f))
