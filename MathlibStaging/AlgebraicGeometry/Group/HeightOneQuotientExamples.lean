/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.Group.HeightOneQuotient

/-!
# Examples: the height one quotient of an abelian variety

Usage examples (tests) for `MathlibStaging.AlgebraicGeometry.Group.HeightOneQuotient` and for the
general lemmas on degrees of morphisms it uses.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry InvariantDerivation Module

attribute [local instance] Over.stalkAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {A : Over (Spec (.of k))} [GrpObj A] [IsAbelianVariety A] (n : Submodule k (invariant A))

/-- The `k(A)`-span of `n` in `Der_k(k(A))` has dimension `dim_k n`. -/
example : finrank (A.left.presheaf.stalk (genericPoint A.left)) (span A n) = finrank k n :=
  finrank_span n

/-- An invariant derivation in the `k(A)`-span of `n` lies in `n`. -/
example (D : invariant A) : D.val ∈ span A n ↔ D ∈ n :=
  val_mem_span_iff

/-- The constants `k(A)^n` contain the `p`-th powers and are translation-invariant. -/
example (x : A.left.presheaf.stalk (genericPoint A.left)) (g : 𝟙_ (Over (Spec (.of k))) ⟶ A)
    (hx : x ∈ constants A n) :
    x ^ p ∈ constants A n ∧ InvariantDifferential.translationFun g x ∈ constants A n :=
  ⟨pow_mem_constants p n x, translationFun_mem_constants hx g⟩

variable {n} (hn : ∀ D ∈ n, pMap A p D ∈ n)

include hn

/-- Jacobson's correspondence for `n`: `[k(A) : k(A)^n] = p ^ dim_k n` and
`Der_{k(A)^n}(k(A)) = k(A)·n`. -/
example : finrank (constants A n) (A.left.presheaf.stalk (genericPoint A.left)) = p ^ finrank k n ∧
    IntermediateField.derivations (constants A n) = span A n :=
  ⟨finrank_constants p hn, derivations_constants p hn⟩

/-- The constants determine `n`. -/
example {m : Submodule k (invariant A)} (hm : ∀ D ∈ m, pMap A p D ∈ m)
    (h : constants A n = constants A m) : n = m :=
  constants_injective p hn hm h

/-- **The height one quotient** `A ⟶ A / n` is a morphism over `k` of degree `p ^ dim_k n`. -/
example : (toQuotient n p).left = toQuotientScheme n p ∧
    (toQuotientScheme n p).degree = p ^ finrank k n :=
  ⟨rfl, degree_toQuotientScheme n p hn⟩

omit hn

/-- The height one quotient is integral, and the quotient morphism is bijective on points. -/
example : IsIntegral (quotient A n p).left ∧ Function.Bijective (toQuotient n p).left :=
  ⟨inferInstanceAs (IsIntegral (quotientScheme n p)),
    toQuotientScheme_injective n p, toQuotientScheme_surjective n p⟩

/-- Over an affine open `U` of `A`, the sections with constant germs have fraction field
`k(A)^n`. -/
example {U : A.left.Opens} (hU : IsAffineOpen U) (h : genericPoint A.left ∈ U) :
    letI := (constantsGerm A n h).toAlgebra
    IsFractionRing (constantsSubring A n U) (constants A n) :=
  isFractionRing_constantsSubring n p hU h

/-- The constants over `D(r)` are the localization of the constants over `U` away from
`r ^ p`. -/
example {U : A.left.Opens} (hU : IsAffineOpen U) (r : Γ(A.left, U)) :
    letI := ((constantsPresheaf A n).map (homOfLE (A.left.basicOpen_le r)).op).hom.toAlgebra
    IsLocalization.Away ((frobeniusConstants A n p).app (.op U) r)
      ((constantsPresheaf A n).obj (.op (A.left.basicOpen r))) :=
  isLocalizationAway_constantsSubring n p hU r

/-- The `p`-th power map of a ring in which `p` vanishes is a ring homomorphism, also for the zero
ring. -/
example (R : Type*) [CommRing R] (h : (p : R) = 0) (x y : R) : (x + y) ^ p = x ^ p + y ^ p :=
  map_add (frobeniusOfNatCastEqZero R p h) x y

/-- Open immersions with nonempty source into integral schemes are dominant, and of degree one if
the source is integral. -/
example {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsOpenImmersion f] :
    IsDominant f :=
  f.isDominant_of_isOpenImmersion

example {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsOpenImmersion f]
    [IsDominant f] : f.degree = 1 :=
  f.degree_eq_one_of_isOpenImmersion

/-- The degree of `Spec S ⟶ Spec R` for an extension of domains is the degree of the extension of
fraction fields. -/
example {R S : CommRingCat.{u}} [IsDomain R] [IsDomain S] (φ : R ⟶ S) [IsDominant (Spec.map φ)]
    (K L : Type*) [Field K] [Field L] [Algebra R K] [Algebra S L] [IsFractionRing R K]
    [IsFractionRing S L] [Algebra K L]
    (h : ∀ x : R, algebraMap K L (algebraMap R K x) = algebraMap S L (φ x)) :
    (Spec.map φ).degree = finrank K L :=
  degree_SpecMap φ K L h
