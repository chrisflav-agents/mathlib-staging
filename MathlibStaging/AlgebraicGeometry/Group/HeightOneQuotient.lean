/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.Group.CartierKernel
public import MathlibStaging.FieldTheory.PurelyInseparable.Jacobson
public import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
public import MathlibStaging.AlgebraicGeometry.HeightOneQuotient

/-!
# The height one quotient of an abelian variety

Let `A` be an abelian variety over an algebraically closed field `k` of characteristic `p`, with
function field `K` and Lie algebra `t_A` of invariant derivations, and let `n ⊆ t_A` be a
`k`-subspace stable under the `p`-map `D ↦ D ^ p` (a restricted Lie subalgebra, since `t_A` is
commutative). Serre (*Groupes algébriques et corps de classes*, exposé 10, proof of Théorème 3)
attaches to `n` the height one isogeny `A ⟶ B = A / n`, with function field `k(B) = K^n`, the
constants of `n`.

The field `K^n`:

* `k`-linearly independent invariant derivations are `K`-linearly independent, by the duality
  with invariant differentials, whose basis `invariantBasis A` is a `K`-basis of `Ω[K⁄k]`. So
  the `K`-span `K·n` of `n` in `Der_k(K)` has dimension `dim_k n`.
* `K·n` is a restricted Lie subalgebra of `Der_k(K)` (Hochschild's formula), so by Jacobson's
  correspondence `[K : K^n] = p ^ dim_k n` and `Der_{K^n}(K) = K·n`. An invariant derivation
  vanishes on `K^n` if and only if it lies in `n`, so `n ↦ K^n` is injective.
* `K^n` contains `K ^ p` and is stable under the translations of `A`.

The scheme `B` is the height one quotient `A / K^n` of `A` by the subfield `K^n` of its function
field (`AlgebraicGeometry.heightOneQuotient`, glued from the spectra of the rings `Γ(A, U)^n` of
sections with germs in `K^n`), over `k` since `K^n` contains `k`. The quotient morphism
`A ⟶ B` is a finite homeomorphism of degree `p ^ dim_k n`, and `B` is integral and of finite type
over `k`.

## Main results

* `AlgebraicGeometry.InvariantDerivation.finrank_functionFieldSpan`: `dim_K (K·n) = dim_k n`.
* `AlgebraicGeometry.InvariantDerivation.constantsField`: the field `K^n`, with
  `finrank_constantsField` (`[K : K^n] = p ^ dim_k n`), `derivations_constantsField`
  (`Der_{K^n}(K) = K·n`), `constantsField_le_constantsField_iff` (`n ↦ K^n` is an order embedding
  into the dual order) and `translationFun_mem_constantsField` (translation invariance).
* `AlgebraicGeometry.InvariantDerivation.heightOneQuotient`: the height one quotient `A / n` over
  `k`, of finite type, and `AlgebraicGeometry.InvariantDerivation.toHeightOneQuotient`: the
  quotient morphism `A ⟶ A / n`, finite and a homeomorphism
  (`isHomeomorph_toHeightOneQuotient`).
* `AlgebraicGeometry.InvariantDerivation.degree_toHeightOneQuotient`: `A ⟶ A / n` has degree
  `p ^ dim_k n`.

## Implementation notes

`B` is not constructed as the normalization of `A` (or of its Frobenius twist) in `K^n`: that
would need the normality of `A`, which mathlib does not have for smooth schemes.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GrpObj Module

namespace AlgebraicGeometry

universe u

variable {k : Type u} [Field k]

attribute [local instance] Over.stalkAlgebra

namespace InvariantDerivation

open InvariantDifferential

variable {A : Over (Spec (.of k))} [GrpObj A] [IsAbelianVariety A] [IsAlgClosed k]

omit [IsAlgClosed k] in
/-- The function field of `A` has the characteristic of `k`. -/
lemma charP_functionField (p : ℕ) [CharP k p] :
    CharP (A.left.presheaf.stalk (genericPoint A.left)) p :=
  (algebraMap k (A.left.presheaf.stalk (genericPoint A.left))).charP_iff_charP p |>.mp ‹_›

attribute [local instance] charP_functionField

section span

variable (A) in
/-- The invariantCoordinates `D ↦ (⟨D, ωᵢ⟩)ᵢ` of a derivation of `k(A)` with respect to the basis
`invariantBasis A` of `Ω[k(A)⁄k]`. -/
noncomputable def invariantCoordinates :
    Derivation k (A.left.presheaf.stalk (genericPoint A.left))
        (A.left.presheaf.stalk (genericPoint A.left))
      →ₗ[A.left.presheaf.stalk (genericPoint A.left)]
        Fin (dim A) → A.left.presheaf.stalk (genericPoint A.left) :=
  LinearMap.pi fun i ↦
    LinearMap.applyₗ (invariantBasis A i) ∘ₗ Over.kaehlerStalkPairing.toLinearMap

lemma invariantCoordinates_apply (D : Derivation k (A.left.presheaf.stalk (genericPoint A.left))
      (A.left.presheaf.stalk (genericPoint A.left))) (i : Fin (dim A)) :
    invariantCoordinates A D i = Over.kaehlerStalkPairing D (invariantBasis A i) := rfl

lemma invariantCoordinates_injective : Function.Injective (invariantCoordinates A) := fun _ _ h ↦
  Over.kaehlerStalkPairing_injective ((invariantBasis A).ext fun i ↦ congr_fun h i)

lemma invariantCoordinates_val (D : invariant A) :
    invariantCoordinates A D.val =
      algebraMap k _ ∘ fun i ↦ pairing A D (invariantBasisElem A i) := by
  ext i
  rw [invariantCoordinates_apply, Function.comp_apply, algebraMap_pairing]
  rfl

/-- **Invariant derivations are linearly independent over the function field.** A family of
invariant derivations that is linearly independent over `k` is linearly independent over
`k(A)`. -/
theorem linearIndependent_val {ιb : Type*} {v : ιb → invariant A} (hv : LinearIndependent k v) :
    LinearIndependent (A.left.presheaf.stalk (genericPoint A.left)) fun i ↦ (v i).val := by
  let c : invariant A →ₗ[k] Fin (dim A) → k :=
    LinearMap.pi fun i ↦ LinearMap.applyₗ (invariantBasisElem A i) ∘ₗ pairing A
  have hc : Function.Injective c := fun _ _ h ↦
    invariantCoordinates_injective.comp Subtype.val_injective
    (by rw [Function.comp_apply, Function.comp_apply, invariantCoordinates_val,
          invariantCoordinates_val]
        exact congr_arg _ h)
  have := linearIndependent_algebraMap_comp_iff
    (S := A.left.presheaf.stalk (genericPoint A.left)) |>.mpr
    (hv.map' c (LinearMap.ker_eq_bot.mpr hc))
  refine LinearIndependent.of_comp (invariantCoordinates A) ?_
  convert this using 1
  ext i : 1
  exact invariantCoordinates_val (v i)

variable (A) in
/-- The `k(A)`-span `k(A)·n` in `Der_k(k(A))` of a `k`-subspace `n` of invariant derivations. -/
noncomputable def functionFieldSpan (n : Submodule k (invariant A)) :
    Submodule (A.left.presheaf.stalk (genericPoint A.left))
      (Derivation k (A.left.presheaf.stalk (genericPoint A.left))
        (A.left.presheaf.stalk (genericPoint A.left))) :=
  Submodule.span _ ((fun D : invariant A ↦ D.val) '' n)

omit [IsAlgClosed k] in
lemma functionFieldSpan_eq_span_range (n : Submodule k (invariant A)) {ιb : Type*}
    (b : Basis ιb k n) :
    functionFieldSpan A n = Submodule.span _ (Set.range fun i ↦ (b i).val.val) := by
  let L : n →ₗ[k] Derivation k (A.left.presheaf.stalk (genericPoint A.left))
      (A.left.presheaf.stalk (genericPoint A.left)) :=
    (invariant A).toSubmodule.subtype ∘ₗ n.subtype
  refine le_antisymm (Submodule.span_le.mpr ?_)
    (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨(b i).val, (b i).property, rfl⟩))
  rintro _ ⟨D, hD, rfl⟩
  refine Submodule.span_le_restrictScalars k _ _ ?_
  have := Submodule.mem_map_of_mem (f := L) (b.mem_span ⟨D, hD⟩)
  rwa [Submodule.map_span, ← Set.range_comp] at this

instance (n : Submodule k (invariant A)) :
    FiniteDimensional (A.left.presheaf.stalk (genericPoint A.left)) (functionFieldSpan A n) := by
  rw [functionFieldSpan_eq_span_range n (Module.finBasis k n)]
  exact FiniteDimensional.span_of_finite _ (Set.finite_range _)

/-- **The `k(A)`-span of `n` has dimension `dim_k n`.** -/
theorem finrank_functionFieldSpan (n : Submodule k (invariant A)) :
    finrank (A.left.presheaf.stalk (genericPoint A.left)) (functionFieldSpan A n) =
      finrank k n := by
  let b := Module.finBasis k n
  rw [functionFieldSpan_eq_span_range n b, finrank_span_eq_card, Fintype.card_fin]
  exact linearIndependent_val (v := fun i ↦ (b i).val)
    (b.linearIndependent.map' n.subtype n.ker_subtype)

/-- An invariant derivation in the `k(A)`-span of `n` lies in `n`. -/
theorem val_mem_functionFieldSpan_iff {n : Submodule k (invariant A)} {D : invariant A} :
    D.val ∈ functionFieldSpan A n ↔ D ∈ n := by
  refine ⟨fun hD ↦ ?_, fun hD ↦ Submodule.subset_span ⟨D, hD, rfl⟩⟩
  by_contra hDn
  let b := Module.finBasis k n
  have hli : LinearIndependent k fun o : Option (Fin (finrank k n)) ↦
      Option.casesOn' o D fun i ↦ (b i).val := by
    refine (b.linearIndependent.map' n.subtype n.ker_subtype).option fun h ↦ hDn ?_
    exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (b i).property) h
  have := linearIndependent_option'.mp (by
    convert linearIndependent_val hli using 2 with o
    cases o <;> rfl)
  rw [functionFieldSpan_eq_span_range n b] at hD
  exact this.2 hD

end span

section constants

variable (A) in
/-- The constants `k(A)^n` of a `k`-subspace `n` of invariant derivations: the function field of
the height one quotient `A / n`. -/
noncomputable def constantsField (n : Submodule k (invariant A)) :
    IntermediateField k (A.left.presheaf.stalk (genericPoint A.left)) :=
  IntermediateField.constants ((fun D : invariant A ↦ D.val) '' n)

omit [IsAlgClosed k] in
lemma mem_constantsField {n : Submodule k (invariant A)}
    {x : A.left.presheaf.stalk (genericPoint A.left)} :
    x ∈ constantsField A n ↔ ∀ D ∈ n, D.val x = 0 := by
  simp [constantsField, IntermediateField.mem_constants]

omit [IsAlgClosed k] in
lemma constantsField_eq_constants_span (n : Submodule k (invariant A)) :
    constantsField A n = IntermediateField.constants (functionFieldSpan A n : Set _) :=
  (IntermediateField.constants_span _).symm

omit [IsAlgClosed k] in
lemma pow_mem_constantsField (p : ℕ) [CharP k p] (n : Submodule k (invariant A))
    (x : A.left.presheaf.stalk (genericPoint A.left)) : x ^ p ∈ constantsField A n :=
  IntermediateField.pow_mem_constants p _ x

omit [IsAlgClosed k] in
/-- **The constants of `n` are translation-invariant.** -/
lemma translationFun_mem_constantsField {n : Submodule k (invariant A)}
    {x : A.left.presheaf.stalk (genericPoint A.left)} (hx : x ∈ constantsField A n)
    (g : 𝟙_ (Over (Spec (.of k))) ⟶ A) : translationFun g x ∈ constantsField A n :=
  mem_constantsField.mpr fun D hD ↦ by rw [D.property g x, mem_constantsField.mp hx D hD, map_zero]

variable (p : ℕ) [Fact p.Prime] [CharP k p]

/-- The `k(A)`-span of a `k`-subspace of invariant derivations stable under the `p`-map is a
restricted Lie subalgebra of `Der_k(k(A))`. -/
theorem isRestrictedLieSubmodule_functionFieldSpan {n : Submodule k (invariant A)}
    (hn : ∀ D ∈ n, pMap A p D ∈ n) :
    Derivation.IsRestrictedLieSubmodule p (functionFieldSpan A n) :=
  Derivation.isRestrictedLieSubmodule_span p
    (by rintro _ ⟨D, -, rfl⟩ _ ⟨E, -, rfl⟩; exact lie_eq_zero D.property E.property)
    (by rintro _ ⟨D, hD, rfl⟩; exact Submodule.subset_span ⟨pMap A p D, hn D hD, rfl⟩)

/-- **The degree of the constants.** `[k(A) : k(A)^n] = p ^ dim_k n` for a `k`-subspace `n` of
invariant derivations stable under the `p`-map. -/
theorem finrank_constantsField {n : Submodule k (invariant A)} (hn : ∀ D ∈ n, pMap A p D ∈ n) :
    finrank (constantsField A n) (A.left.presheaf.stalk (genericPoint A.left)) =
      p ^ finrank k n := by
  rw [constantsField_eq_constants_span,
    (isRestrictedLieSubmodule_functionFieldSpan p hn).finrank_constants,
    finrank_functionFieldSpan]

theorem finiteDimensional_constantsField {n : Submodule k (invariant A)}
    (hn : ∀ D ∈ n, pMap A p D ∈ n) :
    FiniteDimensional (constantsField A n) (A.left.presheaf.stalk (genericPoint A.left)) := by
  rw [constantsField_eq_constants_span]
  exact (isRestrictedLieSubmodule_functionFieldSpan p hn).finiteDimensional_constants

/-- **The derivations vanishing on the constants.** `Der_{k(A)^n}(k(A)) = k(A)·n` for a
`k`-subspace `n` of invariant derivations stable under the `p`-map. -/
theorem derivations_constantsField {n : Submodule k (invariant A)} (hn : ∀ D ∈ n, pMap A p D ∈ n) :
    IntermediateField.derivations (constantsField A n) = functionFieldSpan A n := by
  rw [constantsField_eq_constants_span,
    (isRestrictedLieSubmodule_functionFieldSpan p hn).derivations_constants]

/-- An invariant derivation vanishes on `k(A)^n` if and only if it lies in `n`. -/
theorem val_mem_derivations_constantsField_iff {n : Submodule k (invariant A)}
    (hn : ∀ D ∈ n, pMap A p D ∈ n) {D : invariant A} :
    D.val ∈ IntermediateField.derivations (constantsField A n) ↔ D ∈ n := by
  rw [derivations_constantsField p hn, val_mem_functionFieldSpan_iff]

/-- **`n ↦ k(A)^n` is an order embedding into the dual order** on the `k`-subspaces of invariant
derivations stable under the `p`-map. -/
theorem constantsField_le_constantsField_iff {n m : Submodule k (invariant A)}
    (hn : ∀ D ∈ n, pMap A p D ∈ n) : constantsField A n ≤ constantsField A m ↔ m ≤ n := by
  refine ⟨fun h D hD ↦ ?_,
    fun h x hx ↦ mem_constantsField.mpr fun D hD ↦ mem_constantsField.mp hx D (h hD)⟩
  rw [← val_mem_derivations_constantsField_iff p hn]
  exact fun x hx ↦ mem_constantsField.mp (h hx) D hD

theorem constantsField_injective {n m : Submodule k (invariant A)}
    (hn : ∀ D ∈ n, pMap A p D ∈ n) (hm : ∀ D ∈ m, pMap A p D ∈ m)
    (h : constantsField A n = constantsField A m) : n = m :=
  le_antisymm ((constantsField_le_constantsField_iff p hm).mp h.ge)
    ((constantsField_le_constantsField_iff p hn).mp h.le)

end constants

section heightOneQuotient

variable (n : Submodule k (invariant A)) (p : ℕ) [Fact p.Prime] [CharP k p]

omit [IsAlgClosed k] [Fact p.Prime] [CharP k p] in
lemma germ_appTop (c : k) :
    A.left.presheaf.germ ⊤ (genericPoint A.left) trivial
        (A.hom.appTop ((Scheme.ΓSpecIso (.of k)).inv c)) =
      algebraMap k (A.left.presheaf.stalk (genericPoint A.left)) c := by
  rw [Over.stalkAlgebra, Scheme.Hom.stalkAlgebra_algebraMap]
  rfl

omit [IsAlgClosed k] [Fact p.Prime] [CharP k p] in
lemma appTop_mem_subring (r : Γ(Spec (.of k), ⊤)) :
    A.hom.appTop r ∈ HeightOneQuotient.subring (constantsField A n).toSubfield ⊤ := fun h ↦ by
  obtain ⟨c, rfl⟩ : ∃ c, (Scheme.ΓSpecIso (.of k)).inv c = r :=
    ⟨(Scheme.ΓSpecIso (.of k)).hom r, by simp⟩
  rw [germ_appTop]
  exact algebraMap_mem (constantsField A n) c

variable (A) in
/-- **The height one quotient `A / n`** of `A` by a `k`-subspace `n` of invariant derivations, as
a scheme over `k`: the height one quotient of `A` by the constants `k(A)^n`. -/
noncomputable def heightOneQuotient : Over (Spec (.of k)) :=
  Over.mk (HeightOneQuotient.liftSpec (constantsField A n).toSubfield (pow_mem_constantsField p n)
    A.hom (appTop_mem_subring n))

/-- **The height one quotient morphism** `A ⟶ A / n`. -/
noncomputable def toHeightOneQuotient : A ⟶ heightOneQuotient A n p :=
  Over.homMk (AlgebraicGeometry.toHeightOneQuotient (constantsField A n).toSubfield
    (pow_mem_constantsField p n))
    (HeightOneQuotient.toHeightOneQuotient_liftSpec _ _ A.hom (appTop_mem_subring n))

omit [IsAlgClosed k] in
lemma toHeightOneQuotient_left : (toHeightOneQuotient n p).left =
    AlgebraicGeometry.toHeightOneQuotient (constantsField A n).toSubfield
      (pow_mem_constantsField p n) :=
  rfl

omit [IsAlgClosed k] in
lemma toHeightOneQuotient_hom :
    AlgebraicGeometry.toHeightOneQuotient (constantsField A n).toSubfield
      (pow_mem_constantsField p n) ≫ (heightOneQuotient A n p).hom = A.hom :=
  HeightOneQuotient.toHeightOneQuotient_liftSpec _ _ _ _

omit [IsAlgClosed k] in
instance : IsIntegral (heightOneQuotient A n p).left :=
  HeightOneQuotient.isIntegral (constantsField A n).toSubfield (pow_mem_constantsField p n)

omit [IsAlgClosed k] in
/-- The height one quotient `A / n` is of finite type over `k`. -/
instance : LocallyOfFiniteType (heightOneQuotient A n p).hom :=
  HeightOneQuotient.locallyOfFiniteType_liftSpec _ _ A.hom (appTop_mem_subring n)

omit [IsAlgClosed k] in
/-- The quotient morphism `A ⟶ A / n` is finite. -/
instance : IsFinite (toHeightOneQuotient n p).left := by
  have : LocallyOfFiniteType (AlgebraicGeometry.toHeightOneQuotient (constantsField A n).toSubfield
      (pow_mem_constantsField p n) ≫ (heightOneQuotient A n p).hom) := by
    rw [toHeightOneQuotient_hom]
    infer_instance
  exact HeightOneQuotient.isFinite _ _ (heightOneQuotient A n p).hom

omit [IsAlgClosed k] in
instance : Surjective (toHeightOneQuotient n p).left :=
  HeightOneQuotient.surjective _ _

omit [IsAlgClosed k] in
/-- **The quotient morphism `A ⟶ A / n` is a homeomorphism.** -/
theorem isHomeomorph_toHeightOneQuotient : IsHomeomorph (toHeightOneQuotient n p).left :=
  HeightOneQuotient.isHomeomorph _ _

omit [IsAlgClosed k] in
/-- The height one quotient `A / n` is proper over `k`. -/
instance : IsProper (heightOneQuotient A n p).hom := by
  have : IsProper (AlgebraicGeometry.toHeightOneQuotient (constantsField A n).toSubfield
      (pow_mem_constantsField p n) ≫ (heightOneQuotient A n p).hom) := by
    rw [toHeightOneQuotient_hom]
    infer_instance
  exact @HeightOneQuotient.isProper _ _ _ _ _ _ _ _ _ this
    (inferInstance : LocallyOfFiniteType (heightOneQuotient A n p).hom)

omit [IsAlgClosed k] [GrpObj A] [IsAbelianVariety A] [Fact p.Prime] [CharP k p] in
/-- A scheme separated over `k` is separated. -/
lemma isSeparated_left {Y : Over (Spec (.of k))} [IsSeparated Y.hom] : Y.left.IsSeparated :=
  ⟨by rw [← terminal.comp_from Y.hom]; infer_instance⟩

omit [IsAlgClosed k] in
instance : (heightOneQuotient A n p).left.IsSeparated :=
  isSeparated_left

/-- **The universal property of the height one quotient `A / n`.** A morphism `g : A ⟶ Y` over
`k` to a separated `k`-scheme such that the functions `g^* s` have germs in `k(A)^n` factors
through `A ⟶ A / n`. -/
noncomputable def lift {Y : Over (Spec (.of k))} [IsSeparated Y.hom] (g : A ⟶ Y)
    (hg : ∀ (V : Y.left.Opens) (s : Γ(Y.left, V)),
      g.left.app V s ∈ HeightOneQuotient.subring (constantsField A n).toSubfield (g.left ⁻¹ᵁ V)) :
    heightOneQuotient A n p ⟶ Y :=
  have : Y.left.IsSeparated := isSeparated_left
  Over.homMk (HeightOneQuotient.lift _ (pow_mem_constantsField p n) g.left hg)
    (HeightOneQuotient.hom_ext _ (pow_mem_constantsField p n)
      ((HeightOneQuotient.toHeightOneQuotient_lift_assoc _ _ g.left hg Y.hom).trans
        ((Over.w g).trans (toHeightOneQuotient_hom n p).symm)))

omit [IsAlgClosed k] in
@[reassoc (attr := simp)]
lemma toHeightOneQuotient_lift {Y : Over (Spec (.of k))} [IsSeparated Y.hom] (g : A ⟶ Y)
    (hg : ∀ (V : Y.left.Opens) (s : Γ(Y.left, V)),
      g.left.app V s ∈ HeightOneQuotient.subring (constantsField A n).toSubfield (g.left ⁻¹ᵁ V)) :
    toHeightOneQuotient n p ≫ lift n p g hg = g := by
  have : Y.left.IsSeparated := isSeparated_left
  ext1
  exact HeightOneQuotient.toHeightOneQuotient_lift _ _ g.left hg

omit [IsAlgClosed k] in
/-- Morphisms out of `A / n` into a separated `k`-scheme are determined by their composite with
`A ⟶ A / n`. -/
lemma hom_ext {Y : Over (Spec (.of k))} [IsSeparated Y.hom] {f₁ f₂ : heightOneQuotient A n p ⟶ Y}
    (h : toHeightOneQuotient n p ≫ f₁ = toHeightOneQuotient n p ≫ f₂) : f₁ = f₂ := by
  have : Y.left.IsSeparated := isSeparated_left
  ext1
  exact HeightOneQuotient.hom_ext _ _ (congr_arg CommaMorphism.left h)

/-- **The degree of the height one quotient.** The quotient morphism `A ⟶ A / n` by a
`k`-subspace `n` of invariant derivations stable under the `p`-map has degree `p ^ dim_k n`. -/
theorem degree_toHeightOneQuotient (hn : ∀ D ∈ n, pMap A p D ∈ n) :
    (toHeightOneQuotient n p).left.degree = p ^ finrank k n :=
  (AlgebraicGeometry.degree_toHeightOneQuotient (constantsField A n).toSubfield
    (pow_mem_constantsField p n)).trans (finrank_constantsField p hn)

end heightOneQuotient

end InvariantDerivation

end AlgebraicGeometry
