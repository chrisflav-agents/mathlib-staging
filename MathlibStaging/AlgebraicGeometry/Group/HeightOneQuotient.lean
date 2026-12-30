/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.Group.CartierKernel
public import MathlibStaging.FieldTheory.PurelyInseparable.Jacobson
public import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

/-!
# The function field of a height one quotient of an abelian variety

Let `A` be an abelian variety over an algebraically closed field `k` of characteristic `p`, with
function field `K` and Lie algebra `t_A` of invariant derivations, and let `n ⊆ t_A` be a
`k`-subspace stable under the `p`-map `D ↦ D ^ p` (a restricted Lie subalgebra, since `t_A` is
commutative). Serre (*Groupes algébriques et corps de classes*, exposé 10, proof of Théorème 3)
attaches to `n` the height one isogeny `A ⟶ B = A / n`, with function field `k(B) = K^n`, the
constants of `n`. This file studies the field `K^n`:

* `k`-linearly independent invariant derivations are `K`-linearly independent, by the duality
  with invariant differentials, whose basis `invariantBasis A` is a `K`-basis of `Ω[K⁄k]`. So
  the `K`-span `K·n` of `n` in `Der_k(K)` has dimension `dim_k n`.
* `K·n` is a restricted Lie subalgebra of `Der_k(K)` (Hochschild's formula), so by Jacobson's
  correspondence `[K : K^n] = p ^ dim_k n` and `Der_{K^n}(K) = K·n`. An invariant derivation
  vanishes on `K^n` if and only if it lies in `n`, so `n ↦ K^n` is injective.
* `K^n` contains `K ^ p` and is stable under the translations of `A`.

## Main results

* `AlgebraicGeometry.InvariantDerivation.linearIndependent_val`: `k`-independent invariant
  derivations are `K`-independent.
* `AlgebraicGeometry.InvariantDerivation.finrank_span`: `dim_K (K·n) = dim_k n`.
* `AlgebraicGeometry.InvariantDerivation.constants`: the field `K^n`.
* `AlgebraicGeometry.InvariantDerivation.finrank_constants`: `[K : K^n] = p ^ dim_k n`.
* `AlgebraicGeometry.InvariantDerivation.derivations_constants`: `Der_{K^n}(K) = K·n`.
* `AlgebraicGeometry.InvariantDerivation.val_mem_derivations_constants_iff`: an invariant
  derivation vanishes on `K^n` if and only if it lies in `n`.
* `AlgebraicGeometry.InvariantDerivation.constants_le_constants_iff`: `n ↦ K^n` is an order
  embedding into the dual order.
* `AlgebraicGeometry.InvariantDerivation.translationFun_mem_constants`: `K^n` is
  translation-invariant.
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

section span

variable (A) in
/-- The coordinates `D ↦ (⟨D, ωᵢ⟩)ᵢ` of a derivation of `k(A)` with respect to the basis
`invariantBasis A` of `Ω[k(A)⁄k]`. -/
noncomputable def coordinates :
    Derivation k (A.left.presheaf.stalk (genericPoint A.left))
        (A.left.presheaf.stalk (genericPoint A.left)) →ₗ[A.left.presheaf.stalk (genericPoint A.left)]
      Fin (dim A) → A.left.presheaf.stalk (genericPoint A.left) :=
  LinearMap.pi fun i ↦
    LinearMap.applyₗ (invariantBasis A i) ∘ₗ Over.kaehlerStalkPairing.toLinearMap

lemma coordinates_apply (D : Derivation k (A.left.presheaf.stalk (genericPoint A.left))
      (A.left.presheaf.stalk (genericPoint A.left))) (i : Fin (dim A)) :
    coordinates A D i = Over.kaehlerStalkPairing D (invariantBasis A i) := rfl

lemma coordinates_injective : Function.Injective (coordinates A) := fun _ _ h ↦
  Over.kaehlerStalkPairing_injective ((invariantBasis A).ext fun i ↦ congr_fun h i)

lemma coordinates_val (D : invariant A) :
    coordinates A D.val = algebraMap k _ ∘ fun i ↦ pairing A D (invariantBasisElem A i) := by
  ext i
  rw [coordinates_apply, Function.comp_apply, algebraMap_pairing]
  rfl

/-- **Invariant derivations are linearly independent over the function field.** A family of
invariant derivations that is linearly independent over `k` is linearly independent over
`k(A)`. -/
theorem linearIndependent_val {ιb : Type*} {v : ιb → invariant A} (hv : LinearIndependent k v) :
    LinearIndependent (A.left.presheaf.stalk (genericPoint A.left)) fun i ↦ (v i).val := by
  let c : invariant A →ₗ[k] Fin (dim A) → k :=
    LinearMap.pi fun i ↦ LinearMap.applyₗ (invariantBasisElem A i) ∘ₗ pairing A
  have hc : Function.Injective c := fun _ _ h ↦ coordinates_injective.comp Subtype.val_injective
    (by rw [Function.comp_apply, Function.comp_apply, coordinates_val, coordinates_val]
        exact congr_arg _ h)
  have := linearIndependent_algebraMap_comp_iff
    (S := A.left.presheaf.stalk (genericPoint A.left)) |>.mpr
    (hv.map' c (LinearMap.ker_eq_bot.mpr hc))
  refine LinearIndependent.of_comp (coordinates A) ?_
  convert this using 1
  ext i : 1
  exact coordinates_val (v i)

variable (A) in
/-- The `k(A)`-span `k(A)·n` in `Der_k(k(A))` of a `k`-subspace `n` of invariant derivations. -/
noncomputable def span (n : Submodule k (invariant A)) :
    Submodule (A.left.presheaf.stalk (genericPoint A.left))
      (Derivation k (A.left.presheaf.stalk (genericPoint A.left))
        (A.left.presheaf.stalk (genericPoint A.left))) :=
  Submodule.span _ ((fun D : invariant A ↦ D.val) '' n)

omit [IsAlgClosed k] in
lemma span_eq_span_range (n : Submodule k (invariant A)) {ιb : Type*} (b : Basis ιb k n) :
    span A n = Submodule.span _ (Set.range fun i ↦ (b i).val.val) := by
  let L : n →ₗ[k] Derivation k (A.left.presheaf.stalk (genericPoint A.left))
      (A.left.presheaf.stalk (genericPoint A.left)) := (invariant A).toSubmodule.subtype ∘ₗ n.subtype
  refine le_antisymm (Submodule.span_le.mpr ?_)
    (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨(b i).val, (b i).property, rfl⟩))
  rintro _ ⟨D, hD, rfl⟩
  refine Submodule.span_le_restrictScalars k _ _ ?_
  have := Submodule.mem_map_of_mem (f := L) (b.mem_span ⟨D, hD⟩)
  rwa [Submodule.map_span, ← Set.range_comp] at this

instance (n : Submodule k (invariant A)) :
    FiniteDimensional (A.left.presheaf.stalk (genericPoint A.left)) (span A n) := by
  rw [span_eq_span_range n (Module.finBasis k n)]
  exact FiniteDimensional.span_of_finite _ (Set.finite_range _)

/-- **The `k(A)`-span of `n` has dimension `dim_k n`.** -/
theorem finrank_span (n : Submodule k (invariant A)) :
    finrank (A.left.presheaf.stalk (genericPoint A.left)) (span A n) = finrank k n := by
  let b := Module.finBasis k n
  rw [span_eq_span_range n b, finrank_span_eq_card, Fintype.card_fin]
  exact linearIndependent_val (v := fun i ↦ (b i).val)
    (b.linearIndependent.map' n.subtype n.ker_subtype)

/-- An invariant derivation in the `k(A)`-span of `n` lies in `n`. -/
theorem val_mem_span_iff {n : Submodule k (invariant A)} {D : invariant A} :
    D.val ∈ span A n ↔ D ∈ n := by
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
  rw [span_eq_span_range n b] at hD
  exact this.2 hD

end span

section constants

variable (A) in
/-- The constants `k(A)^n` of a `k`-subspace `n` of invariant derivations: the function field of
the height one quotient `A / n`. -/
noncomputable def constants (n : Submodule k (invariant A)) :
    IntermediateField k (A.left.presheaf.stalk (genericPoint A.left)) :=
  IntermediateField.constants ((fun D : invariant A ↦ D.val) '' n)

omit [IsAlgClosed k] in
lemma mem_constants {n : Submodule k (invariant A)}
    {x : A.left.presheaf.stalk (genericPoint A.left)} :
    x ∈ constants A n ↔ ∀ D ∈ n, D.val x = 0 := by
  simp [constants, IntermediateField.mem_constants]

omit [IsAlgClosed k] in
lemma constants_eq_constants_span (n : Submodule k (invariant A)) :
    constants A n = IntermediateField.constants (span A n : Set _) :=
  (IntermediateField.constants_span _).symm

omit [IsAlgClosed k] in
lemma pow_mem_constants (p : ℕ) [CharP k p] (n : Submodule k (invariant A))
    (x : A.left.presheaf.stalk (genericPoint A.left)) : x ^ p ∈ constants A n :=
  have := (algebraMap k (A.left.presheaf.stalk (genericPoint A.left))).charP_iff_charP p |>.mp ‹_›
  IntermediateField.pow_mem_constants p _ x

omit [IsAlgClosed k] in
/-- **The constants of `n` are translation-invariant.** -/
lemma translationFun_mem_constants {n : Submodule k (invariant A)}
    {x : A.left.presheaf.stalk (genericPoint A.left)} (hx : x ∈ constants A n)
    (g : 𝟙_ (Over (Spec (.of k))) ⟶ A) : translationFun g x ∈ constants A n :=
  mem_constants.mpr fun D hD ↦ by rw [D.property g x, mem_constants.mp hx D hD, map_zero]

variable (p : ℕ) [Fact p.Prime] [CharP k p]

/-- The `k(A)`-span of a `k`-subspace of invariant derivations stable under the `p`-map is a
restricted Lie subalgebra of `Der_k(k(A))`. -/
theorem isRestrictedLieSubmodule_span {n : Submodule k (invariant A)}
    (hn : ∀ D ∈ n, pMap A p D ∈ n) :
    have := (algebraMap k (A.left.presheaf.stalk (genericPoint A.left))).charP_iff_charP p |>.mp ‹_›
    Derivation.IsRestrictedLieSubmodule p (span A n) :=
  have := (algebraMap k (A.left.presheaf.stalk (genericPoint A.left))).charP_iff_charP p |>.mp ‹_›
  Derivation.isRestrictedLieSubmodule_span p
    (by rintro _ ⟨D, -, rfl⟩ _ ⟨E, -, rfl⟩; exact lie_eq_zero D.property E.property)
    (by rintro _ ⟨D, hD, rfl⟩; exact Submodule.subset_span ⟨pMap A p D, hn D hD, rfl⟩)

/-- **The degree of the constants.** `[k(A) : k(A)^n] = p ^ dim_k n` for a `k`-subspace `n` of
invariant derivations stable under the `p`-map. -/
theorem finrank_constants {n : Submodule k (invariant A)} (hn : ∀ D ∈ n, pMap A p D ∈ n) :
    finrank (constants A n) (A.left.presheaf.stalk (genericPoint A.left)) = p ^ finrank k n := by
  have := (algebraMap k (A.left.presheaf.stalk (genericPoint A.left))).charP_iff_charP p |>.mp ‹_›
  rw [constants_eq_constants_span, (isRestrictedLieSubmodule_span p hn).finrank_constants,
    finrank_span]

theorem finiteDimensional_constants {n : Submodule k (invariant A)}
    (hn : ∀ D ∈ n, pMap A p D ∈ n) :
    FiniteDimensional (constants A n) (A.left.presheaf.stalk (genericPoint A.left)) := by
  have := (algebraMap k (A.left.presheaf.stalk (genericPoint A.left))).charP_iff_charP p |>.mp ‹_›
  rw [constants_eq_constants_span]
  exact (isRestrictedLieSubmodule_span p hn).finiteDimensional_constants

/-- **The derivations vanishing on the constants.** `Der_{k(A)^n}(k(A)) = k(A)·n` for a
`k`-subspace `n` of invariant derivations stable under the `p`-map. -/
theorem derivations_constants {n : Submodule k (invariant A)} (hn : ∀ D ∈ n, pMap A p D ∈ n) :
    IntermediateField.derivations (constants A n) = span A n := by
  have := (algebraMap k (A.left.presheaf.stalk (genericPoint A.left))).charP_iff_charP p |>.mp ‹_›
  rw [constants_eq_constants_span, (isRestrictedLieSubmodule_span p hn).derivations_constants]

/-- An invariant derivation vanishes on `k(A)^n` if and only if it lies in `n`. -/
theorem val_mem_derivations_constants_iff {n : Submodule k (invariant A)}
    (hn : ∀ D ∈ n, pMap A p D ∈ n) {D : invariant A} :
    D.val ∈ IntermediateField.derivations (constants A n) ↔ D ∈ n := by
  rw [derivations_constants p hn, val_mem_span_iff]

/-- **`n ↦ k(A)^n` is an order embedding into the dual order** on the `k`-subspaces of invariant
derivations stable under the `p`-map. -/
theorem constants_le_constants_iff {n m : Submodule k (invariant A)}
    (hn : ∀ D ∈ n, pMap A p D ∈ n) : constants A n ≤ constants A m ↔ m ≤ n := by
  refine ⟨fun h D hD ↦ ?_, fun h x hx ↦ mem_constants.mpr fun D hD ↦ mem_constants.mp hx D (h hD)⟩
  rw [← val_mem_derivations_constants_iff p hn]
  exact fun x hx ↦ mem_constants.mp (h hx) D hD

theorem constants_injective {n m : Submodule k (invariant A)}
    (hn : ∀ D ∈ n, pMap A p D ∈ n) (hm : ∀ D ∈ m, pMap A p D ∈ m)
    (h : constants A n = constants A m) : n = m :=
  le_antisymm ((constants_le_constants_iff p hm).mp h.ge) ((constants_le_constants_iff p hn).mp h.le)

end constants

end InvariantDerivation

end AlgebraicGeometry
