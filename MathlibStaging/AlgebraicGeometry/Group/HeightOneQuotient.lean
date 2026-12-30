/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.Group.CartierKernel
public import MathlibStaging.FieldTheory.PurelyInseparable.Jacobson
public import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
public import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski
public import MathlibStaging.AlgebraicGeometry.Degree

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

section degree

variable {X Y : Scheme.{u}}

/-- An open immersion with nonempty source into an irreducible scheme is dominant. -/
lemma Scheme.Hom.isDominant_of_isOpenImmersion [IrreducibleSpace Y] [Nonempty X] (f : X ⟶ Y)
    [IsOpenImmersion f] : IsDominant f :=
  ⟨f.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩

/-- Open immersions of irreducible schemes induce isomorphisms of function fields. -/
lemma Scheme.Hom.isIso_functionFieldMap_of_isOpenImmersion [IrreducibleSpace X]
    [IrreducibleSpace Y] (f : X ⟶ Y) [IsOpenImmersion f] [IsDominant f] :
    IsIso f.functionFieldMap := by
  have : IsIso (Y.presheaf.stalkSpecializes
      (Inseparable.of_eq f.genericPoint_eq_of_isDominant).specializes) :=
    (Y.presheaf.stalkCongr (Inseparable.of_eq f.genericPoint_eq_of_isDominant).symm).isIso_hom
  rw [Scheme.Hom.functionFieldMap]
  infer_instance

/-- Open immersions of integral schemes have degree one. -/
lemma Scheme.Hom.degree_eq_one_of_isOpenImmersion [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y)
    [IsOpenImmersion f] [IsDominant f] : f.degree = 1 := by
  have := f.isIso_functionFieldMap_of_isOpenImmersion
  exact f.degree_eq_one_iff.mpr (ConcreteCategory.bijective_of_isIso _)

/-- The function field map of `Spec S ⟶ Spec R` extends the ring homomorphism `R ⟶ S`. -/
lemma functionFieldMap_SpecMap_algebraMap {R S : CommRingCat.{u}} [IsDomain R] [IsDomain S]
    (φ : R ⟶ S) [IsDominant (Spec.map φ)] (x : R) :
    (Spec.map φ).functionFieldMap (algebraMap R (Spec R).functionField x) =
      algebraMap S (Spec S).functionField (φ x) :=
  (congr_arg ((Spec.map φ).stalkMap (genericPoint (Spec S))).hom
    (StructureSheaf.toStalk_stalkSpecializes_apply _ x)).trans
    (stalkMap_toStalk_apply φ (genericPoint (Spec S)) x)

/-- The degree of `Spec S ⟶ Spec R` for an extension of domains `R ⟶ S` is the degree of the
extension of their fraction fields. -/
lemma degree_SpecMap {R S : CommRingCat.{u}} [IsDomain R] [IsDomain S] (φ : R ⟶ S)
    [IsDominant (Spec.map φ)] (K L : Type*) [Field K] [Field L] [Algebra R K] [Algebra S L]
    [IsFractionRing R K] [IsFractionRing S L] [Algebra K L]
    (h : ∀ x : R, algebraMap K L (algebraMap R K x) = algebraMap S L (φ x)) :
    (Spec.map φ).degree = Module.finrank K L := by
  let := (Spec.map φ).functionFieldMapAlgebra
  let e₀ : K ≃ₐ[R] (Spec R).functionField := IsLocalization.algEquiv (nonZeroDivisors R) K _
  let e : L ≃ₐ[S] (Spec S).functionField := IsLocalization.algEquiv (nonZeroDivisors S) L _
  refine (Algebra.finrank_eq_of_equiv_equiv e₀.toRingEquiv e.toRingEquiv
    (IsLocalization.ringHom_ext (nonZeroDivisors R) (RingHom.ext fun x ↦ ?_))).symm
  have h₁ : e₀.toRingEquiv (algebraMap R K x) = algebraMap R _ x := e₀.commutes x
  have h₂ : e.toRingEquiv (algebraMap S L (φ x)) = algebraMap S _ (φ x) := e.commutes _
  simp only [RingHom.comp_apply, RingHom.algebraMap_toAlgebra, h]
  exact ((congr_arg _ h₁).trans (functionFieldMap_SpecMap_algebraMap φ x)).trans h₂.symm

lemma Scheme.Hom.degree_congr [IsIntegral X] [IsIntegral Y] {f g : X ⟶ Y} (h : f = g)
    [IsDominant f] [IsDominant g] : f.degree = g.degree := by
  subst h
  rfl

end degree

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
      (A.left.presheaf.stalk (genericPoint A.left)) :=
    (invariant A).toSubmodule.subtype ∘ₗ n.subtype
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
  le_antisymm ((constants_le_constants_iff p hm).mp h.ge)
    ((constants_le_constants_iff p hn).mp h.le)

end constants

section quotient

open Scheme.AffineZariskiSite

variable (n : Submodule k (invariant A))

variable (A) in
/-- The `k`-algebra structure map `k → Γ(A, U)`. -/
noncomputable abbrev sectionsMap (U : A.left.Opens) : CommRingCat.of k ⟶ Γ(A.left, U) :=
  (Scheme.ΓSpecIso (.of k)).inv ≫ A.hom.appTop ≫ A.left.presheaf.map (homOfLE le_top).op

omit [IsAlgClosed k] in
lemma germ_sectionsMap {U : A.left.Opens} (h : genericPoint A.left ∈ U) (c : k) :
    A.left.presheaf.germ U _ h (sectionsMap A U c) =
      algebraMap k (A.left.presheaf.stalk (genericPoint A.left)) c := by
  rw [sectionsMap, CommRingCat.comp_apply, CommRingCat.comp_apply,
    TopCat.Presheaf.germ_res_apply, Over.stalkAlgebra, Scheme.Hom.stalkAlgebra_algebraMap]
  rfl

variable (A) in
/-- The sections of `A` over `U` whose germ at the generic point is a constant of `n`: the
sections of the height one quotient `A / n` over `U`. -/
def constantsSubring (U : A.left.Opens) : Subring Γ(A.left, U) where
  carrier := {f | ∀ h : genericPoint A.left ∈ U, A.left.presheaf.germ U _ h f ∈ constants A n}
  mul_mem' {f g} hf hg h := by rw [map_mul]; exact mul_mem (hf h) (hg h)
  one_mem' h := by rw [map_one]; exact one_mem _
  add_mem' {f g} hf hg h := by rw [map_add]; exact add_mem (hf h) (hg h)
  zero_mem' h := by rw [map_zero]; exact zero_mem _
  neg_mem' {f} hf h := by rw [map_neg]; exact neg_mem (hf h)

omit [IsAlgClosed k] in
lemma mem_constantsSubring {U : A.left.Opens} {f : Γ(A.left, U)} :
    f ∈ constantsSubring A n U ↔
      ∀ h : genericPoint A.left ∈ U, A.left.presheaf.germ U _ h f ∈ constants A n :=
  Iff.rfl

omit [IsAlgClosed k] in
lemma map_mem_constantsSubring {U V : A.left.Opens} (i : V ⟶ U) {f : Γ(A.left, U)}
    (hf : f ∈ constantsSubring A n U) : A.left.presheaf.map i.op f ∈ constantsSubring A n V :=
  fun h ↦ by rw [TopCat.Presheaf.germ_res_apply]; exact hf _

omit [IsAlgClosed k] in
lemma sectionsMap_mem_constantsSubring (U : A.left.Opens) (c : k) :
    sectionsMap A U c ∈ constantsSubring A n U :=
  fun h ↦ by rw [germ_sectionsMap h]; exact algebraMap_mem _ c

omit [IsAlgClosed k] in
/-- The inverse of a unit of `Γ(A, U)` with constant germ has constant germ. -/
lemma inv_mem_constantsSubring {U : A.left.Opens} {f : Γ(A.left, U)ˣ}
    (hf : f.val ∈ constantsSubring A n U) : f.inv ∈ constantsSubring A n U := fun h ↦ by
  have : A.left.presheaf.germ U _ h f.inv = (A.left.presheaf.germ U _ h f.val)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← map_mul, f.val_inv, map_one])
  rw [this]
  exact inv_mem (hf h)

variable (A) in
/-- The presheaf of sections of `A` with constant germs. -/
noncomputable def constantsPresheaf : A.left.Opensᵒᵖ ⥤ CommRingCat where
  obj U := .of (constantsSubring A n U.unop)
  map {U V} i := CommRingCat.ofHom ((A.left.presheaf.map i).hom.restrict _ _
    fun _ hf ↦ map_mem_constantsSubring n i.unop hf)
  map_id U := by
    ext f
    exact ConcreteCategory.congr_hom (A.left.presheaf.map_id U) f.val
  map_comp i j := by
    ext f
    exact ConcreteCategory.congr_hom (A.left.presheaf.map_comp i j) f.val

variable (A) in
/-- The inclusion of the sections with constant germs into the structure presheaf. -/
noncomputable def constantsPresheafι : constantsPresheaf A n ⟶ A.left.presheaf where
  app U := CommRingCat.ofHom (constantsSubring A n U.unop).subtype
  naturality _ _ _ := rfl

variable (p : ℕ) [Fact p.Prime] [CharP k p]

omit [GrpObj A] [IsAbelianVariety A] [IsAlgClosed k] [Fact p.Prime] in
lemma natCast_eq_zero (U : A.left.Opens) : (p : Γ(A.left, U)) = 0 := by
  rw [← map_natCast (sectionsMap A U).hom, CharP.cast_eq_zero, map_zero]

omit [IsAlgClosed k] [Fact p.Prime] in
lemma pow_mem_constantsSubring {U : A.left.Opens} (f : Γ(A.left, U)) :
    f ^ p ∈ constantsSubring A n U :=
  fun h ↦ by rw [map_pow]; exact pow_mem_constants p n _

variable (A) in
/-- The Frobenius `f ↦ f ^ p` from the structure presheaf of `A` to the sections with constant
germs. It makes the sheaf of constants a quasi-coherent algebra over `A`. -/
noncomputable def frobeniusConstants : A.left.presheaf ⟶ constantsPresheaf A n where
  app U := CommRingCat.ofHom ((frobeniusOfNatCastEqZero _ p (natCast_eq_zero p U.unop)).codRestrict
    _ (pow_mem_constantsSubring n p))
  naturality _ _ i := by
    ext f
    apply Subtype.ext
    exact (map_pow (A.left.presheaf.map i).hom f p).symm

omit [IsAlgClosed k] [Fact p.Prime] [CharP k p] in
variable (A) in
/-- The germ at the generic point, from the sections with constant germs over `U` to the
constants of `n`. -/
noncomputable def constantsGerm {U : A.left.Opens} (h : genericPoint A.left ∈ U) :
    constantsSubring A n U →+* constants A n :=
  ((A.left.presheaf.germ U _ h).hom.comp (constantsSubring A n U).subtype).codRestrict _
    fun f ↦ f.property h

omit [IsAlgClosed k] [Fact p.Prime] [CharP k p] in
@[simp]
lemma constantsGerm_apply {U : A.left.Opens} (h : genericPoint A.left ∈ U)
    (f : constantsSubring A n U) :
    (constantsGerm A n h f).val = A.left.presheaf.germ U _ h f.val :=
  rfl

omit [IsAlgClosed k] in
include p in
/-- **The function field of the height one quotient.** Over a nonempty affine open `U` of `A`,
the constants `k(A)^n` are the field of fractions of the sections with constant germs. -/
theorem isFractionRing_constantsSubring {U : A.left.Opens} (hU : IsAffineOpen U)
    (h : genericPoint A.left ∈ U) :
    letI := (constantsGerm A n h).toAlgebra
    IsFractionRing (constantsSubring A n U) (constants A n) := by
  let := (constantsGerm A n h).toAlgebra
  have : Nonempty U := ⟨⟨_, h⟩⟩
  have hfr := functionField_isFractionRing_of_isAffineOpen A.left U hU
  have hgerm := germ_injective_of_isIntegral A.left _ h
  have hinj : Function.Injective (constantsGerm A n h) := fun a b hab ↦
    Subtype.ext (hgerm (congr_arg Subtype.val hab))
  refine (isLocalization_iff _ _).mpr ⟨fun y ↦ ?_, fun z ↦ ?_, fun {a b} hab ↦ ⟨1, by
    rw [hinj hab]⟩⟩
  · exact IsUnit.mk0 _ fun h0 ↦ nonZeroDivisors.coe_ne_zero y (hinj (h0.trans (map_zero _).symm))
  · obtain ⟨a, b, hb, he⟩ := IsFractionRing.div_surjective (A := Γ(A.left, U)) z.val
    have hb0 : A.left.presheaf.germ U _ h b ≠ 0 := fun h0 ↦
      nonZeroDivisors.coe_ne_zero ⟨b, hb⟩ (hgerm (h0.trans (map_zero _).symm))
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel (Fact.out : p.Prime).pos).symm⟩
    have he' : A.left.presheaf.germ U _ h (a * b ^ q) =
        z.val * A.left.presheaf.germ U _ h b ^ p := by
      have halg (x : Γ(A.left, U)) :
          algebraMap Γ(A.left, U) _ x = A.left.presheaf.germ U _ h x := rfl
      rw [← he, halg, halg, map_mul, map_pow, hq]
      field_simp
      ring
    refine ⟨⟨⟨a * b ^ q, (mem_constantsSubring n).mpr fun _ ↦
      he' ▸ mul_mem z.property (pow_mem_constants p n _)⟩,
      ⟨⟨b ^ p, pow_mem_constantsSubring n p b⟩, mem_nonZeroDivisors_of_ne_zero fun h0 ↦
        hb0 (pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.mp
          ((map_pow _ b p).symm.trans ((congr_arg (A.left.presheaf.germ U _ h ·)
            (congr_arg Subtype.val h0)).trans (map_zero _))))⟩⟩, Subtype.ext ?_⟩
    simp only [MulMemClass.coe_mul, RingHom.algebraMap_toAlgebra, constantsGerm_apply, he',
      map_pow]

omit [IsAlgClosed k] in
@[simp]
lemma frobeniusConstants_app_val (U : A.left.Opensᵒᵖ) (f : Γ(A.left, U.unop)) :
    ((frobeniusConstants A n p).app U f).val = f ^ p :=
  rfl

omit [IsAlgClosed k] [Fact p.Prime] [CharP k p] in
@[simp]
lemma constantsPresheaf_map_val {U V : A.left.Opensᵒᵖ} (i : U ⟶ V)
    (f : (constantsPresheaf A n).obj U) :
    ((constantsPresheaf A n).map i f).val = A.left.presheaf.map i f.val :=
  rfl

omit [IsAlgClosed k] [Fact p.Prime] [CharP k p] in
@[simp]
lemma constantsPresheaf_mul_val {U : A.left.Opensᵒᵖ} (f g : (constantsPresheaf A n).obj U) :
    (f * g).val = f.val * g.val :=
  rfl

omit [IsAlgClosed k] [Fact p.Prime] [CharP k p] in
@[simp]
lemma constantsPresheaf_pow_val {U : A.left.Opensᵒᵖ} (f : (constantsPresheaf A n).obj U)
    (m : ℕ) : (f ^ m).val = f.val ^ m :=
  rfl

omit [IsAlgClosed k] in
/-- **The constants form a quasi-coherent algebra.** For an affine open `U` and `r ∈ Γ(A, U)`,
the sections with constant germs over `D(r)` are the localization of those over `U` away from
`r ^ p`. -/
lemma isLocalizationAway_constantsSubring {U : A.left.Opens} (hU : IsAffineOpen U)
    (r : Γ(A.left, U)) :
    letI := ((constantsPresheaf A n).map (homOfLE (A.left.basicOpen_le r)).op).hom.toAlgebra
    IsLocalization.Away ((frobeniusConstants A n p).app (.op U) r)
      ((constantsPresheaf A n).obj (.op (A.left.basicOpen r))) := by
  let := ((constantsPresheaf A n).map (homOfLE (A.left.basicOpen_le r)).op).hom.toAlgebra
  have hloc := hU.isLocalization_basicOpen r
  have hp := (Fact.out : p.Prime)
  let res := (A.left.presheaf.map (homOfLE (A.left.basicOpen_le r)).op).hom
  have halg (x : Γ(A.left, U)) :
      algebraMap Γ(A.left, U) Γ(A.left, A.left.basicOpen r) x = res x := rfl
  have halg' (x : (constantsPresheaf A n).obj (.op U)) :
      (algebraMap _ ((constantsPresheaf A n).obj (.op (A.left.basicOpen r))) x).val =
        res x.val :=
    rfl
  have hgerm (h : genericPoint A.left ∈ A.left.basicOpen r) (x : Γ(A.left, U)) :
      A.left.presheaf.germ _ _ h (res x) =
        A.left.presheaf.germ U _ (A.left.basicOpen_le r h) x :=
    TopCat.Presheaf.germ_res_apply _ _ _ _ _
  refine (isLocalization_iff _ _).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨_, m, rfl⟩
    obtain ⟨u, hu⟩ := IsLocalization.map_units Γ(A.left, A.left.basicOpen r)
      (⟨r ^ (p * m), p * m, rfl⟩ : Submonoid.powers r)
    have hval : u.val ∈ constantsSubring A n (A.left.basicOpen r) := by
      rw [hu, halg]
      exact map_mem_constantsSubring n _ (by
        simpa only [pow_mul'] using pow_mem_constantsSubring n p (r ^ m))
    refine ⟨⟨⟨u.val, hval⟩, ⟨u.inv, inv_mem_constantsSubring n hval⟩, Subtype.ext u.val_inv,
      Subtype.ext u.inv_val⟩, Subtype.ext ?_⟩
    simp only [halg', frobeniusConstants_app_val, constantsPresheaf_pow_val] at hu ⊢
    rw [hu, halg, pow_mul]
  · intro z
    obtain ⟨⟨y, _, m, rfl⟩, hy⟩ := IsLocalization.surj (Submonoid.powers r) z.val
    have h2 : 2 * (m + 1) ≤ p * (m + 1) := Nat.mul_le_mul_right _ hp.two_le
    have hm : m + (p * (m + 1) - m) = p * (m + 1) := by omega
    have he : p * (m + 1) - m ≠ 0 := by omega
    refine ⟨⟨⟨y * r ^ (p * (m + 1) - m), fun h ↦ ?_⟩,
      ⟨(frobeniusConstants A n p).app (.op U) r ^ (m + 1), m + 1, rfl⟩⟩, Subtype.ext ?_⟩
    · rw [map_mul, map_pow]
      by_cases hη : genericPoint A.left ∈ A.left.basicOpen r
      · have := congr_arg (A.left.presheaf.germ _ _ hη) hy
        rw [halg, halg, map_mul, hgerm, hgerm, map_pow] at this
        rw [← this, _root_.mul_assoc, ← pow_add, hm, pow_mul']
        exact mul_mem (z.property hη) (pow_mem_constants p n _)
      · have h0 : A.left.presheaf.germ U _ h r = 0 := by
          by_contra h0
          exact hη ((A.left.mem_basicOpen r _ h).mpr (Ne.isUnit h0))
        rw [h0, zero_pow he, mul_zero]
        exact zero_mem _
    · simp only [constantsPresheaf_mul_val, halg', constantsPresheaf_pow_val,
        frobeniusConstants_app_val]
      refine Eq.trans ?_ (halg' _).symm
      simp only [halg] at hy
      rw [show (r ^ p) ^ (m + 1) = r ^ m * r ^ (p * (m + 1) - m) by
          rw [← pow_mul, ← pow_add, hm], map_mul, ← _root_.mul_assoc]
      exact (congr_arg (· * res (r ^ _)) hy).trans (map_mul res _ _).symm
  · intro a b h
    obtain ⟨⟨_, m, rfl⟩, hc⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers r)
      (S := Γ(A.left, A.left.basicOpen r)) (x := a.val) (y := b.val) (by
        rw [halg, halg, ← halg' a, ← halg' b, h])
    refine ⟨⟨(frobeniusConstants A n p).app (.op U) r ^ m, m, rfl⟩, Subtype.ext ?_⟩
    have : (r ^ p) ^ m = r ^ (p * m - m) * r ^ m := by
      rw [← pow_mul, ← pow_add, Nat.sub_add_cancel (Nat.le_mul_of_pos_left m hp.pos)]
    simp only [constantsPresheaf_mul_val, constantsPresheaf_pow_val, frobeniusConstants_app_val]
    rw [this, _root_.mul_assoc, _root_.mul_assoc]
    exact congr_arg _ hc

omit [IsAlgClosed k] in
lemma coequifibered_frobeniusConstants :
    ((toOpensFunctor A.left).op.whiskerLeft
      (frobeniusConstants A n p)).Coequifibered :=
  Scheme.AffineZariskiSite.coequifibered_iff_forall_isLocalizationAway.mpr fun U r ↦
    isLocalizationAway_constantsSubring n p U.property r

/-- The relative gluing data of the spectra of the rings of constants over the affine opens of
`A`. -/
noncomputable def quotientGlueData :=
  Scheme.AffineZariskiSite.relativeGluingData (coequifibered_frobeniusConstants n p)

instance : ((quotientGlueData n p).functor ⋙ Scheme.forget).IsLocallyDirected :=
  Scheme.Cover.RelativeGluingData.instIsLocallyDirectedI₀CompFunctorForgetOfIsThin ..

/-- **The height one quotient `A / n`**, as a scheme: glued from the spectra of the rings of
sections of `A` with constant germs over the affine opens of `A`. -/
noncomputable def quotientScheme : Scheme.{u} :=
  (quotientGlueData n p).glued

/-- The quotient morphism `A ⟶ A / n`, glued from the morphisms `Spec Γ(A, U) ⟶ Spec Γ(A, U)^n`
given by the inclusions of the constants. -/
noncomputable def toQuotientScheme : A.left ⟶ quotientScheme n p :=
  (Scheme.AffineZariskiSite.isColimitCocone A.left).desc
    (Cocone.mk (quotientScheme n p)
      { app U := Spec.map ((constantsPresheafι A n).app (.op ((toOpensFunctor A.left).obj U))) ≫
          colimit.ι (quotientGlueData n p).functor U
        naturality U V i := by
          have key : (toOpensFunctor A.left ⋙ A.left.presheaf.rightOp ⋙
                Scheme.Spec).map i ≫
                Spec.map ((constantsPresheafι A n).app (.op ((toOpensFunctor A.left).obj V))) =
              Spec.map ((constantsPresheafι A n).app (.op ((toOpensFunctor A.left).obj U))) ≫
                (quotientGlueData n p).functor.map i := by
            exact (Spec.map_comp _ _).symm.trans ((congr_arg Spec.map
              ((constantsPresheafι A n).naturality
                ((toOpensFunctor A.left).map i).op).symm).trans
              (Spec.map_comp _ _))
          refine ((reassoc_of% key) _).trans ?_
          exact (congr_arg
            (Spec.map ((constantsPresheafι A n).app (.op ((toOpensFunctor A.left).obj U))) ≫ ·)
            (colimit.w (quotientGlueData n p).functor i)).trans (Category.comp_id _).symm })

omit [IsAlgClosed k] in
/-- The `k`-algebra structure map `k → Γ(A, U)^n` of the constants. -/
noncomputable def constantsSectionsMap (U : A.left.Opens) :
    CommRingCat.of k ⟶ (constantsPresheaf A n).obj (.op U) :=
  CommRingCat.ofHom ((sectionsMap A U).hom.codRestrict _ (sectionsMap_mem_constantsSubring n U))

omit [IsAlgClosed k] in
@[reassoc (attr := simp)]
lemma constantsSectionsMap_ι (U : A.left.Opens) :
    constantsSectionsMap n U ≫ (constantsPresheafι A n).app (.op U) = sectionsMap A U :=
  rfl

omit [IsAlgClosed k] in
@[reassoc (attr := simp)]
lemma constantsSectionsMap_map {U V : A.left.Opens} (i : V ⟶ U) :
    constantsSectionsMap n U ≫ (constantsPresheaf A n).map i.op = constantsSectionsMap n V := by
  ext c
  apply Subtype.ext
  exact (ConcreteCategory.congr_hom (A.left.presheaf.map_comp (homOfLE le_top).op i.op) _).symm

omit [IsAlgClosed k] in
@[reassoc]
lemma ι_toQuotientScheme (U : A.left.AffineZariskiSite) :
    (cocone A.left).ι.app U ≫ toQuotientScheme n p =
      Spec.map ((constantsPresheafι A n).app (.op ((toOpensFunctor A.left).obj U))) ≫
        colimit.ι (quotientGlueData n p).functor U :=
  (isColimitCocone A.left).fac _ U

omit [GrpObj A] [IsAbelianVariety A] [IsAlgClosed k] in
lemma SpecMap_sectionsMap {U : A.left.Opens} (hU : IsAffineOpen U) :
    Spec.map (sectionsMap A U) = hU.fromSpec ≫ A.hom := by
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec A.hom (isAffineOpen_top _) hU le_top,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  rfl

/-- The structure morphism `A / n ⟶ Spec k`. -/
noncomputable def quotientHom : quotientScheme n p ⟶ Spec (.of k) :=
  colimit.desc _ (Cocone.mk _
    { app U := Spec.map (constantsSectionsMap n ((toOpensFunctor A.left).obj U))
      naturality _ _ i := (Spec.map_comp _ _).symm.trans ((congr_arg Spec.map
        (constantsSectionsMap_map n ((toOpensFunctor A.left).map i))).trans
        (Category.comp_id _).symm) })

omit [IsAlgClosed k] in
@[reassoc]
lemma ι_quotientHom (U : A.left.AffineZariskiSite) :
    colimit.ι (quotientGlueData n p).functor U ≫ quotientHom n p =
      Spec.map (constantsSectionsMap n ((toOpensFunctor A.left).obj U)) :=
  colimit.ι_desc _ _

variable (A) in
/-- **The height one quotient `A / n`** of `A` by a `k`-subspace `n` of invariant derivations,
as a scheme over `k`. -/
noncomputable def quotient : Over (Spec (.of k)) :=
  Over.mk (quotientHom n p)

/-- **The height one quotient morphism** `A ⟶ A / n`. -/
noncomputable def toQuotient : A ⟶ quotient A n p :=
  Over.homMk (toQuotientScheme n p) (by
    refine (Scheme.AffineZariskiSite.isColimitCocone A.left).hom_ext fun U ↦ ?_
    calc (cocone A.left).ι.app U ≫ toQuotientScheme n p ≫ quotientHom n p
        = Spec.map ((constantsPresheafι A n).app (.op ((toOpensFunctor A.left).obj U))) ≫
            colimit.ι (quotientGlueData n p).functor U ≫ quotientHom n p :=
          ι_toQuotientScheme_assoc n p U _
      _ = Spec.map (sectionsMap A ((toOpensFunctor A.left).obj U)) :=
          (congr_arg _ (ι_quotientHom n p U)).trans ((Spec.map_comp _ _).symm.trans
            (congr_arg Spec.map (constantsSectionsMap_ι n _)))
      _ = (cocone A.left).ι.app U ≫ A.hom := SpecMap_sectionsMap U.property)

omit [IsAlgClosed k] in
@[reassoc]
lemma ι_quotientToBase (U : A.left.AffineZariskiSite) :
    colimit.ι (quotientGlueData n p).functor U ≫ (quotientGlueData n p).toBase =
      Spec.map ((frobeniusConstants A n p).app (.op ((toOpensFunctor A.left).obj U))) ≫
        U.property.fromSpec :=
  ((quotientGlueData n p).ι_toBase U).trans (Category.assoc _ _ _)

omit [GrpObj A] [IsAbelianVariety A] [IsAlgClosed k] in
/-- The Frobenius `x ↦ x ^ p` of `R` induces the identity on the points of `Spec R`. -/
lemma SpecMap_frobeniusOfNatCastEqZero_apply (R : CommRingCat.{u}) (h : (p : R) = 0)
    (x : Spec R) : Spec.map (CommRingCat.ofHom (frobeniusOfNatCastEqZero R p h)) x = x := by
  exact PrimeSpectrum.ext (Ideal.ext fun r ↦ x.isPrime.pow_mem_iff_mem p (Fact.out : p.Prime).pos)

omit [IsAlgClosed k] in
/-- The quotient morphism `A ⟶ A / n` followed by the structure morphism `A / n ⟶ A` of the
relative gluing (the Frobenius on sections) is the identity on points. -/
lemma toBase_toQuotientScheme_apply (x : A.left) :
    (quotientGlueData n p).toBase (toQuotientScheme n p x) = x := by
  obtain ⟨U, hU, hx⟩ : ∃ U : A.left.Opens, IsAffineOpen U ∧ x ∈ U := by
    obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ :=
      A.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact ⟨U, hU, hx⟩
  let V : A.left.AffineZariskiSite := ⟨U, hU⟩
  have key : hU.fromSpec ≫ toQuotientScheme n p ≫ (quotientGlueData n p).toBase =
      Spec.map (CommRingCat.ofHom (frobeniusOfNatCastEqZero _ p (natCast_eq_zero p U))) ≫
        hU.fromSpec :=
    (ι_toQuotientScheme_assoc n p V _).trans <|
      (congr_arg (Spec.map ((constantsPresheafι A n).app (.op ((toOpensFunctor A.left).obj V))) ≫ ·)
        (ι_quotientToBase n p V)).trans <| (Spec.map_comp_assoc _ _ _).symm.trans rfl
  obtain ⟨y, rfl⟩ : x ∈ Set.range hU.fromSpec := hU.range_fromSpec ▸ hx
  exact (congr_arg (fun f ↦ f y) key).trans
    (congr_arg hU.fromSpec (SpecMap_frobeniusOfNatCastEqZero_apply p _ _ y))

omit [IsAlgClosed k] in
/-- **The quotient morphism `A ⟶ A / n` is injective** on points. -/
lemma toQuotientScheme_injective : Function.Injective (toQuotientScheme n p) := fun x y h ↦ by
  rw [← toBase_toQuotientScheme_apply n p x, h, toBase_toQuotientScheme_apply]

omit [IsAlgClosed k] in
/-- `Γ(A, U)` is integral over the sections with constant germs: `f` is a root of
`X ^ p - f ^ p`. -/
instance (U : A.left.Opens) : Algebra.IsIntegral (constantsSubring A n U) Γ(A.left, U) :=
  ⟨fun f ↦ ⟨Polynomial.X ^ p - Polynomial.C ⟨f ^ p, pow_mem_constantsSubring n p f⟩,
    Polynomial.monic_X_pow_sub_C _ (Fact.out : p.Prime).ne_zero, by simp; exact sub_self _⟩⟩

omit [IsAlgClosed k] in
/-- **The quotient morphism `A ⟶ A / n` is surjective** on points, since `Γ(A, U)` is integral
over the sections with constant germs. -/
lemma toQuotientScheme_surjective : Function.Surjective (toQuotientScheme n p) := by
  intro y
  obtain ⟨V, z, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective
    (quotientGlueData n p).functor y
  let P : Ideal (constantsSubring A n ((toOpensFunctor A.left).obj V)) := z.asIdeal
  have : P.IsPrime := z.isPrime
  obtain ⟨Q, -, hQ, hQz⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (S := Γ(A.left, (toOpensFunctor A.left).obj V)) P ⊥
    (Ideal.comap_bot_le_of_injective _ Subtype.val_injective)
  have h : Spec.map ((constantsPresheafι A n).app (.op ((toOpensFunctor A.left).obj V)))
      ⟨Q, hQ⟩ = z := PrimeSpectrum.ext hQz
  exact ⟨V.property.fromSpec ⟨Q, hQ⟩, (congr_arg (fun f ↦ f ⟨Q, hQ⟩)
    (ι_toQuotientScheme n p V)).trans (congr_arg (colimit.ι (quotientGlueData n p).functor V) h)⟩

omit [IsAlgClosed k] in
instance : IrreducibleSpace (quotientScheme n p) :=
  (toQuotientScheme_surjective n p).irreducibleSpace (toQuotientScheme n p).continuous

omit [IsAlgClosed k] in
instance : IsReduced (quotientScheme n p) := by
  refine @IsReduced.of_openCover _ (quotientGlueData n p).cover fun i ↦ ?_
  have : _root_.IsReduced
      (constantsSubring A n (Opposite.unop ((toOpensFunctor A.left).op.obj (Opposite.op i)))) :=
    isReduced_of_injective (constantsSubring A n _).subtype Subtype.val_injective
  exact inferInstanceAs (IsReduced (Spec (.of (constantsSubring A n _))))

omit [IsAlgClosed k] in
instance : IsIntegral (quotientScheme n p) :=
  isIntegral_of_irreducibleSpace_of_isReduced _

omit [IsAlgClosed k] in
instance : Surjective (toQuotientScheme n p) :=
  ⟨toQuotientScheme_surjective n p⟩

/-- **The degree of the height one quotient.** The quotient morphism `A ⟶ A / n` by a
`k`-subspace `n` of invariant derivations stable under the `p`-map has degree `p ^ dim_k n`. -/
theorem degree_toQuotientScheme (hn : ∀ D ∈ n, pMap A p D ∈ n) :
    (toQuotientScheme n p).degree = p ^ finrank k n := by
  obtain ⟨U, hU, hη⟩ : ∃ U : A.left.Opens, IsAffineOpen U ∧ genericPoint A.left ∈ U := by
    obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ := A.left.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (genericPoint A.left)) isOpen_univ
    exact ⟨U, hU, hx⟩
  let V : A.left.AffineZariskiSite := ⟨U, hU⟩
  have : Nonempty U := ⟨⟨_, hη⟩⟩
  have : IsDomain ((constantsPresheaf A n).obj (.op U)) :=
    inferInstanceAs (IsDomain (constantsSubring A n U))
  let incl := (constantsPresheafι A n).app (.op U)
  let j : Spec ((constantsPresheaf A n).obj (.op U)) ⟶ quotientScheme n p :=
    colimit.ι (quotientGlueData n p).functor V
  have hcomp : hU.fromSpec ≫ toQuotientScheme n p = Spec.map incl ≫ j := ι_toQuotientScheme n p V
  have : IsOpenImmersion j := (quotientGlueData n p).cover.map_prop V
  have : IsDominant hU.fromSpec := Scheme.Hom.isDominant_of_isOpenImmersion _
  have : IsDominant j := Scheme.Hom.isDominant_of_isOpenImmersion _
  have : IsDominant (Spec.map incl) := by
    have : IsDominant (Spec.map incl ≫ j) := hcomp ▸ inferInstance
    exact IsDominant.of_comp_of_isOpenImmersion _ j
  have h₁ := Scheme.Hom.degree_comp hU.fromSpec (toQuotientScheme n p)
  have h₂ := Scheme.Hom.degree_comp (Spec.map incl) j
  rw [Scheme.Hom.degree_eq_one_of_isOpenImmersion hU.fromSpec, _root_.mul_one] at h₁
  rw [Scheme.Hom.degree_eq_one_of_isOpenImmersion j, _root_.one_mul] at h₂
  let _ : Algebra ((constantsPresheaf A n).obj (.op U)) (constants A n) :=
    (constantsGerm A n hη).toAlgebra
  have : IsFractionRing ((constantsPresheaf A n).obj (.op U)) (constants A n) :=
    isFractionRing_constantsSubring n p hU hη
  have := functionField_isFractionRing_of_isAffineOpen A.left U hU
  rw [← h₁, Scheme.Hom.degree_congr hcomp, h₂, degree_SpecMap _ (constants A n)
    (A.left.presheaf.stalk (genericPoint A.left)) fun _ ↦ rfl]
  exact finrank_constants p hn

end quotient

end InvariantDerivation

end AlgebraicGeometry
