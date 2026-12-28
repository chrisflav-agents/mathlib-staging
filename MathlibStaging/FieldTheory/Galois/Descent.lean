/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.RingTheory.Flat.FaithfullyFlat.EffectiveDescent
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Galois descent of vector spaces and algebras

Let `G` be a finite group acting on a field `L` with fixed field `K`, i.e. `IsGaloisGroup G K L`
(for example `G = Gal(L/K)` for a finite Galois extension `L/K`). A *semilinear action* of `G`
on an `L`-vector space `V` is a distributive action of `G` on `V` with
`g • (x • v) = (g • x) • (g • v)` (`SMulDistribClass G L V`). Its invariants
`FixedPoints.submodule K V G` form a `K`-subspace of `V`.

## Main results

* `IsGaloisGroup.tensorProductEquivPi`: `L ⊗[K] L ≃ₐ[L] (G → L)`, `x ⊗ y ↦ (x * g • y)_g`.
* `IsGaloisGroup.isBaseChange_fixedPoints` (**Speiser's lemma**, Galois descent of vector
  spaces): `V` is the base change of its invariants, `L ⊗[K] V^G ≃ₗ[L] V`
  (`IsGaloisGroup.fixedPointsEquiv`). No finiteness assumption on `V` is needed.
* `IsGaloisGroup.equivariantEquiv`: `G`-equivariant `L`-linear maps `V → V'` are in bijection
  with `K`-linear maps `V^G → V'^G`.
* `IsGaloisGroup.fixedPointsBaseChangeEquiv`: a `K`-vector space `N` is the space of invariants of
  `L ⊗[K] N`, for `G` acting on the left factor (`IsGaloisGroup.fixedPoints_baseChange`).
  Together with the two previous items, `N ↦ L ⊗[K] N` and `V ↦ V^G` are inverse equivalences
  between `K`-vector spaces and `L`-vector spaces with a semilinear `G`-action, stated unbundled.
* `IsGaloisGroup.fixedPointsAlgEquiv`, `IsGaloisGroup.isPushout_fixedPoints`: the same for
  `L`-algebras with an action of `G` by semilinear ring automorphisms: `L ⊗[K] A^G ≃ₐ[L] A`.
* `IsGaloisGroup.descentDatum`, `IsGaloisGroup.descent_descentDatum`: a semilinear action gives
  a descent datum in comodule form (`Module.DescentDatum`) whose descended module is `V^G`; and
  `IsGaloisGroup.algebraDescentDatum` for algebras, so that the results of
  `MathlibStaging.RingTheory.Flat.FaithfullyFlat.EffectiveDescent` (and the affine schemes they
  give) apply to semilinear actions. The converse, that every descent datum along `K → L` comes
  from a semilinear action, is not formalised here.

The key input is an element of `L ⊗[K] L` mapping to `(δ_{g,1})_g`, which exists by Dedekind's
independence of characters (`linearIndependent_monoidHom`). Writing it as `∑ i, a i ⊗ b i`, the
inverse of `L ⊗[K] V^G → V` is `v ↦ ∑ i, a i ⊗ ∑ g, g • (b i • v)`. This part of the argument
works for any finite group `G` acting on a commutative ring `S` with fixed ring `R` such that
`S ⊗[R] S → (G → S)` is surjective (`FixedPoints.isBaseChange_of_surjective`), as for Galois
extensions of commutative rings in the sense of Chase, Harrison and Rosenberg.

## References

* [Stacks: Galois descent for vector spaces, Lemma 0CDR](https://stacks.math.columbia.edu/tag/0CDR)
* S. U. Chase, D. K. Harrison, A. Rosenberg, *Galois theory and Galois cohomology of commutative
  rings*, Mem. Amer. Math. Soc. 52 (1965)
-/

@[expose] public section

open TensorProduct

/-- An action by multiplicative maps on a monoid is semilinear for the action of the monoid on
itself: `g • (x * y) = g • x * g • y`. -/
instance MulDistribMulAction.smulDistribClass (G M : Type*) [Monoid G] [Monoid M]
    [MulDistribMulAction G M] : SMulDistribClass G M M :=
  ⟨smul_mul'⟩

section FixedPoints

variable (R M G : Type*) [Semiring R] [AddCommMonoid M] [Module R M] [Monoid G]
  [DistribMulAction G M] [SMulCommClass G R M]

/-- The fixed points of a distributive action commuting with an `R`-module structure, as an
`R`-submodule. -/
def FixedPoints.submodule : Submodule R M where
  __ := FixedPoints.addSubmonoid G M
  smul_mem' r m hm g := by
    rw [smul_comm]
    exact congrArg (r • ·) (hm g)

variable {R M G} in
@[simp]
lemma FixedPoints.mem_submodule {m : M} : m ∈ FixedPoints.submodule R M G ↔ ∀ g : G, g • m = m :=
  Iff.rfl

@[simp]
lemma FixedPoints.toAddSubmonoid_submodule :
    (FixedPoints.submodule R M G).toAddSubmonoid = FixedPoints.addSubmonoid G M :=
  rfl

variable {R M G} in
lemma FixedPoints.smul_mem_submodule {m : M} (hm : m ∈ FixedPoints.submodule R M G) (g : G) :
    g • m = m :=
  hm g

variable {M} in
/-- `∑ g, g • m` is fixed by `G`. -/
lemma FixedPoints.smul_sum_smul {G : Type*} [Group G] [Fintype G] [DistribMulAction G M] (h : G)
    (m : M) : h • ∑ g : G, g • m = ∑ g : G, g • m := by
  rw [Finset.smul_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g ↦ (mul_smul h g m).symm

/-- The `R`-linear map `m ↦ ∑ g, g • m` into the fixed points. -/
def FixedPoints.sumSMul {G : Type*} [Group G] [Fintype G] [DistribMulAction G M]
    [SMulCommClass G R M] : M →ₗ[R] FixedPoints.submodule R M G where
  toFun m := ⟨∑ g : G, g • m, fun h ↦ FixedPoints.smul_sum_smul h m⟩
  map_add' m n := by ext; simp [Finset.sum_add_distrib]
  map_smul' r m := by ext; simp [Finset.smul_sum, smul_comm _ r]

@[simp]
lemma FixedPoints.coe_sumSMul_apply {G : Type*} [Group G] [Fintype G] [DistribMulAction G M]
    [SMulCommClass G R M] (m : M) :
    (FixedPoints.sumSMul R M (G := G) m : M) = ∑ g : G, g • m :=
  rfl

variable {R M} in
/-- The `R`-linear map between fixed points induced by an equivariant `R`-linear map. -/
def FixedPoints.submoduleMap {M' : Type*} [AddCommMonoid M'] [Module R M'] [DistribMulAction G M']
    [SMulCommClass G R M'] (f : M →ₗ[R] M') (hf : ∀ (g : G) m, f (g • m) = g • f m) :
    FixedPoints.submodule R M G →ₗ[R] FixedPoints.submodule R M' G :=
  (f.domRestrict _).codRestrict _ fun m g ↦ by
    simp [← hf, FixedPoints.smul_mem_submodule m.property]

variable {R M G} in
@[simp]
lemma FixedPoints.coe_submoduleMap_apply {M' : Type*} [AddCommMonoid M'] [Module R M']
    [DistribMulAction G M'] [SMulCommClass G R M'] (f : M →ₗ[R] M')
    (hf : ∀ (g : G) m, f (g • m) = g • f m) (m : FixedPoints.submodule R M G) :
    (FixedPoints.submoduleMap G f hf m : M') = f m :=
  rfl

end FixedPoints

lemma FixedPoints.toSubmodule_subalgebra (R A G : Type*) [CommSemiring R] [Semiring A]
    [Algebra R A] [Monoid G] [MulSemiringAction G A] [SMulCommClass G R A] :
    Subalgebra.toSubmodule (FixedPoints.subalgebra R A G) = FixedPoints.submodule R A G :=
  rfl

namespace MulSemiringAction

variable (R S G : Type*) [CommRing R] [CommRing S] [Algebra R S] [Group G]
  [MulSemiringAction G S] [SMulCommClass G R S]

/-- The `S`-algebra homomorphism `S ⊗[R] S →ₐ[S] (G → S)`, `x ⊗ y ↦ (x * g • y)_g`. For a
finite Galois extension of fields with Galois group `G` it is an isomorphism, see
`IsGaloisGroup.tensorProductEquivPi`. -/
noncomputable def tensorProductPi : S ⊗[R] S →ₐ[S] (G → S) :=
  Algebra.TensorProduct.lift (Algebra.ofId S (G → S))
    (AlgHom.pi fun g ↦ MulSemiringAction.toAlgHom R S g) fun _ _ ↦ Commute.all _ _

variable {R S G}

@[simp]
lemma tensorProductPi_tmul (x y : S) (g : G) : tensorProductPi R S G (x ⊗ₜ y) g = x * g • y := by
  simp [tensorProductPi, Algebra.TensorProduct.lift_tmul]

end MulSemiringAction

namespace FixedPoints

variable {R S V : Type*} (G : Type*) [CommRing R] [CommRing S] [Algebra R S] [Group G]
  [Finite G] [MulSemiringAction G S] [SMulCommClass G R S] [Algebra.IsInvariant R S G]
  [AddCommGroup V] [Module R V] [Module S V] [IsScalarTower R S V] [DistribMulAction G V]
  [SMulDistribClass G S V] [SMulCommClass G R V]

/-- **Galois descent of modules.** Let a finite group `G` act on a commutative ring `S` with
fixed ring `R`, such that `S ⊗[R] S → (G → S)` is surjective (e.g. a finite Galois extension of
fields). Then every `S`-module `V` with a semilinear `G`-action is the base change of its
invariants. -/
theorem isBaseChange_of_surjective
    (h : Function.Surjective (MulSemiringAction.tensorProductPi R S G)) :
    IsBaseChange S (FixedPoints.submodule R V G).subtype := by
  classical
  have := Fintype.ofFinite G
  let W := FixedPoints.submodule R V G
  obtain ⟨t, ht⟩ := h (Pi.single 1 1)
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset t
  have hab (g : G) : ∑ p ∈ s, p.1 * g • p.2 = if g = 1 then 1 else 0 := by
    have := congrFun ht g
    simp only [map_sum, Finset.sum_apply, MulSemiringAction.tensorProductPi_tmul] at this
    rw [this, Pi.single_apply]
  -- the elements `∑ g, g • c` of `S` are in `R`
  have hr (c : S) : ∃ r : R, algebraMap R S r = ∑ g : G, g • c :=
    Algebra.IsInvariant.isInvariant _ fun h ↦ FixedPoints.smul_sum_smul h c
  choose r hr using hr
  let u : S ⊗[R] W →ₗ[S] V := W.subtype.liftBaseChange S
  let ψ : V →ₗ[R] S ⊗[R] W := ∑ p ∈ s, (TensorProduct.mk R S W p.1) ∘ₗ FixedPoints.sumSMul R V ∘ₗ
    (LinearMap.lsmul S V p.2).restrictScalars R
  have hψ (v : V) : ψ v = ∑ p ∈ s, p.1 ⊗ₜ FixedPoints.sumSMul R V (p.2 • v) := by
    simp [ψ, LinearMap.sum_apply]
  have hu (v : V) : u (ψ v) = v := by
    simp only [hψ, map_sum, u, LinearMap.liftBaseChange_tmul, coe_sumSMul_apply,
      Submodule.subtype_apply, Finset.smul_sum, smul_distrib_smul,
      smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, hab, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq']
    simp
  have hψu (x : S ⊗[R] W) : ψ (u x) = x := by
    induction x with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul y w =>
      have hw (c : S) : FixedPoints.sumSMul R V (c • (w : V)) = r c • w := by
        ext
        simp only [coe_sumSMul_apply, smul_distrib_smul, FixedPoints.smul_mem_submodule w.property,
          ← Finset.sum_smul, ← hr, algebraMap_smul, SetLike.val_smul]
      simp only [u, LinearMap.liftBaseChange_tmul, Submodule.subtype_apply, hψ, smul_smul, hw,
        tmul_smul, smul_tmul', ← sum_tmul]
      congr 1
      simp only [Algebra.smul_def, hr, Finset.sum_mul, smul_mul', mul_comm _ (_ • y)]
      rw [Finset.sum_comm]
      simp_rw [mul_assoc, ← Finset.mul_sum, mul_comm, hab, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq']
      simp
  refine IsBaseChange.of_equiv (LinearEquiv.ofBijective u
    ⟨Function.LeftInverse.injective hψu, Function.RightInverse.surjective hu⟩) fun w ↦ ?_
  exact one_smul S (w : V)

end FixedPoints

namespace IsGaloisGroup

section TensorProduct

variable (G K L : Type*) [Group G] [Finite G] [Field K] [Field L] [Algebra K L]
  [MulSemiringAction G L]

/-- Dedekind's independence of characters, in the form needed here: `S ⊗[R] S → (G → S)` is
surjective for a finite group `G` acting faithfully on a field `S`. -/
theorem surjective_tensorProductPi (R : Type*) [CommRing R] [Algebra R L] [SMulCommClass G R L]
    [FaithfulSMul G L] : Function.Surjective (MulSemiringAction.tensorProductPi R L G) := by
  classical
  have := Fintype.ofFinite G
  rw [← AlgHom.coe_toLinearMap, ← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨f, hf0, hf⟩ := (LinearMap.range _).exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hne)
  let d (g : G) : L := f fun h ↦ if g = h then 1 else 0
  have hli : LinearIndependent L fun g : G ↦ ⇑(MulSemiringAction.toRingHom G L g : L →* L) :=
    (linearIndependent_monoidHom L L).comp _ fun g h e ↦
      toRingHom_injective G L (RingHom.toMonoidHom_injective e)
  have hd : d = 0 := by
    ext g
    refine Fintype.linearIndependent_iff.1 hli d (funext fun y ↦ ?_) g
    have := hf (LinearMap.mem_range_self _ (1 ⊗ₜ y))
    rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at this
    simpa [mul_comm, d] using this
  refine hf0 (LinearMap.ext fun x ↦ ?_)
  rw [LinearMap.pi_apply_eq_sum_univ]
  have hd' (g : G) : (f fun h ↦ if g = h then 1 else 0) = 0 := congrFun hd g
  simp [hd']

omit [Finite G] in
/-- For a finite group `G` acting faithfully on a field `L`, there is `c : L` with
`∑ g, g • c = 1` (a consequence of Dedekind's independence of characters). -/
theorem exists_sum_smul_eq_one [Fintype G] [FaithfulSMul G L] : ∃ c : L, ∑ g : G, g • c = 1 := by
  have hli : LinearIndependent L fun g : G ↦ ⇑(MulSemiringAction.toRingHom G L g : L →* L) :=
    (linearIndependent_monoidHom L L).comp _ fun g h e ↦
      toRingHom_injective G L (RingHom.toMonoidHom_injective e)
  obtain ⟨c, hc⟩ : ∃ c : L, ∑ g : G, g • c ≠ 0 := by
    by_contra! h
    have := Fintype.linearIndependent_iff.1 hli (fun _ ↦ 1) (funext fun y ↦ by simpa using h y) 1
    exact one_ne_zero this
  refine ⟨(∑ g : G, g • c)⁻¹ * c, ?_⟩
  have hinv (g : G) : g • (∑ g : G, g • c)⁻¹ = (∑ g : G, g • c)⁻¹ := by
    rw [smul_inv'', FixedPoints.smul_sum_smul]
  simp_rw [smul_mul', hinv, ← Finset.mul_sum, inv_mul_cancel₀ hc]

variable [IsGaloisGroup G K L]

/-- The action of a Galois group commutes with the scalar action of the base field, in the
order needed for the action on the left factor of `L ⊗[K] N`. -/
instance (priority := low) : SMulCommClass K G L :=
  SMulCommClass.symm G K L

theorem bijective_tensorProductPi :
    Function.Bijective (MulSemiringAction.tensorProductPi K L G) := by
  have := Fintype.ofFinite G
  have := IsGaloisGroup.finiteDimensional G K L
  have := IsGaloisGroup.faithful (G := G) (A := K) (B := L)
  have hs := surjective_tensorProductPi G L K
  refine ⟨?_, hs⟩
  rw [← AlgHom.coe_toLinearMap] at hs ⊢
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hs
  rw [Module.finrank_baseChange, Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card,
    IsGaloisGroup.card_eq_finrank G K L]

/-- For a finite Galois extension `L/K` with Galois group `G`, `L ⊗[K] L ≃ₐ[L] (G → L)`,
`x ⊗ y ↦ (x * g • y)_g`. -/
noncomputable def tensorProductEquivPi : L ⊗[K] L ≃ₐ[L] (G → L) :=
  AlgEquiv.ofBijective _ (bijective_tensorProductPi G K L)

@[simp]
lemma tensorProductEquivPi_tmul (x y : L) (g : G) :
    tensorProductEquivPi G K L (x ⊗ₜ y) g = x * g • y := by
  simp [tensorProductEquivPi]

end TensorProduct

section Module

variable (G : Type*) {K L V : Type*} [Group G] [Finite G] [Field K] [Field L] [Algebra K L]
  [MulSemiringAction G L] [IsGaloisGroup G K L]
  [AddCommGroup V] [Module K V] [Module L V] [IsScalarTower K L V] [DistribMulAction G V]
  [SMulDistribClass G L V] [SMulCommClass G K V]

/-- **Speiser's lemma** (Galois descent of vector spaces). Let `L/K` be a finite Galois extension
with Galois group `G`. An `L`-vector space with a semilinear `G`-action is the base change of its
invariants. -/
theorem isBaseChange_fixedPoints : IsBaseChange L (FixedPoints.submodule K V G).subtype :=
  have := IsGaloisGroup.faithful (G := G) (A := K) (B := L)
  FixedPoints.isBaseChange_of_surjective G (surjective_tensorProductPi G L K)

/-- **Speiser's lemma**: `L ⊗[K] V^G ≃ₗ[L] V` for an `L`-vector space `V` with a semilinear
action of the Galois group `G` of `L/K`. -/
noncomputable def fixedPointsEquiv : L ⊗[K] FixedPoints.submodule K V G ≃ₗ[L] V :=
  (isBaseChange_fixedPoints G).equiv

@[simp]
lemma fixedPointsEquiv_tmul (x : L) (v : FixedPoints.submodule K V G) :
    fixedPointsEquiv G (x ⊗ₜ v) = x • (v : V) :=
  rfl

/-- The `L`-linear isomorphism `L ⊗[K] V^G ≃ₗ[L] V` is `G`-equivariant, for `G` acting on
`L ⊗[K] V^G` through the left factor. -/
lemma fixedPointsEquiv_smul (g : G) (x : L ⊗[K] FixedPoints.submodule K V G) :
    fixedPointsEquiv G (g • x) = g • fixedPointsEquiv G x := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, smul_add, hy]
  | tmul x v => simp [smul_tmul', smul_distrib_smul, FixedPoints.smul_mem_submodule v.property]

section Hom

variable {V' : Type*} [AddCommGroup V'] [Module K V'] [Module L V'] [IsScalarTower K L V']
  [DistribMulAction G V'] [SMulDistribClass G L V'] [SMulCommClass G K V']

variable (L) in
/-- The `L`-linear map `V →ₗ[L] V'` obtained by base change from a `K`-linear map between the
invariants. -/
noncomputable def liftFixedPoints
    (φ : FixedPoints.submodule K V G →ₗ[K] FixedPoints.submodule K V' G) : V →ₗ[L] V' :=
  (isBaseChange_fixedPoints G).lift ((FixedPoints.submodule K V' G).subtype ∘ₗ φ)

omit [SMulDistribClass G L V'] in
variable (L) in
@[simp]
lemma liftFixedPoints_apply
    (φ : FixedPoints.submodule K V G →ₗ[K] FixedPoints.submodule K V' G)
    (v : FixedPoints.submodule K V G) : liftFixedPoints G L φ v = φ v :=
  (isBaseChange_fixedPoints G).lift_eq _ v

variable (L) in
lemma liftFixedPoints_smul
    (φ : FixedPoints.submodule K V G →ₗ[K] FixedPoints.submodule K V' G) (g : G) (v : V) :
    liftFixedPoints G L φ (g • v) = g • liftFixedPoints G L φ v := by
  refine (isBaseChange_fixedPoints G (K := K) (L := L) (V := V)).inductionOn v (fun v ↦ ?_)
    (fun x v hv ↦ ?_) fun v w hv hw ↦ ?_
  · simp [FixedPoints.smul_mem_submodule v.property, FixedPoints.smul_mem_submodule (φ v).property]
  · simp [smul_distrib_smul, hv]
  · simp [smul_add, hv, hw]

/-- **Galois descent of morphisms.** For a finite Galois extension `L/K` with Galois group `G`,
the `G`-equivariant `L`-linear maps between `L`-vector spaces with semilinear `G`-actions are in
bijection with the `K`-linear maps between the invariants. -/
@[simps]
noncomputable def equivariantEquiv :
    {f : V →ₗ[L] V' // ∀ (g : G) v, f (g • v) = g • f v} ≃
      (FixedPoints.submodule K V G →ₗ[K] FixedPoints.submodule K V' G) where
  toFun f := FixedPoints.submoduleMap G (f.val.restrictScalars K) f.property
  invFun φ := ⟨liftFixedPoints G L φ, liftFixedPoints_smul G L φ⟩
  left_inv f := by
    ext1
    exact (isBaseChange_fixedPoints G (K := K) (L := L) (V := V)).algHom_ext _ _ fun v ↦
      liftFixedPoints_apply G L _ v
  right_inv φ := LinearMap.ext fun v ↦ Subtype.ext (liftFixedPoints_apply G L φ v)

end Hom

section baseChange

variable (K L) (N : Type*) [AddCommGroup N] [Module K N]

omit [Finite G] [IsGaloisGroup G K L] [SMulCommClass G K V] in
/-- The action of `G` on `L ⊗[K] N` through the left factor is semilinear. -/
instance [SMulCommClass K G L] : SMulDistribClass G L (L ⊗[K] N) where
  smul_distrib_smul g x y := by
    induction y with
    | add y z hy hz => simp only [smul_add, hy, hz]
    | tmul y n => simp [smul_tmul', smul_mul']

/-- **Galois descent, the other way round.** For a finite Galois extension `L/K` with Galois
group `G` and a `K`-vector space `N`, the invariants of `L ⊗[K] N` under the action of `G` on the
left factor are `1 ⊗ N`. -/
theorem fixedPoints_baseChange :
    FixedPoints.submodule K (L ⊗[K] N) G = LinearMap.range (TensorProduct.mk K L N 1) := by
  have := Fintype.ofFinite G
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · have := IsGaloisGroup.faithful (G := G) (A := K) (B := L)
    obtain ⟨c, hc⟩ := exists_sum_smul_eq_one G L
    -- `x = ∑ g, g • (c • x)`, and `∑ g, g • y` is in the image of `N` for every `y`
    have hx' : x = ∑ g : G, g • (c • x) := by
      simp_rw [smul_distrib_smul, FixedPoints.smul_mem_submodule hx, ← Finset.sum_smul, hc,
        one_smul]
    rw [hx']
    induction c • x with
    | add y z hy hz => simpa [smul_add, Finset.sum_add_distrib] using add_mem hy hz
    | tmul y n =>
      obtain ⟨r, hr⟩ := Algebra.IsInvariant.isInvariant (A := K) (G := G) (∑ g : G, g • y)
        fun h ↦ FixedPoints.smul_sum_smul h y
      refine ⟨r • n, ?_⟩
      simp [smul_tmul', ← sum_tmul, ← hr, Algebra.algebraMap_eq_smul_one]
  · rintro _ ⟨n, rfl⟩ g
    simp [smul_tmul']

omit [SMulCommClass G K V] in
lemma injective_mk_one : Function.Injective (TensorProduct.mk K L N 1) := by
  have h := Module.Flat.rTensor_preserves_injective_linearMap (M := N) (Algebra.linearMap K L)
    (algebraMap K L).injective
  intro a b hab
  apply h.comp (TensorProduct.lid K N).symm.injective
  simpa using hab

/-- **Galois descent, the other way round.** A `K`-vector space `N` is the space of invariants of
`L ⊗[K] N`, for the action of the Galois group on the left factor. -/
noncomputable def fixedPointsBaseChangeEquiv : N ≃ₗ[K] FixedPoints.submodule K (L ⊗[K] N) G :=
  (LinearEquiv.ofInjective _ (injective_mk_one K L N)).trans
    (LinearEquiv.ofEq _ _ (fixedPoints_baseChange G K L N).symm)

@[simp]
lemma coe_fixedPointsBaseChangeEquiv_apply (n : N) :
    (fixedPointsBaseChangeEquiv G K L N n : L ⊗[K] N) = 1 ⊗ₜ n :=
  rfl

end baseChange

section DescentDatum

/-- The descent datum in comodule form attached to a semilinear action of the Galois group `G`
of `L/K` on an `L`-vector space `V`: the canonical datum on `L ⊗[K] V^G`, transported to `V` along
`IsGaloisGroup.fixedPointsEquiv`. Its descended module is `V^G`
(`IsGaloisGroup.descent_descentDatum`). -/
noncomputable def descentDatum : Module.DescentDatum K L V :=
  (Module.DescentDatum.baseChange K L (FixedPoints.submodule K V G)).ofLinearEquiv
    (fixedPointsEquiv G)

lemma descentDatum_coaction_apply (v : FixedPoints.submodule K V G) :
    (descentDatum G (L := L)).coaction (v : V) = (1 : L) ⊗ₜ[K] (v : V) := by
  have := (Module.DescentDatum.baseChange K L
    (FixedPoints.submodule K V G)).ofLinearEquiv_coaction_apply (fixedPointsEquiv G) (1 ⊗ₜ v)
  simpa [descentDatum] using this

/-- The isomorphism `L ⊗[K] V^G ≃ₗ[L] V` is an isomorphism of descent data. -/
lemma isHom_fixedPointsEquiv :
    (Module.DescentDatum.baseChange K L (FixedPoints.submodule K V G)).IsHom (descentDatum G)
      (fixedPointsEquiv G).toLinearMap :=
  Module.DescentDatum.isHom_ofLinearEquiv _ _

/-- The descended module of the descent datum attached to a semilinear Galois action is the
space of invariants. -/
theorem descent_descentDatum :
    (descentDatum G (L := L)).descent = FixedPoints.submodule K V G := by
  ext v
  rw [descentDatum, Module.DescentDatum.mem_descent_ofLinearEquiv]
  constructor
  · intro hv
    obtain ⟨w, hw⟩ := (Module.DescentDatum.bijective_toDescentBaseChange K L
      (FixedPoints.submodule K V G)).surjective ⟨_, hv⟩
    have := congrArg (fixedPointsEquiv G) (congrArg Subtype.val hw)
    simp only [Module.DescentDatum.coe_toDescentBaseChange, fixedPointsEquiv_tmul, one_smul,
      LinearEquiv.apply_symm_apply] at this
    exact this ▸ w.property
  · intro hv
    have : (fixedPointsEquiv G).symm v = (1 : L) ⊗ₜ ⟨v, hv⟩ :=
      (isBaseChange_fixedPoints G).equiv_symm_apply ⟨v, hv⟩
    rw [this]
    exact Module.DescentDatum.one_tmul_mem_descent_baseChange K L _ _

end DescentDatum

end Module

section Algebra

variable (G : Type*) {K L A : Type*} [Group G] [Finite G] [Field K] [Field L] [Algebra K L]
  [MulSemiringAction G L] [IsGaloisGroup G K L]
  [Ring A] [Algebra L A] [Algebra K A] [IsScalarTower K L A] [MulSemiringAction G A]
  [SMulDistribClass G L A] [SMulCommClass G K A]

/-- **Galois descent of algebras.** For a finite Galois extension `L/K` with Galois group `G`
acting on an `L`-algebra `A` by semilinear ring automorphisms, `L ⊗[K] A^G ≃ₐ[L] A`. -/
noncomputable def fixedPointsAlgEquiv : L ⊗[K] FixedPoints.subalgebra K A G ≃ₐ[L] A :=
  let e : L ⊗[K] FixedPoints.subalgebra K A G ≃ₗ[L] A := fixedPointsEquiv G
  have he (x : L) (a : FixedPoints.subalgebra K A G) : e (x ⊗ₜ a) = x • (a : A) := rfl
  AlgEquiv.ofLinearEquiv e fun x y ↦ by
    induction x with
    | tmul s m =>
      induction y with
      | tmul t n => simp [he, mul_smul, smul_comm s t]
      | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']
    | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']

@[simp]
lemma fixedPointsAlgEquiv_tmul (x : L) (a : FixedPoints.subalgebra K A G) :
    fixedPointsAlgEquiv G (K := K) (L := L) (A := A) (x ⊗ₜ a) = x • (a : A) :=
  rfl

/-- **Galois descent of commutative algebras**, as a pushout square. -/
theorem isPushout_fixedPoints {A : Type*} [CommRing A] [Algebra L A] [Algebra K A]
    [IsScalarTower K L A] [MulSemiringAction G A] [SMulDistribClass G L A] [SMulCommClass G K A] :
    Algebra.IsPushout K L (FixedPoints.subalgebra K A G) A :=
  ⟨isBaseChange_fixedPoints G⟩

/-- The algebra descent datum in comodule form attached to an action of the Galois group `G` of
`L/K` on an `L`-algebra by semilinear ring automorphisms. Its descended algebra is `A^G`
(`IsGaloisGroup.descent_algebraDescentDatum`). -/
noncomputable def algebraDescentDatum : Algebra.DescentDatum K L A :=
  (Algebra.DescentDatum.baseChange K L (FixedPoints.subalgebra K A G)).ofAlgEquiv
    (fixedPointsAlgEquiv G)

theorem descent_algebraDescentDatum :
    (algebraDescentDatum G (L := L) (A := A)).descent = FixedPoints.subalgebra K A G := by
  apply Subalgebra.toSubmodule_injective
  exact descent_descentDatum G

end Algebra

end IsGaloisGroup
