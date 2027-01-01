/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.GroupTheory.Coxeter.InvolutionClasses.SmallSubsets
public import MathlibStaging.GroupTheory.Coxeter.InvolutionClasses.Components
public import Mathlib.Data.Fintype.Powerset

/-!
# Diagrams with all labels even

If every label of a Coxeter matrix is `2` or even and finite, then no subdiagram with three or more
generators in one component is spherical (every connected spherical diagram of rank `≥ 3` has an
edge labelled `3`). Hence a subset is central iff no generator in it is joined to two others in it
(`CoxeterMatrix.IsAllEven.isCentral_iff`), there is no odd-adjacency, and `cc2Formula` counts
these subsets (`CoxeterMatrix.IsAllEven.cc2Formula_eq`). For the path `evenPath n` with labels `4`
these are the nonempty subsets without three consecutive generators, whose number is a tribonacci
number minus one; we evaluate it for `n = 5, 6`:
`CoxeterMatrix.cc2Formula_evenPath_five : (evenPath 5).cc2Formula = 23` and
`CoxeterMatrix.cc2Formula_evenPath_six : (evenPath 6).cc2Formula = 43`. In rank five this is the
maximum found by the computer search of `scripts/involution-classes`.
-/

@[expose] public section

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

/-- All labels are `2` or even and finite. -/
def IsAllEven : Prop := ∀ i j, i ≠ j → M i j ≠ 0 ∧ Even (M i j)

theorem IsIso.exists_three {r : ℕ} {T : CoxeterMatrix (Fin r)} {C : Set B} (h : M.IsIso T C)
    (hT : ∃ a b, T a b = 3) : ∃ x ∈ C, ∃ y ∈ C, M x y = 3 := by
  obtain ⟨e, -, rfl, hl⟩ := h
  obtain ⟨a, b, hab⟩ := hT
  exact ⟨e a, ⟨a, rfl⟩, e b, ⟨b, rfl⟩, (hl a b).trans hab⟩

theorem A_zero_one {r : ℕ} (hr : 3 ≤ r) : CoxeterMatrix.A r ⟨0, by omega⟩ ⟨1, by omega⟩ = 3 := by
  simp [CoxeterMatrix.A]

theorem B_zero_one {r : ℕ} (hr : 3 ≤ r) : CoxeterMatrix.B r ⟨0, by omega⟩ ⟨1, by omega⟩ = 3 := by
  simp only [CoxeterMatrix.B, Matrix.of_apply, Fin.mk.injEq, zero_ne_one, ite_false]
  split_ifs <;> first | omega | simp_all

theorem D_zero_one {r : ℕ} (hr : 4 ≤ r) : CoxeterMatrix.D r ⟨0, by omega⟩ ⟨1, by omega⟩ = 3 := by
  simp only [CoxeterMatrix.D, Matrix.of_apply, Fin.mk.injEq, zero_ne_one, ite_false]
  split_ifs <;> first | omega | simp_all

variable {M}

/-- Under `IsAllEven`, spherical connected sets have at most two elements. -/
theorem IsAllEven.ncard_le_two_of_isSphericalType (hM : M.IsAllEven) {C : Set B}
    (hC : M.IsSphericalType C) : C.ncard ≤ 2 := by
  have no3 : ∀ {r : ℕ} {T : CoxeterMatrix (Fin r)}, M.IsIso T C → (∃ a b, T a b = 3) → False :=
    fun h hT => by
      obtain ⟨x, -, y, -, hxy⟩ := IsIso.exists_three _ h hT
      by_cases hne : x = y
      · subst hne; simp at hxy
      · obtain ⟨-, k, hk⟩ := hM x y hne
        omega
  rcases hC with ⟨i, rfl⟩ | ⟨i, j, -, rfl, -⟩ | ⟨r, hr, h | h⟩ | ⟨r, hr, h⟩ | h | h | h | h | h | h
  · simp
  · exact (Set.ncard_insert_le i {j}).trans_eq (by rw [Set.ncard_singleton])
  · exact (no3 h ⟨_, _, A_zero_one hr⟩).elim
  · exact (no3 h ⟨_, _, B_zero_one hr⟩).elim
  · exact (no3 h ⟨_, _, D_zero_one hr⟩).elim
  · exact (no3 h ⟨0, 2, rfl⟩).elim
  · exact (no3 h ⟨0, 2, rfl⟩).elim
  · exact (no3 h ⟨0, 2, rfl⟩).elim
  · exact (no3 h ⟨0, 1, rfl⟩).elim
  · exact (no3 h ⟨0, 1, rfl⟩).elim
  · exact (no3 h ⟨0, 1, rfl⟩).elim

theorem IsAllEven.ncard_le_two_of_isCentralType (hM : M.IsAllEven) {C : Set B}
    (hC : M.IsCentralType C) : C.ncard ≤ 2 := by
  refine hM.ncard_le_two_of_isSphericalType ?_
  rcases hC with h | ⟨i, j, hij, h, h0, -⟩ | ⟨r, hr, h⟩ | ⟨r, hr, h⟩ | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨i, j, hij, h, h0⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨r, hr, Or.inr h⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨2 * r, by omega, h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))

/-- No generator of `J` is joined to two other generators of `J`. -/
def NoForkIn (J : Set B) : Prop :=
  ∀ x ∈ J, ∀ y ∈ J, ∀ z ∈ J, x ≠ y → x ≠ z → y ≠ z → M x y = 2 ∨ M x z = 2

variable (M) in
theorem three_le_ncard_component [Finite B] {J : Set B} {x y z : B} (hx : x ∈ J) (hy : y ∈ J)
    (hz : z ∈ J) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (h1 : M x y ≠ 2) (h2 : M x z ≠ 2) :
    3 ≤ (M.component J x).ncard := by
  have hsub : ({x, y, z} : Set B) ⊆ M.component J x := by
    rintro w (rfl | rfl | rfl)
    · exact .refl
    · exact .single ⟨hx, hy, hxy, h1⟩
    · exact .single ⟨hx, hz, hxz, h2⟩
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rwa [Set.ncard_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩] at this

theorem IsAllEven.isCentral_iff [Finite B] (hM : M.IsAllEven) {J : Set B} :
    M.IsCentral J ↔ NoForkIn (M := M) J := by
  constructor
  · intro h x hx y hy z hz hxy hxz hyz
    by_contra hc
    push Not at hc
    have h3 := three_le_ncard_component M hx hy hz hxy hxz hyz hc.1 hc.2
    have h2 := hM.ncard_le_two_of_isCentralType (h x hx)
    omega
  · intro h x hx
    by_cases hy : ∃ y ∈ J, y ≠ x ∧ M x y ≠ 2
    · obtain ⟨y, hyJ, hyx, hxy⟩ := hy
      rw [M.component_eq_pair hx hyJ hyx.symm hxy fun w hw hwx hwy => ⟨?_, ?_⟩,
        M.isCentralType_pair_iff hyx.symm]
      · obtain ⟨h0, he⟩ := hM x y hyx.symm
        exact ⟨h0, hxy, he⟩
      · exact (h x hx y hyJ w hw hyx.symm (Ne.symm hwx) (Ne.symm hwy)).resolve_left hxy
      · refine (h y hyJ x hx w hw hyx hwy.symm hwx.symm).resolve_left ?_
        rwa [M.symmetric]
    · push Not at hy
      rw [M.component_eq_singleton fun y hyJ hyx => hy y hyJ hyx]
      exact M.isCentralType_singleton x

theorem IsAllEven.not_odd (hM : M.IsAllEven) {l m : B} (h : l ≠ m) : ¬Odd (M l m) :=
  Nat.not_odd_iff_even.2 (hM l m h).2

theorem IsAllEven.oddGraph_not_adj [DecidableEq B] (hM : M.IsAllEven) (k : ℕ) (v w) :
    ¬(M.oddGraph k).Adj v w := by
  rintro ⟨l, hl, m, -, -, hmJ, -, ho, -⟩
  exact hM.not_odd (fun h => hmJ (by rw [← h]; exact hl)) ho

instance [DecidableEq B] (J : Finset B) : Decidable (NoForkIn (M := M) (J : Set B)) :=
  haveI : Decidable (∀ x ∈ J, ∀ y ∈ J, ∀ z ∈ J, x ≠ y → x ≠ z → y ≠ z →
      M x y = 2 ∨ M x z = 2) :=
    Finset.decidableDforallFinset (_hp := fun _ _ => Finset.decidableDforallFinset
      (_hp := fun _ _ => Finset.decidableDforallFinset (_hp := fun _ _ => inferInstance)))
  decidable_of_iff (∀ x ∈ J, ∀ y ∈ J, ∀ z ∈ J, x ≠ y → x ≠ z → y ≠ z → M x y = 2 ∨ M x z = 2)
    (by simp [NoForkIn])

/-- For an all-even diagram, `cc2Formula` counts the nonempty subsets without a fork. -/
theorem IsAllEven.cc2Formula_eq [Fintype B] [DecidableEq B] (hM : M.IsAllEven) :
    M.cc2Formula = ∑ k ∈ Finset.Icc 1 (Fintype.card B),
      (Finset.univ.filter fun J : Finset B => J.card = k ∧ NoForkIn (M := M) (J : Set B)).card := by
  classical
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [SimpleGraph.card_connectedComponent_eq_of_forall_not_adj _ (hM.oddGraph_not_adj k),
    ← Fintype.card_subtype, Nat.card_eq_fintype_card]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun J => by rw [hM.isCentral_iff])

/-! ### Even paths -/

variable (n : ℕ)

/-- The path on `n` generators with all labels `4`. -/
def evenPath : CoxeterMatrix (Fin n) where
  M := Matrix.of fun i j : Fin n ↦
    if i = j then 1 else (if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 4 else 2)
  isSymm := by grind [Matrix.IsSymm, Matrix.transpose_of]
  diagonal := by simp
  off_diagonal := by aesop

variable {n}

theorem isAllEven_evenPath : (evenPath n).IsAllEven := by
  intro i j h
  simp only [evenPath, Matrix.of_apply, h, ite_false]
  split_ifs <;> decide

theorem isIrreducible_evenPath : (evenPath n).IsIrreducible := by
  have hsymm : ∀ a b, (evenPath n).AdjIn Set.univ a b → (evenPath n).AdjIn Set.univ b a :=
    fun a b h => ⟨h.2.1, h.1, h.2.2.1.symm, by rw [CoxeterMatrix.symmetric]; exact h.2.2.2⟩
  have hrev : ∀ {a b}, Relation.ReflTransGen ((evenPath n).AdjIn Set.univ) a b →
      Relation.ReflTransGen ((evenPath n).AdjIn Set.univ) b a := fun hab => by
    induction hab with
    | refl => exact .refl
    | tail _ hbc ih => exact (Relation.ReflTransGen.single (hsymm _ _ hbc)).trans ih
  have hreach : ∀ (i : ℕ) (hi : i < n), ∀ (j : ℕ) (hj : j < n), j ≤ i →
      Relation.ReflTransGen ((evenPath n).AdjIn Set.univ) ⟨j, hj⟩ ⟨i, hi⟩ := by
    intro i
    induction i with
    | zero => intro hi j hj hji; obtain rfl : j = 0 := by omega
              exact .refl
    | succ i ih =>
      intro hi j hj hji
      rcases Nat.lt_or_ge j (i + 1) with h | h
      · refine (ih (by omega) j hj (by omega)).tail ⟨trivial, trivial, ?_, ?_⟩
        · simp [Fin.ext_iff]
        · simp [evenPath, Fin.ext_iff]
      · obtain rfl : j = i + 1 := by omega
        exact .refl
  intro a b
  rcases le_total a.val b.val with h | h
  · exact hreach b.val b.isLt a.val a.isLt h
  · exact hrev (hreach a.val a.isLt b.val b.isLt h)

theorem not_isSpherical_evenPath (hn : 3 ≤ n) : ¬(evenPath n).IsSpherical Set.univ := by
  intro h
  have hc := h ⟨0, by omega⟩ (Set.mem_univ _)
  rw [isIrreducible_evenPath.component_univ] at hc
  have := isAllEven_evenPath.ncard_le_two_of_isSphericalType hc
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at this
  omega

/-- The path with five generators and labels `4` has `cc2Formula = 23`, so the maximal number of
involution classes of an infinite irreducible Coxeter group of rank five is at least `23`. -/
theorem cc2Formula_evenPath_five : (evenPath 5).cc2Formula = 23 := by
  rw [isAllEven_evenPath.cc2Formula_eq, Fintype.card_fin]
  decide +kernel

theorem cc2Formula_evenPath_six : (evenPath 6).cc2Formula = 43 := by
  rw [isAllEven_evenPath.cc2Formula_eq, Fintype.card_fin]
  decide +kernel

/-- **Lower bound in rank five.** The path with labels `4` on five generators is irreducible, not
spherical (hence, by Coxeter's classification, infinite), and has `cc2Formula = 23`. Together with
the counting formula of C4 this gives `f(5) ≥ 23`; the matching upper bound is only computed (see
`scripts/involution-classes`). -/
theorem evenPath_five_spec : (evenPath 5).IsIrreducible ∧ ¬(evenPath 5).IsSpherical Set.univ ∧
    (evenPath 5).cc2Formula = 23 :=
  ⟨isIrreducible_evenPath, not_isSpherical_evenPath (by norm_num), cc2Formula_evenPath_five⟩

theorem involutionClassCount_evenPath_five (hC4 : CountingFormula) :
    (evenPath 5).involutionClassCount = 23 := by
  rw [hC4]; exact cc2Formula_evenPath_five

end CoxeterMatrix
