/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.GroupTheory.Coxeter.InvolutionClasses.Reindex

/-!
# Reduction of the labels to finitely many representatives

Replace every label `m ≥ 6` of a Coxeter matrix by `6` if `m` is even and by `7` if `m` is odd,
keeping `∞ = 0` and the labels `1, …, 5`. The resulting Coxeter matrix `M.reduce` has the same
irreducibility, sphericity and central subsets, the same odd-adjacency and hence the same
`cc2Formula` as `M`. The point is that every connected spherical diagram of rank `≥ 3` has all
labels `≤ 5` (this is visible in the table, see `IsIso.labels_le_five`), so a label `m ≥ 6` enters
only through whether it is `2`, whether it is odd, whether it is `∞`, and whether it is even and
finite.

Consequently, to determine the possible values of `cc2Formula` on irreducible (or infinite
irreducible) Coxeter matrices of rank `n`, it suffices to consider the finitely many matrices with
labels in `{2, 3, 4, 5, 6, 7, ∞}`.
-/

@[expose] public section

namespace CoxeterMatrix

/-- The representative of a label: `m` itself for `m ≤ 5` (this includes `∞ = 0`), `6` for even
`m ≥ 6` and `7` for odd `m ≥ 7`. -/
def reduceLabel (m : ℕ) : ℕ := if m ≤ 5 then m else if Even m then 6 else 7

theorem reduceLabel_of_le {m : ℕ} (h : m ≤ 5) : reduceLabel m = m := by simp [reduceLabel, h]

theorem reduceLabel_le_five_iff {m : ℕ} : reduceLabel m ≤ 5 ↔ m ≤ 5 := by
  unfold reduceLabel; split_ifs <;> constructor <;> intro h <;> omega

theorem reduceLabel_eq_two_iff {m : ℕ} : reduceLabel m = 2 ↔ m = 2 := by
  unfold reduceLabel; split_ifs <;> constructor <;> intro h <;> omega

theorem reduceLabel_eq_zero_iff {m : ℕ} : reduceLabel m = 0 ↔ m = 0 := by
  unfold reduceLabel
  split_ifs <;> constructor <;> intro h <;> first | omega | exact h.elim

theorem reduceLabel_eq_one_iff {m : ℕ} : reduceLabel m = 1 ↔ m = 1 := by
  unfold reduceLabel; split_ifs <;> constructor <;> intro h <;> omega

theorem even_reduceLabel_iff {m : ℕ} : Even (reduceLabel m) ↔ Even m := by
  unfold reduceLabel
  split_ifs with h1 h2
  · rfl
  · exact ⟨fun _ => h2, fun _ => ⟨3, rfl⟩⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h h2⟩

theorem odd_reduceLabel_iff {m : ℕ} : Odd (reduceLabel m) ↔ Odd m := by
  rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd, even_reduceLabel_iff]

/-- The labels `m ∈ {2, 3, 4, 5, 6, 7, ∞}` that are fixed by `reduceLabel`. -/
theorem reduceLabel_mem (m : ℕ) (h : m ≠ 1) :
    reduceLabel m ∈ ({0, 2, 3, 4, 5, 6, 7} : Finset ℕ) := by
  unfold reduceLabel
  split_ifs
  · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  · simp
  · simp

variable {B : Type*} (M : CoxeterMatrix B)

/-- The Coxeter matrix with every label replaced by its representative `reduceLabel`. -/
def reduce : CoxeterMatrix B where
  M := Matrix.of fun i j => reduceLabel (M i j)
  isSymm := by ext i j; simp [M.symmetric j i]
  diagonal i := by simp [reduceLabel]
  off_diagonal i j h := by simpa [reduceLabel_eq_one_iff] using M.off_diagonal i j h

@[simp]
theorem reduce_apply (i j : B) : M.reduce i j = reduceLabel (M i j) := rfl

theorem reduce_reindex {B' : Type*} (e : B ≃ B') : (M.reindex e).reduce = M.reduce.reindex e := by
  ext i j
  simp [reindex_apply]

theorem adjIn_reduce : M.reduce.AdjIn = M.AdjIn := by
  ext J i j
  simp [AdjIn, reduceLabel_eq_two_iff]

theorem component_reduce : M.reduce.component = M.component := by
  ext J i j
  simp [component, adjIn_reduce]

theorem isIrreducible_reduce_iff : M.reduce.IsIrreducible ↔ M.IsIrreducible := by
  simp [IsIrreducible, adjIn_reduce]

/-- All labels of the diagrams in the tables of spherical types are at most `5`. -/
theorem table_labels_le_five :
    (∀ r (a b : Fin r), CoxeterMatrix.A r a b ≤ 5) ∧
    (∀ r (a b : Fin r), CoxeterMatrix.B r a b ≤ 5) ∧
    (∀ r (a b : Fin r), CoxeterMatrix.D r a b ≤ 5) ∧ (∀ a b, E₆ a b ≤ 5) ∧ (∀ a b, E₇ a b ≤ 5) ∧
    (∀ a b, E₈ a b ≤ 5) ∧ (∀ a b, F₄ a b ≤ 5) ∧ (∀ a b, H₃ a b ≤ 5) ∧ (∀ a b, H₄ a b ≤ 5) := by
  refine ⟨fun r a b => ?_, fun r a b => ?_, fun r a b => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 3
  all_goals try (intro a b; fin_cases a <;> fin_cases b <;> decide)
  all_goals
  · simp only [CoxeterMatrix.A, CoxeterMatrix.B, CoxeterMatrix.D, Matrix.of_apply]
    split_ifs <;> omega

theorem isIso_reduce_iff {r : ℕ} {T : CoxeterMatrix (Fin r)} (hT : ∀ a b, T a b ≤ 5) {C : Set B} :
    M.reduce.IsIso T C ↔ M.IsIso T C := by
  refine exists_congr fun f => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun a => forall_congr' fun b => ?_
  rw [reduce_apply]
  constructor
  · intro h
    have h5 : M (f a) (f b) ≤ 5 := reduceLabel_le_five_iff.1 (h ▸ hT a b)
    rwa [reduceLabel_of_le h5] at h
  · intro h
    rw [reduceLabel_of_le (h ▸ hT a b), h]

theorem isCentralType_reduce_iff {C : Set B} : M.reduce.IsCentralType C ↔ M.IsCentralType C := by
  obtain ⟨hA, hB, hD, h6, h7, h8, hF, hH3, hH4⟩ := table_labels_le_five
  simp only [IsCentralType, M.isIso_reduce_iff (hB _), M.isIso_reduce_iff (hD _),
    M.isIso_reduce_iff h7, M.isIso_reduce_iff h8, M.isIso_reduce_iff hF, M.isIso_reduce_iff hH3,
    M.isIso_reduce_iff hH4, reduce_apply, ne_eq, reduceLabel_eq_zero_iff, reduceLabel_eq_two_iff,
    even_reduceLabel_iff]

theorem isSphericalType_reduce_iff {C : Set B} :
    M.reduce.IsSphericalType C ↔ M.IsSphericalType C := by
  obtain ⟨hA, hB, hD, h6, h7, h8, hF, hH3, hH4⟩ := table_labels_le_five
  simp only [IsSphericalType, M.isIso_reduce_iff (hA _), M.isIso_reduce_iff (hB _),
    M.isIso_reduce_iff (hD _), M.isIso_reduce_iff h6, M.isIso_reduce_iff h7, M.isIso_reduce_iff h8,
    M.isIso_reduce_iff hF, M.isIso_reduce_iff hH3, M.isIso_reduce_iff hH4, reduce_apply, ne_eq,
    reduceLabel_eq_zero_iff]

theorem isCentral_reduce_iff {J : Set B} : M.reduce.IsCentral J ↔ M.IsCentral J := by
  simp [IsCentral, component_reduce, isCentralType_reduce_iff]

theorem isSpherical_reduce_iff {J : Set B} : M.reduce.IsSpherical J ↔ M.IsSpherical J := by
  simp [IsSpherical, component_reduce, isSphericalType_reduce_iff]

variable [DecidableEq B]

theorem oddAdj_reduce_iff {J K : Finset B} : M.reduce.OddAdj J K ↔ M.OddAdj J K := by
  simp [OddAdj, odd_reduceLabel_iff, reduceLabel_eq_two_iff]

/-- Reducing the labels does not change the `k`-odd graphs. -/
def oddGraphReduceIso (k : ℕ) : M.reduce.oddGraph k ≃g M.oddGraph k where
  toEquiv := Equiv.subtypeEquivRight fun J => by rw [isCentral_reduce_iff]
  map_rel_iff' {J K} := M.oddAdj_reduce_iff.symm

/-- **Label reduction**: `cc2Formula` only depends on the representatives of the labels. -/
theorem cc2Formula_reduce [Fintype B] : M.reduce.cc2Formula = M.cc2Formula := by
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Nat.card_congr (M.oddGraphReduceIso k).connectedComponentEquiv

end CoxeterMatrix
