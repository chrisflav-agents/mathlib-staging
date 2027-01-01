/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.GroupTheory.Coxeter.InvolutionClasses.Rank4Checker
public import MathlibStaging.GroupTheory.Coxeter.InvolutionClasses.LabelReduction
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Data.Fintype.Perm

/-!
# Enumeration of the rank-four diagrams over the representative labels
-/

@[expose] public section

namespace CoxeterMatrix

namespace Rank4

/-- The representative labels `{2, 3, 4, 5, 6, 7, ∞}` (`∞ = 0`). -/
def reps : List ℕ := [2, 3, 4, 5, 6, 7, 0]

/-- A total order on the labels used for the normal form: `2 < 3 < 4 < 5 < 6 < 7 < ∞`, and
`8 < 9 < ⋯` above. -/
def key (m : ℕ) : ℕ := if m = 0 then 6 else if m ≤ 7 then m - 2 else m

/-- The normal form of a label list `[m₀₁, m₀₂, m₀₃, m₁₂, m₁₃, m₂₃]`: `m₀₁` is a largest label and
`m₀₂` is a largest label among `m₀₂, m₀₃, m₁₂, m₁₃`. -/
def IsNormal (L : List ℕ) : Prop :=
  ∃ a b c d e f, L = [a, b, c, d, e, f] ∧ key b ≤ key a ∧ key c ≤ key b ∧ key d ≤ key b ∧
    key e ≤ key b ∧ key f ≤ key a

/-- All label lists over `reps` in normal form. -/
def normalList : List (List ℕ) :=
  reps.flatMap fun a => (reps.filter (key · ≤ key a)).flatMap fun b =>
    (reps.filter (key · ≤ key b)).flatMap fun c => (reps.filter (key · ≤ key b)).flatMap fun d =>
      (reps.filter (key · ≤ key b)).flatMap fun e => (reps.filter (key · ≤ key a)).map fun f =>
        [a, b, c, d, e, f]

theorem mem_normalList {L : List ℕ} (hL : IsNormal L) (hr : ∀ x ∈ L, x ∈ reps) :
    L ∈ normalList := by
  obtain ⟨a, b, c, d, e, f, rfl, hb, hc, hd, he, hf⟩ := hL
  simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true] at hr
  simp only [normalList, List.mem_flatMap, List.mem_filter, List.mem_map, decide_eq_true_eq]
  exact ⟨a, hr.1, b, ⟨hr.2.1, hb⟩, c, ⟨hr.2.2.1, hc⟩, d, ⟨hr.2.2.2.1, hd⟩, e, ⟨hr.2.2.2.2.1, he⟩,
    f, ⟨hr.2.2.2.2.2, hf⟩, rfl⟩

/-- All labels between `S` and its complement are `2`. -/
def splitsB (L : List ℕ) (S : List (Fin 4)) : Bool :=
  S.all fun x => univList.all fun y => decide (y ∈ S) || lab L x y == 2

/-- The diagram is reducible: some nonempty subset of `{0, 1, 2}` is separated from its
complement. -/
def reducibleB (L : List ℕ) : Bool :=
  [[0], [1], [2], [0, 1], [0, 2], [1, 2], [0, 1, 2]].any (splitsB L)

theorem mem_of_splitsB {L : List ℕ} {S : List (Fin 4)} (h : splitsB L S = true) {x y : Fin 4}
    (hx : x ∈ S) (hxy : Relation.ReflTransGen ((ofList L).AdjIn Set.univ) x y) : y ∈ S := by
  simp only [splitsB, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  induction hxy with
  | refl => exact hx
  | tail _ hab ih =>
    rcases h _ ih _ (by simp [univList]; omega) with h' | h'
    · exact h'
    · exact absurd h' hab.2.2.2

theorem not_isIrreducible_of_reducibleB {L : List ℕ} (h : reducibleB L = true) :
    ¬(ofList L).IsIrreducible := by
  intro hirr
  simp only [reducibleB, List.any_eq_true] at h
  obtain ⟨S, hS, hsplit⟩ := h
  have hne : ∃ x, x ∈ S := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have h3 : (3 : Fin 4) ∉ S := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨x, hx⟩ := hne
  exact h3 (mem_of_splitsB hsplit hx (hirr x 3))

/-! ### The normal form -/

theorem reindex_trans {B B' B'' : Type*} (M : CoxeterMatrix B) (e : B ≃ B') (e' : B' ≃ B'') :
    (M.reindex e).reindex e' = M.reindex (e.trans e') := by
  ext i j
  simp [reindex_apply]

/-- Every Coxeter matrix on four generators can be relabelled into normal form. -/
theorem exists_isNormal (M : CoxeterMatrix (Fin 4)) :
    ∃ σ : Equiv.Perm (Fin 4), IsNormal (labels (M.reindex σ)) := by
  obtain ⟨σ, hσ⟩ := Finite.exists_max fun τ : Equiv.Perm (Fin 4) =>
    toLex (key (M.reindex τ 0 1), key (M.reindex τ 0 2))
  refine ⟨σ, _, _, _, _, _, _, rfl, ?_⟩
  set N := M.reindex σ with hN
  have hs := N.symmetric
  have hmax : ∀ τ : Equiv.Perm (Fin 4), toLex (key (N.reindex τ 0 1), key (N.reindex τ 0 2)) ≤
      toLex (key (N 0 1), key (N 0 2)) := fun τ => by
    rw [hN, reindex_trans]; exact hσ (σ.trans τ)
  have first : ∀ τ : Equiv.Perm (Fin 4), key (N.reindex τ 0 1) ≤ key (N 0 1) := fun τ => by
    have := hmax τ
    rw [Prod.Lex.toLex_le_toLex] at this
    omega
  have second : ∀ τ : Equiv.Perm (Fin 4), N.reindex τ 0 1 = N 0 1 →
      key (N.reindex τ 0 2) ≤ key (N 0 2) := fun τ h => by
    have := hmax τ
    rw [Prod.Lex.toLex_le_toLex, h] at this
    omega
  have f02 := first (Equiv.swap 1 2)
  have f03 := first (Equiv.swap 1 3)
  have f12 := first (Equiv.swap 0 2)
  have f13 := first (Equiv.swap 0 3)
  have f23 := first ((Equiv.swap 0 2).trans (Equiv.swap 1 3))
  have s03 := second (Equiv.swap 2 3) (by simp [reindex_apply, Equiv.swap_apply_of_ne_of_ne])
  have s12 := second (Equiv.swap 0 1) (by simp [reindex_apply, hs 1 0])
  have s13 := second ((Equiv.swap 0 1).trans (Equiv.swap 2 3))
    (by simp [reindex_apply, Equiv.swap_apply_of_ne_of_ne, hs 1 0])
  simp only [reindex_apply, Equiv.symm_swap, Equiv.swap_apply_left,
    Equiv.symm_trans_apply] at f02 f03 f12 f13 f23 s03 s12 s13
  simp [Equiv.swap_apply_of_ne_of_ne, hs 2 1, hs 3 1] at f02 f03 f12 f13 f23 s03 s12 s13
  exact ⟨f02, s03, s12, s13, f23⟩

theorem mem_reps_labels_reduce (M : CoxeterMatrix (Fin 4)) (σ : Equiv.Perm (Fin 4)) :
    ∀ x ∈ labels (M.reduce.reindex σ), x ∈ reps := by
  have h : ∀ i j : Fin 4, i ≠ j → M.reduce.reindex σ i j ∈ reps := fun i j hij => by
    rw [reindex_apply, reduce_apply]
    have := reduceLabel_mem _ (M.off_diagonal _ _ (σ.symm.injective.ne hij))
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    simp only [reps, List.mem_cons, List.not_mem_nil, or_false]
    omega
  simp only [labels, List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact h _ _ (by decide)

/-! ### The certificate -/

/-- The normal forms of the label lists over `reps` of the irreducible diagrams with
`cc2Formula = 12`. They are relabellings of `C̃₃` (the first one) and of the six paths with three
even finite labels from `{4, 6}` (the others). -/
def extremal : List (List ℕ) :=
  [[4, 3, 2, 2, 2, 4], [4, 4, 2, 2, 2, 4], [4, 4, 2, 2, 4, 2], [6, 4, 2, 2, 2, 4],
    [6, 4, 2, 2, 2, 6], [6, 4, 2, 2, 4, 2], [6, 6, 2, 2, 2, 4], [6, 6, 2, 2, 2, 6],
    [6, 6, 2, 2, 4, 2], [6, 6, 2, 2, 6, 2]]

/-- The check performed on each label list in normal form: it is reducible, or its bound is at
most `11`, or it is extremal with bound `12`. The bound on `|π₀(Γ⁴)|` is only computed when
needed. -/
def check (L : List ℕ) : Bool :=
  reducibleB L || decide (termB L 1 + termB L 2 + termB L 3 ≤ 10) || decide (bound L ≤ 11) ||
    (decide (L ∈ extremal) && decide (bound L ≤ 12))

/-- The kernel-checked certificate over all `9786` label lists in normal form. -/
theorem check_normalList : normalList.all check = true := by decide +kernel

/-- Every irreducible Coxeter matrix on four generators has `cc2Formula ≤ 12`, and `≤ 11` unless
its reduced labels are a relabelling of one of the lists in `extremal`. -/
theorem cc2Formula_le (M : CoxeterMatrix (Fin 4)) (hM : M.IsIrreducible) :
    M.cc2Formula ≤ 12 ∧
      (12 ≤ M.cc2Formula → ∃ σ : Equiv.Perm (Fin 4), labels (M.reduce.reindex σ) ∈ extremal) := by
  obtain ⟨σ, hσ⟩ := exists_isNormal M.reduce
  have hP : ofList (labels (M.reduce.reindex σ)) = M.reduce.reindex σ := ofList_labels _
  have hcc : M.cc2Formula = (ofList (labels (M.reduce.reindex σ))).cc2Formula := by
    rw [hP, cc2Formula_reindex, cc2Formula_reduce]
  have hirr : (ofList (labels (M.reduce.reindex σ))).IsIrreducible := by
    rw [hP, isIrreducible_reindex_iff, isIrreducible_reduce_iff]
    exact hM
  have hmem := mem_normalList hσ (mem_reps_labels_reduce M σ)
  have hc := List.all_eq_true.1 check_normalList _ hmem
  have hb := cc2Formula_le_bound _ hirr
  have h4 : bound (labels (M.reduce.reindex σ)) ≤ termB (labels (M.reduce.reindex σ)) 1 +
      termB (labels (M.reduce.reindex σ)) 2 + termB (labels (M.reduce.reindex σ)) 3 + 1 := by
    unfold bound; split_ifs <;> omega
  simp only [check, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ((hc | hc) | hc) | ⟨hc, hc'⟩
  · exact absurd hirr (not_isIrreducible_of_reducibleB hc)
  · exact ⟨by omega, fun h => by omega⟩
  · exact ⟨by omega, fun h => by omega⟩
  · exact ⟨by omega, fun _ => ⟨σ, hc⟩⟩

end Rank4

end CoxeterMatrix
