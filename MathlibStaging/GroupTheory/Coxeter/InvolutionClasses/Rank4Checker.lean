/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.GroupTheory.Coxeter.InvolutionClasses.SmallSubsets
public import MathlibStaging.GroupTheory.Coxeter.InvolutionClasses.Components

/-!
# A checker for `cc2Formula` in rank four

A Coxeter matrix on four generators is given by the list `[m₀₁, m₀₂, m₀₃, m₁₂, m₁₃, m₂₃]` of its
labels (`CoxeterMatrix.Rank4.ofList`). For such a list we define a cheap Boolean upper bound
`CoxeterMatrix.Rank4.bound` for `cc2Formula` and prove it correct
(`CoxeterMatrix.Rank4.cc2Formula_le_bound`). For `k ≤ 3` the bound on `|π₀(Γ^k)|` is the number of
vertices of `Γ^k` without an odd-adjacent neighbour of smaller binary code
(`SimpleGraph.card_connectedComponent_le`), where central subsets of at most three generators are
recognised by `CoxeterMatrix.isCentral_pair_iff` and `CoxeterMatrix.isCentral_triple_iff`. For
`k = 4` the bound is `1` if at least two edges are labelled `3`, and `0` otherwise
(`CoxeterMatrix.IsCentral.four_le_countThree`).
-/

@[expose] public section

namespace CoxeterMatrix

namespace Rank4

/-! ### Coxeter matrices on four generators from label lists -/

/-- The position of the edge `{i, j}` in the list `[m₀₁, m₀₂, m₀₃, m₁₂, m₁₃, m₂₃]`. -/
def edgeIdx (i j : ℕ) : ℕ :=
  match min i j, max i j with
  | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2 | 1, 2 => 3 | 1, 3 => 4 | 2, 3 => 5 | _, _ => 6

/-- The label of the edge `{i, j}` in the label list `L` (with `1` replaced by `2`). -/
def lab (L : List ℕ) (i j : ℕ) : ℕ :=
  if i = j then 1 else
    let a := L.getD (edgeIdx i j) 2
    if a = 1 then 2 else a

theorem lab_comm (L : List ℕ) (i j : ℕ) : lab L i j = lab L j i := by
  unfold lab edgeIdx
  rw [min_comm, max_comm]
  by_cases h : i = j
  · subst h; rfl
  · simp [h, Ne.symm h]

theorem lab_ne_one (L : List ℕ) {i j : ℕ} (h : i ≠ j) : lab L i j ≠ 1 := by
  unfold lab
  simp only [h, ite_false]
  split_ifs <;> omega

/-- The Coxeter matrix on four generators with labels `L = [m₀₁, m₀₂, m₀₃, m₁₂, m₁₃, m₂₃]`. -/
def ofList (L : List ℕ) : CoxeterMatrix (Fin 4) where
  M := Matrix.of fun i j => lab L i j
  isSymm := by ext i j; simp [lab_comm]
  diagonal i := by simp [lab]
  off_diagonal i j h := lab_ne_one L (Fin.val_injective.ne h)

@[simp]
theorem ofList_apply (L : List ℕ) (i j : Fin 4) : ofList L i j = lab L i j := rfl

/-- The label list of a Coxeter matrix on four generators. -/
def labels (M : CoxeterMatrix (Fin 4)) : List ℕ := [M 0 1, M 0 2, M 0 3, M 1 2, M 1 3, M 2 3]

theorem ofList_labels (M : CoxeterMatrix (Fin 4)) : ofList (labels M) = M := by
  ext i j
  have h1 : ∀ i j : Fin 4, i ≠ j → M i j ≠ 1 := M.off_diagonal
  have hs := M.symmetric
  fin_cases i <;> fin_cases j <;> simp_all [labels, lab, edgeIdx, hs 1 0, hs 2 0, hs 3 0, hs 2 1,
    hs 3 1, hs 3 2]

/-! ### Recognising central subsets -/

/-- `{a, b}` with label `x` is central: `x = 2` or `x` even and finite. -/
def pairB (x : ℕ) : Bool := x == 2 || (x != 0 && x % 2 == 0)

/-- The central subsets with at most three elements, given as lists without repetitions. -/
def centralB (L : List ℕ) : List (Fin 4) → Bool
  | [_] => true
  | [a, b] => pairB (lab L a b)
  | [a, b, c] => decide (Central3 (lab L a b) (lab L a c) (lab L b c))
  | _ => false

theorem pairB_iff (x : ℕ) : pairB x = true ↔ x = 2 ∨ (x ≠ 0 ∧ Even x) := by
  simp [pairB, Nat.even_iff]

theorem isCentral_iff_centralB (L : List ℕ) (J : List (Fin 4)) (hJ : J.Nodup)
    (h1 : 1 ≤ J.length) (h3 : J.length ≤ 3) :
    (ofList L).IsCentral (J.toFinset : Set (Fin 4)) ↔ centralB L J = true := by
  match J, hJ, h1, h3 with
  | [a], _, _, _ =>
    simpa [centralB] using (ofList L).isCentral_singleton a
  | [a, b], hJ, _, _ =>
    have hab : a ≠ b := by simpa using hJ
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.coe_insert,
      Finset.coe_singleton, centralB, pairB_iff]
    exact (ofList L).isCentral_pair_iff hab
  | [a, b, c], hJ, _, _ =>
    have h : a ≠ b ∧ a ≠ c ∧ b ≠ c := by simp at hJ; tauto
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.coe_insert,
      Finset.coe_singleton, centralB, decide_eq_true_eq]
    exact (ofList L).isCentral_triple_iff h.1 h.2.1 h.2.2

/-! ### Smaller neighbours in the odd graphs -/

/-- The binary code `∑_{i ∈ J} 2^i` of a set of generators. -/
def mask (J : Finset (Fin 4)) : ℕ := ∑ i ∈ J, 2 ^ (i : ℕ)

theorem mask_injective : Function.Injective mask := by
  unfold Function.Injective
  decide

theorem mask_insert_erase_lt_iff {J : Finset (Fin 4)} {l m : Fin 4} (hl : l ∈ J) (hm : m ∉ J) :
    mask (insert m (J.erase l)) < mask J ↔ m < l := by
  have hm' : m ∉ J.erase l := fun h => hm (Finset.mem_of_mem_erase h)
  rw [mask, mask, Finset.sum_insert hm', ← Finset.add_sum_erase J _ hl, Fin.lt_def]
  rw [Nat.add_lt_add_iff_right, Nat.pow_lt_pow_iff_right (by norm_num)]

/-- A vertex `J` of `Γ^k` has an odd-adjacent neighbour with smaller code iff it has one of the form
`(J \ {l}) ∪ {m}` with `m < l`. -/
theorem exists_adj_mask_lt_iff (M : CoxeterMatrix (Fin 4)) {k : ℕ}
    (v : {J : Finset (Fin 4) // J.card = k ∧ M.IsCentral J}) :
    (∃ w, (M.oddGraph k).Adj w v ∧ mask w.val < mask v.val) ↔
      ∃ l ∈ v.val, ∃ m ∉ v.val, m < l ∧ M.IsCentral (insert m (v.val.erase l) : Finset (Fin 4)) ∧
        Odd (M l m) ∧ ∀ y ∈ v.val.erase l, M l y = 2 ∧ M m y = 2 := by
  constructor
  · rintro ⟨w, hw, hlt⟩
    obtain ⟨l, hl, m, hm, hK, ho, hy⟩ := (M.oddAdj_iff_exists _ _).1 (M.oddAdj_symm hw)
    refine ⟨l, hl, m, hm, ?_, ?_, ho, hy⟩
    · rw [hK] at hlt
      exact (mask_insert_erase_lt_iff hl hm).1 hlt
    · rw [← hK]; exact w.property.2
  · rintro ⟨l, hl, m, hm, hlt, hc, ho, hy⟩
    have hm' : m ∉ v.val.erase l := fun h => hm (Finset.mem_of_mem_erase h)
    have hcard : (insert m (v.val.erase l)).card = k := by
      rw [Finset.card_insert_of_notMem hm', Finset.card_erase_of_mem hl, v.property.1]
      have : 0 < k := v.property.1 ▸ Finset.card_pos.2 ⟨l, hl⟩
      omega
    refine ⟨⟨insert m (v.val.erase l), hcard, hc⟩, ?_, (mask_insert_erase_lt_iff hl hm).2 hlt⟩
    exact M.oddAdj_symm ((M.oddAdj_iff_exists _ _).2 ⟨l, hl, m, hm, rfl, ho, hy⟩)

/-- The generators as a list. -/
def univList : List (Fin 4) := [0, 1, 2, 3]

/-- The label `x` is odd (and finite). -/
def oddB (x : ℕ) : Bool := x % 2 == 1

/-- `J` has an odd-adjacent neighbour `(J \ {l}) ∪ {m}` with `m < l` in the odd graph. -/
def hasSmallerB (L : List ℕ) (J : List (Fin 4)) : Bool :=
  J.any fun l => univList.any fun m =>
    decide (m ∉ J) && decide (m < l) && oddB (lab L l m) &&
      (J.erase l).all (fun y => lab L l y == 2 && lab L m y == 2) && centralB L (m :: J.erase l)

theorem toFinset_erase {J : List (Fin 4)} (hJ : J.Nodup) (l : Fin 4) :
    (J.erase l).toFinset = J.toFinset.erase l := by
  ext y
  simp [hJ.mem_erase_iff]

theorem hasSmallerB_iff (L : List ℕ) (J : List (Fin 4)) (hJ : J.Nodup) (h1 : 1 ≤ J.length)
    (h3 : J.length ≤ 3) :
    hasSmallerB L J = true ↔ ∃ l ∈ J.toFinset, ∃ m ∉ J.toFinset, m < l ∧
      (ofList L).IsCentral (insert m (J.toFinset.erase l) : Finset (Fin 4)) ∧
        Odd ((ofList L) l m) ∧
          ∀ y ∈ J.toFinset.erase l, (ofList L) l y = 2 ∧ (ofList L) m y = 2 := by
  simp only [hasSmallerB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq, List.mem_toFinset, ofList_apply]
  refine exists_congr fun l => ?_
  constructor
  · rintro ⟨hl, m, -, ⟨⟨⟨⟨hmJ, hlt⟩, ho⟩, hy⟩, hc⟩⟩
    refine ⟨hl, m, hmJ, hlt, ?_, by simpa [oddB, Nat.odd_iff] using ho, fun y hy' => ?_⟩
    · have hnd : (m :: J.erase l).Nodup :=
        List.nodup_cons.2 ⟨fun h => hmJ (List.mem_of_mem_erase h), hJ.erase l⟩
      have := (isCentral_iff_centralB L _ hnd (by simp) (by
        simp [List.length_erase_of_mem hl]; omega)).2 hc
      simpa [toFinset_erase hJ] using this
    · exact hy y (by simpa [hJ.mem_erase_iff, and_comm] using hy')
  · rintro ⟨hl, m, hmJ, hlt, hc, ho, hy⟩
    refine ⟨hl, m, by simp [univList]; omega, ⟨⟨⟨⟨hmJ, hlt⟩,
      by simpa [oddB, Nat.odd_iff] using ho⟩,
      fun y hy' => hy y (by simpa [hJ.mem_erase_iff, and_comm] using hy')⟩, ?_⟩⟩
    have hnd : (m :: J.erase l).Nodup :=
      List.nodup_cons.2 ⟨fun h => hmJ (List.mem_of_mem_erase h), hJ.erase l⟩
    refine (isCentral_iff_centralB L _ hnd (by simp) (by
      simp [List.length_erase_of_mem hl]; omega)).1 ?_
    simpa [toFinset_erase hJ] using hc

/-! ### The bound -/

/-- The `k`-element subsets of `{0, 1, 2, 3}`, for `k = 1, 2, 3`. -/
def subsets : ℕ → List (List (Fin 4))
  | 1 => [[0], [1], [2], [3]]
  | 2 => [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]]
  | 3 => [[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]]
  | _ => []

theorem subsets_spec (k : ℕ) (hk : k ∈ ({1, 2, 3} : Finset ℕ)) :
    (∀ b ∈ subsets k, b.Nodup ∧ b.length = k) ∧ (subsets k).Nodup ∧
      (∀ b ∈ subsets k, ∀ b' ∈ subsets k, b.toFinset = b'.toFinset → b = b') ∧
      ∀ J : Finset (Fin 4), J.card = k → ∃ b ∈ subsets k, b.toFinset = J := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl <;> decide

/-- The number of vertices of `Γ^k` without a smaller odd-adjacent neighbour, `k = 1, 2, 3`. -/
def termB (L : List ℕ) (k : ℕ) : ℕ :=
  ((subsets k).filter fun J => centralB L J && !hasSmallerB L J).length

theorem card_subtype_eq_length {α β : Type*} (S : List β) (hS : S.Nodup) (f : β → α)
    (hf : ∀ b ∈ S, ∀ b' ∈ S, f b = f b' → b = b') (P : α → Prop) (Q : β → Bool)
    (hsurj : ∀ a, P a → ∃ b ∈ S, f b = a) (hPQ : ∀ b ∈ S, P (f b) ↔ Q b = true) :
    Nat.card {a // P a} = (S.filter Q).length := by
  classical
  have e : {b // b ∈ S.filter Q} ≃ {a // P a} := Equiv.ofBijective
    (fun b => ⟨f b.val, (hPQ b.val (List.mem_of_mem_filter b.property)).2
      (List.mem_filter.1 b.property).2⟩)
    ⟨fun b b' h => Subtype.ext (hf _ (List.mem_of_mem_filter b.property) _
      (List.mem_of_mem_filter b'.property) (congrArg Subtype.val h)), fun a => by
        obtain ⟨b, hb, hfb⟩ := hsurj a.val a.property
        exact ⟨⟨b, List.mem_filter.2 ⟨hb, (hPQ b hb).1 (hfb ▸ a.property)⟩⟩, Subtype.ext hfb⟩⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_congr
      (Equiv.subtypeEquivRight fun b => (List.mem_toFinset (l := S.filter Q)).symm),
    Fintype.card_coe, List.toFinset_card_of_nodup (hS.filter _)]

theorem card_connectedComponent_oddGraph_le (L : List ℕ) (k : ℕ)
    (hk : k ∈ ({1, 2, 3} : Finset ℕ)) :
    Nat.card ((ofList L).oddGraph k).ConnectedComponent ≤ termB L k := by
  classical
  obtain ⟨hlen, hnd, hinj, hsurj⟩ := subsets_spec k hk
  have hk3 : k ≤ 3 ∧ 1 ≤ k := by simp at hk; omega
  refine ((ofList L).oddGraph k).card_connectedComponent_le (fun v => mask v.val)
    (fun v w h => Subtype.ext (mask_injective h)) |>.trans_eq ?_
  let P : Finset (Fin 4) → Prop := fun J => J.card = k ∧ (ofList L).IsCentral (J : Set (Fin 4)) ∧
    ¬∃ l ∈ J, ∃ m ∉ J, m < l ∧ (ofList L).IsCentral (insert m (J.erase l) : Finset (Fin 4)) ∧
      Odd ((ofList L) l m) ∧ ∀ y ∈ J.erase l, (ofList L) l y = 2 ∧ (ofList L) m y = 2
  have e : {v // ∀ w, ((ofList L).oddGraph k).Adj w v → mask v.val < mask w.val} ≃ {J // P J} :=
    { toFun := fun v => ⟨v.val.val, v.val.property.1, v.val.property.2, fun h => by
        obtain ⟨w, hw, hlt⟩ := ((exists_adj_mask_lt_iff (ofList L) v.val).2 h)
        exact absurd (v.property w hw) (by omega)⟩
      invFun := fun J => ⟨⟨J.val, J.property.1, J.property.2.1⟩, fun w hw => by
        by_contra hlt
        have hlt0 : ¬ mask J.val < mask w.val := hlt
        have hlt' : mask w.val < mask J.val := by
          have hne : mask w.val ≠ mask J.val := fun h => (((ofList L).oddGraph k).ne_of_adj hw)
            (Subtype.ext (mask_injective h))
          omega
        exact J.property.2.2 ((exists_adj_mask_lt_iff (ofList L)
          ⟨J.val, J.property.1, J.property.2.1⟩).1 ⟨w, hw, hlt'⟩)⟩
      left_inv := fun v => rfl
      right_inv := fun J => rfl }
  rw [Nat.card_congr e]
  refine card_subtype_eq_length (subsets k) hnd List.toFinset hinj P _ (fun J hJ => hsurj J hJ.1)
    fun b hb => ?_
  obtain ⟨hbn, hbl⟩ := hlen b hb
  simp only [P, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    ← isCentral_iff_centralB L b hbn (by omega) (by omega), List.toFinset_card_of_nodup hbn, hbl,
    true_and]
  rw [← Bool.not_eq_true, hasSmallerB_iff L b hbn (by omega) (by omega)]

/-- The vertex set of `Γ^4` is empty unless at least two edges are labelled `3`. -/
theorem card_connectedComponent_oddGraph_four_le (L : List ℕ) (hirr : (ofList L).IsIrreducible) :
    Nat.card ((ofList L).oddGraph 4).ConnectedComponent ≤
      if 4 ≤ (ofList L).countThree then 1 else 0 := by
  have hsub : ∀ v w : {J : Finset (Fin 4) // J.card = 4 ∧ (ofList L).IsCentral J}, v = w :=
    fun v w => Subtype.ext ((Finset.card_eq_iff_eq_univ _).1 v.property.1 |>.trans
      ((Finset.card_eq_iff_eq_univ _).1 w.property.1).symm)
  have hle : Nat.card ((ofList L).oddGraph 4).ConnectedComponent ≤ 1 := by
    exact Finite.card_le_one_iff_subsingleton.2
      ⟨fun c d => c.ind fun v => d.ind fun w => by rw [hsub v w]⟩
  split_ifs with h
  · exact hle
  · have : IsEmpty {J : Finset (Fin 4) // J.card = 4 ∧ (ofList L).IsCentral J} := ⟨fun v => by
      have hv : v.val = Finset.univ := (Finset.card_eq_iff_eq_univ _).1 v.property.1
      have := v.property.2
      rw [hv, Finset.coe_univ] at this
      exact h (IsCentral.four_le_countThree (ofList L) (by simp) hirr this)⟩
    simp

/-- The certificate bound for `cc2Formula` of an irreducible Coxeter matrix on four generators. -/
def bound (L : List ℕ) : ℕ :=
  termB L 1 + termB L 2 + termB L 3 + if 4 ≤ (ofList L).countThree then 1 else 0

theorem cc2Formula_le_bound (L : List ℕ) (hirr : (ofList L).IsIrreducible) :
    (ofList L).cc2Formula ≤ bound L := by
  rw [cc2Formula, Fintype.card_fin, show Finset.Icc 1 4 = {1, 2, 3, 4} from by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, bound]
  have := card_connectedComponent_oddGraph_le L 1 (by simp)
  have := card_connectedComponent_oddGraph_le L 2 (by simp)
  have := card_connectedComponent_oddGraph_le L 3 (by simp)
  have := card_connectedComponent_oddGraph_four_le L hirr
  omega

end Rank4

end CoxeterMatrix
