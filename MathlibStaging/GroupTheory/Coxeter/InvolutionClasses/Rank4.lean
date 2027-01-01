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

/-- The label lists `[a, b, c, d, e, f]` over `reps` in normal form with given `a` and `b`. -/
def chunk (a b : ℕ) : List (List ℕ) :=
  (reps.filter (key · ≤ key b)).flatMap fun c => (reps.filter (key · ≤ key b)).flatMap fun d =>
    (reps.filter (key · ≤ key b)).flatMap fun e => (reps.filter (key · ≤ key a)).map fun f =>
      [a, b, c, d, e, f]

/-- All label lists over `reps` in normal form. -/
def normalList : List (List ℕ) :=
  reps.flatMap fun a => (reps.filter (key · ≤ key a)).flatMap fun b => chunk a b

theorem mem_normalList {L : List ℕ} (hL : IsNormal L) (hr : ∀ x ∈ L, x ∈ reps) :
    L ∈ normalList := by
  obtain ⟨a, b, c, d, e, f, rfl, hb, hc, hd, he, hf⟩ := hL
  simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true] at hr
  simp only [normalList, chunk, List.mem_flatMap, List.mem_filter, List.mem_map, decide_eq_true_eq]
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
  simp only [Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true, Fin.reduceEq,
    Equiv.swap_apply_of_ne_of_ne, one_ne_zero, hs 2 1, hs 3 1, Equiv.swap_apply_left]
    at f02 f03 f12 f13 f23 s03 s12 s13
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

/-! The kernel-checked certificate, split into `28` pieces by the first two labels. -/

theorem check_chunk_2_2 : (chunk 2 2).all check = true := by decide +kernel

theorem check_chunk_3_2 : (chunk 3 2).all check = true := by decide +kernel

theorem check_chunk_3_3 : (chunk 3 3).all check = true := by decide +kernel

theorem check_chunk_4_2 : (chunk 4 2).all check = true := by decide +kernel

theorem check_chunk_4_3 : (chunk 4 3).all check = true := by decide +kernel

theorem check_chunk_4_4 : (chunk 4 4).all check = true := by decide +kernel

theorem check_chunk_5_2 : (chunk 5 2).all check = true := by decide +kernel

theorem check_chunk_5_3 : (chunk 5 3).all check = true := by decide +kernel

theorem check_chunk_5_4 : (chunk 5 4).all check = true := by decide +kernel

theorem check_chunk_5_5 : (chunk 5 5).all check = true := by decide +kernel

theorem check_chunk_6_2 : (chunk 6 2).all check = true := by decide +kernel

theorem check_chunk_6_3 : (chunk 6 3).all check = true := by decide +kernel

theorem check_chunk_6_4 : (chunk 6 4).all check = true := by decide +kernel

theorem check_chunk_6_5 : (chunk 6 5).all check = true := by decide +kernel

theorem check_chunk_6_6 : (chunk 6 6).all check = true := by decide +kernel

theorem check_chunk_7_2 : (chunk 7 2).all check = true := by decide +kernel

theorem check_chunk_7_3 : (chunk 7 3).all check = true := by decide +kernel

theorem check_chunk_7_4 : (chunk 7 4).all check = true := by decide +kernel

theorem check_chunk_7_5 : (chunk 7 5).all check = true := by decide +kernel

theorem check_chunk_7_6 : (chunk 7 6).all check = true := by decide +kernel

theorem check_chunk_7_7 : (chunk 7 7).all check = true := by decide +kernel

theorem check_chunk_inf_2 : (chunk 0 2).all check = true := by decide +kernel

theorem check_chunk_inf_3 : (chunk 0 3).all check = true := by decide +kernel

theorem check_chunk_inf_4 : (chunk 0 4).all check = true := by decide +kernel

theorem check_chunk_inf_5 : (chunk 0 5).all check = true := by decide +kernel

theorem check_chunk_inf_6 : (chunk 0 6).all check = true := by decide +kernel

theorem check_chunk_inf_7 : (chunk 0 7).all check = true := by decide +kernel

theorem check_chunk_inf_inf : (chunk 0 0).all check = true := by decide +kernel

theorem check_chunk (a : ℕ) (ha : a ∈ reps) (b : ℕ) (hb : b ∈ reps) (hab : key b ≤ key a) :
    (chunk a b).all check = true := by
  simp only [reps, List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first
    | exact absurd hab (by decide)
    | simp only [check_chunk_2_2, check_chunk_3_2, check_chunk_3_3, check_chunk_4_2,
      check_chunk_4_3, check_chunk_4_4, check_chunk_5_2, check_chunk_5_3, check_chunk_5_4,
      check_chunk_5_5, check_chunk_6_2, check_chunk_6_3, check_chunk_6_4, check_chunk_6_5,
      check_chunk_6_6, check_chunk_7_2, check_chunk_7_3, check_chunk_7_4, check_chunk_7_5,
      check_chunk_7_6, check_chunk_7_7, check_chunk_inf_2, check_chunk_inf_3, check_chunk_inf_4,
      check_chunk_inf_5, check_chunk_inf_6, check_chunk_inf_7, check_chunk_inf_inf]

/-- The kernel-checked certificate over all `9786` label lists in normal form. -/
theorem check_normalList : normalList.all check = true := by
  rw [List.all_eq_true]
  intro L hL
  simp only [normalList, List.mem_flatMap, List.mem_filter, decide_eq_true_eq] at hL
  obtain ⟨a, ha, b, ⟨hb, hab⟩, hL⟩ := hL
  exact List.all_eq_true.1 (check_chunk a ha b hb hab) L hL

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

/-! ### Extremal diagrams -/

theorem card_vertices_eq (L : List ℕ) (k : ℕ) (hk : k ∈ ({1, 2, 3} : Finset ℕ)) :
    Nat.card {J : Finset (Fin 4) // J.card = k ∧ (ofList L).IsCentral J} =
      ((subsets k).filter (centralB L)).length := by
  obtain ⟨hlen, hnd, hinj, hsurj⟩ := subsets_spec k hk
  have hk3 : k ≤ 3 ∧ 1 ≤ k := by simp at hk; omega
  refine card_subtype_eq_length (subsets k) hnd List.toFinset hinj _ _ (fun J hJ => hsurj J hJ.1)
    fun b hb => ?_
  obtain ⟨hbn, hbl⟩ := hlen b hb
  rw [← isCentral_iff_centralB L b hbn (by omega) (by omega), List.toFinset_card_of_nodup hbn, hbl]
  simp

theorem oddGraph_not_adj_of_forall_not_odd {B : Type*} [DecidableEq B] (M : CoxeterMatrix B)
    (h : ∀ l m, l ≠ m → ¬Odd (M l m)) (k : ℕ) (v w) : ¬(M.oddGraph k).Adj v w := by
  rintro ⟨l, hl, m, -, -, hmJ, -, ho, -⟩
  exact h l m (fun h' => hmJ (h' ▸ hl)) ho

theorem oddGraph_not_adj_of_two_le {B : Type*} [DecidableEq B] (M : CoxeterMatrix B)
    (h : ∀ l m y, l ≠ m → Odd (M l m) → y ≠ l → y ≠ m → ¬(M l y = 2 ∧ M m y = 2)) {k : ℕ}
    (hk : 2 ≤ k) (v w) : ¬(M.oddGraph k).Adj v w := by
  rintro ⟨l, hl, m, -, -, hmJ, -, ho, hy⟩
  have hcard : 1 ≤ (v.val.erase l).card := by
    rw [Finset.card_erase_of_mem hl, v.property.1]; omega
  obtain ⟨y, hy'⟩ := Finset.card_pos.1 hcard
  exact h l m y (fun h' => hmJ (h' ▸ hl)) ho (Finset.ne_of_mem_erase hy')
    (fun h' => hmJ (h' ▸ Finset.mem_of_mem_erase hy'))
    (hy y hy')

theorem cc2Formula_ge (L : List ℕ) : Nat.card ((ofList L).oddGraph 1).ConnectedComponent +
    Nat.card ((ofList L).oddGraph 2).ConnectedComponent +
    Nat.card ((ofList L).oddGraph 3).ConnectedComponent ≤ (ofList L).cc2Formula := by
  rw [cc2Formula, Fintype.card_fin, show Finset.Icc 1 4 = {1, 2, 3, 4} from by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  omega

/-- The extremal diagrams without odd labels: all odd graphs are edgeless. -/
theorem twelve_le_cc2Formula_of_even (L : List ℕ) (h : ∀ l m : Fin 4, l ≠ m → ¬Odd (lab L l m))
    (h12 : ((subsets 1).filter (centralB L)).length + ((subsets 2).filter (centralB L)).length +
      ((subsets 3).filter (centralB L)).length = 12) : 12 ≤ (ofList L).cc2Formula := by
  have h' : ∀ l m, l ≠ m → ¬Odd ((ofList L) l m) := h
  refine le_trans ?_ (cc2Formula_ge L)
  rw [SimpleGraph.card_connectedComponent_eq_of_forall_not_adj _
      (oddGraph_not_adj_of_forall_not_odd _ h' 1),
    SimpleGraph.card_connectedComponent_eq_of_forall_not_adj _
      (oddGraph_not_adj_of_forall_not_odd _ h' 2),
    SimpleGraph.card_connectedComponent_eq_of_forall_not_adj _
      (oddGraph_not_adj_of_forall_not_odd _ h' 3),
    card_vertices_eq L 1 (by simp), card_vertices_eq L 2 (by simp), card_vertices_eq L 3 (by simp)]
  omega

/-- `C̃₃`, in the normal form `[4, 3, 2, 2, 2, 4]` (the path `1 — 0 — 2 — 3` with labels
`4, 3, 4`), has `cc2Formula ≥ 3 + 5 + 4`. -/
theorem twelve_le_cc2Formula_C3 : 12 ≤ (ofList [4, 3, 2, 2, 2, 4]).cc2Formula := by
  set L := [4, 3, 2, 2, 2, 4]
  have hodd : ∀ l m : Fin 4, l ≠ m → Odd (lab L l m) → (l = 0 ∧ m = 2) ∨ (l = 2 ∧ m = 0) := by
    decide
  have hcomm : ∀ l m y : Fin 4, l ≠ m → Odd (lab L l m) → y ≠ l → y ≠ m →
      ¬(lab L l y = 2 ∧ lab L m y = 2) := by decide
  refine le_trans ?_ (cc2Formula_ge L)
  rw [SimpleGraph.card_connectedComponent_eq_of_forall_not_adj _
      (oddGraph_not_adj_of_two_le _ hcomm (k := 2) (by norm_num)),
    SimpleGraph.card_connectedComponent_eq_of_forall_not_adj _
      (oddGraph_not_adj_of_two_le _ hcomm (k := 3) (by norm_num)),
    card_vertices_eq L 2 (by simp), card_vertices_eq L 3 (by simp)]
  -- `Γ¹`: the only edge joins `{0}` and `{2}`.
  let c : {J : Finset (Fin 4) // J.card = 1 ∧ (ofList L).IsCentral J} → ℕ :=
    fun v => if (2 : Fin 4) ∈ v.val then 1 else mask v.val
  have hc : ∀ v w, ((ofList L).oddGraph 1).Adj v w → c v = c w := by
    rintro v w ⟨l, hl, m, hm, hlw, hmv, -, ho, -⟩
    have hlm : l ≠ m := fun h' => hmv (h' ▸ hl)
    have hv : v.val = {l} := Finset.eq_singleton_iff_unique_mem.2 ⟨hl, fun x hx => by
      have := Finset.card_le_one.1 v.property.1.le x hx l hl; exact this⟩
    have hw : w.val = {m} := Finset.eq_singleton_iff_unique_mem.2 ⟨hm, fun x hx => by
      have := Finset.card_le_one.1 w.property.1.le x hx m hm; exact this⟩
    simp only [c, hv, hw]
    rcases hodd l m hlm ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hv : ∀ i : Fin 4, ({i} : Finset (Fin 4)).card = 1 ∧ (ofList L).IsCentral
      (({i} : Finset (Fin 4)) : Set (Fin 4)) := fun i => ⟨by simp, by
    simpa using (ofList L).isCentral_singleton i⟩
  have hsub : ({1, 2, 8} : Set ℕ) ⊆ Set.range c := by
    rintro x (rfl | rfl | rfl)
    · exact ⟨⟨{0}, hv 0⟩, by simp [c, mask]⟩
    · exact ⟨⟨{1}, hv 1⟩, by simp [c, mask]⟩
    · exact ⟨⟨{3}, hv 3⟩, by simp [c, mask]⟩
  have h3 : 3 ≤ Nat.card (Set.range c) := by
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_eq_three.2 ⟨1, 2, 8, by decide, by decide, by decide, rfl⟩] at this
    exact this
  have := ((ofList L).oddGraph 1).card_range_le_card_connectedComponent c hc
  have hcount : ((subsets 2).filter (centralB L)).length = 5 ∧
      ((subsets 3).filter (centralB L)).length = 4 := by decide
  omega

theorem twelve_le_cc2Formula_of_mem_extremal {L : List ℕ} (hL : L ∈ extremal) :
    12 ≤ (ofList L).cc2Formula := by
  simp only [extremal, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact twelve_le_cc2Formula_C3
  all_goals exact twelve_le_cc2Formula_of_even _ (by decide) (by decide)

/-- The extremal diagrams are not spherical, i.e. (by Coxeter's classification) their Coxeter
groups are infinite. -/
theorem not_isSpherical_of_mem_extremal {L : List ℕ} (hL : L ∈ extremal)
    (hirr : (ofList L).IsIrreducible) : ¬(ofList L).IsSpherical Set.univ := by
  intro h
  have := h.four_le_countThree (ofList L) (by simp) hirr
  simp only [extremal, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> revert this <;>
    decide

/-! ### Main results -/

theorem cc2Formula_eq_ofList (M : CoxeterMatrix (Fin 4)) (σ : Equiv.Perm (Fin 4)) :
    M.cc2Formula = (ofList (labels (M.reduce.reindex σ))).cc2Formula := by
  rw [ofList_labels, cc2Formula_reindex, cc2Formula_reduce]

/-- **The maximal value of `cc2Formula` in rank four.** An irreducible Coxeter matrix on four
generators has `cc2Formula = 12` if and only if, after reducing its labels to `{2, …, 7, ∞}`, it is
a relabelling of one of the diagrams in `extremal`; otherwise `cc2Formula ≤ 11`. -/
theorem cc2Formula_eq_twelve_iff (M : CoxeterMatrix (Fin 4)) (hM : M.IsIrreducible) :
    M.cc2Formula = 12 ↔ ∃ σ : Equiv.Perm (Fin 4), labels (M.reduce.reindex σ) ∈ extremal := by
  refine ⟨fun h => (cc2Formula_le M hM).2 h.ge, fun ⟨σ, hσ⟩ => ?_⟩
  refine le_antisymm (cc2Formula_le M hM).1 ?_
  rw [cc2Formula_eq_ofList M σ]
  exact twelve_le_cc2Formula_of_mem_extremal hσ

theorem isIrreducible_of_reach {B : Type*} (M : CoxeterMatrix B) (i : B)
    (h : ∀ j, Relation.ReflTransGen (M.AdjIn Set.univ) i j) : M.IsIrreducible := by
  have hsymm : ∀ a b, M.AdjIn Set.univ a b → M.AdjIn Set.univ b a := fun a b h =>
    ⟨h.2.1, h.1, h.2.2.1.symm, by rw [M.symmetric]; exact h.2.2.2⟩
  have hrev : ∀ {a b}, Relation.ReflTransGen (M.AdjIn Set.univ) a b →
      Relation.ReflTransGen (M.AdjIn Set.univ) b a := fun hab => by
    induction hab with
    | refl => exact .refl
    | tail _ hbc ih => exact (Relation.ReflTransGen.single (hsymm _ _ hbc)).trans ih
  intro a b
  exact (hrev (h a)).trans (h b)

/-- The affine diagram `C̃₃` (the path `1 — 0 — 2 — 3` with labels `4, 3, 4`). -/
theorem isIrreducible_C3 : (ofList [4, 3, 2, 2, 2, 4]).IsIrreducible := by
  have a01 : (ofList [4, 3, 2, 2, 2, 4]).AdjIn Set.univ 0 1 :=
    ⟨trivial, trivial, by decide, by decide⟩
  have a02 : (ofList [4, 3, 2, 2, 2, 4]).AdjIn Set.univ 0 2 :=
    ⟨trivial, trivial, by decide, by decide⟩
  have a23 : (ofList [4, 3, 2, 2, 2, 4]).AdjIn Set.univ 2 3 :=
    ⟨trivial, trivial, by decide, by decide⟩
  refine isIrreducible_of_reach _ 0 fun j => ?_
  fin_cases j
  · exact .refl
  · exact .single a01
  · exact .single a02
  · exact (Relation.ReflTransGen.single a02).tail a23

/-- The bound `12` is attained by an infinite irreducible Coxeter group: `C̃₃`. -/
theorem cc2Formula_C3 : (ofList [4, 3, 2, 2, 2, 4]).cc2Formula = 12 :=
  le_antisymm (cc2Formula_le _ isIrreducible_C3).1 twelve_le_cc2Formula_C3

theorem not_isSpherical_C3 : ¬(ofList [4, 3, 2, 2, 2, 4]).IsSpherical Set.univ :=
  not_isSpherical_of_mem_extremal (by simp [extremal]) isIrreducible_C3

/-- **Involution classes in rank four**, assuming the counting formula of Reimann, Santos Rêgo,
Schwer and Varghese (`CoxeterMatrix.CountingFormula`):
1. every irreducible Coxeter group of rank four has at most `12` conjugacy classes of involutions;
2. exactly `12` iff the diagram, with labels reduced to `{2, …, 7, ∞}`, is a relabelling of one
   in `extremal` (`C̃₃` or a path with three even finite labels);
3. `C̃₃` attains `12` and is not spherical, hence (Coxeter) infinite.

So the maximal number of involution classes of an infinite irreducible Coxeter group of rank four
is `f(4) = 12`. -/
theorem involutionClassCount_rank_four (hC4 : CountingFormula) :
    (∀ M : CoxeterMatrix (Fin 4), M.IsIrreducible → M.involutionClassCount ≤ 12) ∧
    (∀ M : CoxeterMatrix (Fin 4), M.IsIrreducible → (M.involutionClassCount = 12 ↔
      ∃ σ : Equiv.Perm (Fin 4), labels (M.reduce.reindex σ) ∈ extremal)) ∧
    (ofList [4, 3, 2, 2, 2, 4]).IsIrreducible ∧ ¬(ofList [4, 3, 2, 2, 2, 4]).IsSpherical Set.univ ∧
      (ofList [4, 3, 2, 2, 2, 4]).involutionClassCount = 12 := by
  refine ⟨fun M hM => ?_, fun M hM => ?_, isIrreducible_C3, not_isSpherical_C3, ?_⟩
  · rw [hC4]; exact (cc2Formula_le M hM).1
  · rw [hC4]; exact cc2Formula_eq_twelve_iff M hM
  · rw [hC4]; exact cc2Formula_C3

end Rank4

end CoxeterMatrix
