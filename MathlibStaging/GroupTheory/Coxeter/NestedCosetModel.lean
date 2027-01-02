/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.GroupTheory.Coxeter.FiniteModel
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Nested coset models of finite Coxeter groups

A `CoxeterMatrix.CosetModel` lists normal words of all elements of a parabolic subgroup `P`,
with a rewriting certificate for each of them and each simple reflection of `P`; for E₆ (of order
51840) even the largest parabolic subgroups are too large for this. A *nested coset model*
(`CoxeterMatrix.NestedCosetModel`) uses a chain of parabolic subgroups
`W = P_m ⊃ P_{m-1} ⊃ ⋯ ⊃ P_0 = 1` instead. Level `i` of the chain (`CoxeterMatrix.CosetLevel`,
listed from the top) consists of

* the letters `pl` of the smaller subgroup (the letters of the larger one are those of the level
  above, or all letters at the top);
* words `cw c` of `nc` representatives of the cosets of the smaller subgroup in the larger one,
  with rewriting certificates turning `cw c ++ [j]` (for every letter `j` of the larger subgroup)
  into `cw c'` or `[k] ++ cw c'` with `k` a letter of the smaller subgroup (as in Deodhar's lemma
  for minimal coset representatives);
* a point `x₀` of a permutation representation, fixed by the smaller subgroup, such that the
  points `(cw c)⁻¹ x₀` are distinct.

Then every element is a product `cw c₀ * cw c₁ * ⋯` (bottom level first), so the group has at most
`∏ nc` elements, and a permutation representation `genPerm` satisfying the Coxeter relations is
faithful: the point `x₀` of the top level determines the last coset, and so on. The number of
rewriting certificates is `Σ nc · (number of letters)`, which for E₆ is 564.

## Main definitions

* `CoxeterMatrix.CosetLevel`, `CoxeterMatrix.NestedCosetModel`: the data.
* `CoxeterMatrix.NestedCosetModel.Valid`: the checks.
* `CoxeterMatrix.NestedCosetModel.perm`: the homomorphism `cs.lift` to `Equiv.Perm (Fin d)`.

## Main results

* `CoxeterMatrix.NestedCosetModel.exists_elem_eq`: every element is `elem cs P.levels ix`.
* `CoxeterMatrix.NestedCosetModel.finite`, `CoxeterMatrix.NestedCosetModel.card_le`: the group is
  finite, of order at most `∏ nc`.
* `CoxeterMatrix.NestedCosetModel.perm_injective`: the permutation representation is faithful.
-/

@[expose] public section

namespace CoxeterMatrix

/-- A level of a nested coset model, see the module docstring. -/
structure CosetLevel where
  /-- The letters of the smaller parabolic subgroup. -/
  pl : List ℕ
  /-- The number of cosets. -/
  nc : ℕ
  /-- Words of representatives of the cosets. -/
  cw : List (List ℕ)
  /-- `ctab c j = (k, c')`: `cw c * s j` is `cw c'` (if `k = 0`) or `s (k - 1) * cw c'`. -/
  ctab : ℕ → ℕ → ℕ × ℕ
  /-- Rewriting certificates for `ctab`: entry `j` of entry `c` turns `cw c ++ [j]` into
  `cw c'` or `[k - 1] ++ cw c'`. -/
  ccerts : List (List (List (ℕ × ℕ × ℕ)))
  /-- A point fixed by the smaller parabolic subgroup. -/
  x₀ : ℕ

variable {r : ℕ} [NeZero r] (M : CoxeterMatrix (Fin r))

/-- A nested coset model of the Coxeter groups of type `M`, see the module docstring. -/
structure NestedCosetModel where
  /-- The entries of the Coxeter matrix, as a table indexed by natural numbers. -/
  mTab : ℕ → ℕ → ℕ
  /-- The levels, from the top. -/
  levels : List CosetLevel
  /-- The degree of the permutation representation. -/
  d : ℕ
  /-- The permutations of `Fin d` given by the simple reflections. -/
  genPerm : Fin r → Equiv.Perm (Fin d)
  /-- The permutations satisfy the Coxeter relations. -/
  liftable : M.IsLiftable genPerm
  /-- `gv j x` is the image of `x` under `genPerm j`. -/
  gv : ℕ → ℕ → ℕ

namespace NestedCosetModel

variable {M} (P : M.NestedCosetModel)

/-- The image of `y` under the product of the word `w`. -/
def applyW (w : List ℕ) (y : ℕ) : ℕ := w.foldr P.gv y

/-- The image of `y` under the inverse of the product of the word `w`. -/
def applyInvW (w : List ℕ) (y : ℕ) : ℕ := w.foldl (fun y i => P.gv i y) y

/-- The word `cw c'` of the level `lv`, preceded by `k - 1` if `k ≠ 0`. -/
def target (lv : CosetLevel) (k c' : ℕ) : List ℕ :=
  (if k = 0 then [] else [k - 1]) ++ lv.cw.getD c' []

/-- The check of a level whose larger subgroup has the letters `L`. -/
def checkLevel (L : List ℕ) (lv : CosetLevel) : Bool :=
  lv.pl.all (L.contains ·) && lv.cw.length == lv.nc && lv.cw.getD 0 [] == [] &&
    decide (0 < lv.nc) && lv.cw.all (·.all (L.contains ·)) && decide (lv.x₀ < P.d) &&
    lv.pl.all (fun k => P.gv k lv.x₀ == lv.x₀) &&
    decide (lv.cw.map fun w => P.applyInvW w lv.x₀).Nodup &&
    (List.range lv.nc).all fun c => L.all fun j =>
      decide ((lv.ctab c j).2 < lv.nc) &&
        ((lv.ctab c j).1 == 0 || lv.pl.contains ((lv.ctab c j).1 - 1)) &&
        applyOps r P.mTab ((lv.ccerts.getD c []).getD j []) (lv.cw.getD c [] ++ [j]) ==
          some (target lv (lv.ctab c j).1 (lv.ctab c j).2)

/-- The check of the levels `lvs` below a subgroup with the letters `L`; the bottom subgroup is
trivial. -/
def checkChain : List ℕ → List CosetLevel → Bool
  | L, [] => L.isEmpty
  | L, lv :: lvs => P.checkLevel L lv && checkChain lv.pl lvs

/-- The first checks of `checkLevel`, those not indexed by the cosets. -/
def checkLevelHead (L : List ℕ) (lv : CosetLevel) : Bool :=
  lv.pl.all (L.contains ·) && lv.cw.length == lv.nc && lv.cw.getD 0 [] == [] &&
    decide (0 < lv.nc) && lv.cw.all (·.all (L.contains ·)) && decide (lv.x₀ < P.d) &&
    lv.pl.all (fun k => P.gv k lv.x₀ == lv.x₀) &&
    decide (lv.cw.map fun w => P.applyInvW w lv.x₀).Nodup

/-- The checks of `checkLevel` for the `n` cosets `a, …, a + n - 1`, to split large levels into
several kernel checks. -/
def checkCosets (L : List ℕ) (lv : CosetLevel) (a n : ℕ) : Bool :=
  (List.range' a n).all fun c => L.all fun j =>
    decide ((lv.ctab c j).2 < lv.nc) &&
      ((lv.ctab c j).1 == 0 || lv.pl.contains ((lv.ctab c j).1 - 1)) &&
      applyOps r P.mTab ((lv.ccerts.getD c []).getD j []) (lv.cw.getD c [] ++ [j]) ==
        some (target lv (lv.ctab c j).1 (lv.ctab c j).2)

omit [NeZero r] in
theorem checkLevel_eq (L : List ℕ) (lv : CosetLevel) :
    P.checkLevel L lv = (P.checkLevelHead L lv && P.checkCosets L lv 0 lv.nc) := by
  rw [checkLevel, checkLevelHead, checkCosets, List.range_eq_range']

omit [NeZero r] in
theorem checkCosets_add (L : List ℕ) (lv : CosetLevel) (a m n : ℕ) :
    P.checkCosets L lv a (m + n) = (P.checkCosets L lv a m && P.checkCosets L lv (a + m) n) := by
  simp only [checkCosets, ← List.range'_append_1, List.all_append]

/-- The checks of a nested coset model. -/
structure Valid : Prop where
  mTab : ∀ i < r, ∀ j < r, P.mTab i j = M (letter r i) (letter r j)
  gv : ∀ j < r, ∀ x (hx : x < P.d), P.gv j x = (P.genPerm (letter r j) ⟨x, hx⟩ : ℕ)
  chain : P.checkChain (List.range r) P.levels = true

/-- The facts extracted from `checkLevel`. -/
structure LevelOK (L : List ℕ) (lv : CosetLevel) : Prop where
  pl_sub : ∀ k ∈ lv.pl, k ∈ L
  cw_length : lv.cw.length = lv.nc
  cw_zero : lv.cw.getD 0 [] = []
  nc_pos : 0 < lv.nc
  cw_sub : ∀ w ∈ lv.cw, ∀ k ∈ w, k ∈ L
  x₀_lt : lv.x₀ < P.d
  x₀_fixed : ∀ k ∈ lv.pl, P.gv k lv.x₀ = lv.x₀
  labels : (lv.cw.map fun w => P.applyInvW w lv.x₀).Nodup
  ctab : ∀ c < lv.nc, ∀ j ∈ L, (lv.ctab c j).2 < lv.nc ∧
    ((lv.ctab c j).1 = 0 ∨ (lv.ctab c j).1 - 1 ∈ lv.pl) ∧
    applyOps r P.mTab ((lv.ccerts.getD c []).getD j []) (lv.cw.getD c [] ++ [j]) =
      some (target lv (lv.ctab c j).1 (lv.ctab c j).2)

omit [NeZero r] in
theorem levelOK_of_check {L : List ℕ} {lv : CosetLevel} (h : P.checkLevel L lv = true) :
    P.LevelOK L lv := by
  simp only [checkLevel, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    beq_iff_eq, decide_eq_true_eq, List.mem_range, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun c hc j hj =>
    ⟨(h9 c hc j hj).1.1, (h9 c hc j hj).1.2, (h9 c hc j hj).2⟩⟩

/-- The facts extracted from `checkChain`. -/
def ChainOK : List ℕ → List CosetLevel → Prop
  | L, [] => L = []
  | L, lv :: lvs => P.LevelOK L lv ∧ ChainOK lv.pl lvs

omit [NeZero r] in
theorem chainOK_of_check : ∀ {L : List ℕ} {lvs : List CosetLevel},
    P.checkChain L lvs = true → P.ChainOK L lvs
  | L, [], h => by simpa [checkChain, ChainOK] using h
  | L, lv :: lvs, h => by
    simp only [checkChain, Bool.and_eq_true] at h
    exact ⟨P.levelOK_of_check h.1, chainOK_of_check h.2⟩

/-! ### Elements -/

/-- The index lists of a chain of levels: one coset for each level. -/
def Idx : List CosetLevel → List ℕ → Prop
  | [], [] => True
  | lv :: lvs, c :: ix => c < lv.nc ∧ Idx lvs ix
  | _, _ => False

/-- All index lists of a chain of levels. -/
def allIdx : List CosetLevel → List (List ℕ)
  | [] => [[]]
  | lv :: lvs => (List.range lv.nc).flatMap fun c => (allIdx lvs).map (c :: ·)

theorem mem_allIdx : ∀ {lvs : List CosetLevel} {ix : List ℕ}, ix ∈ allIdx lvs ↔ Idx lvs ix
  | [], [] => by simp [allIdx, Idx]
  | [], _ :: _ => by simp [allIdx, Idx]
  | _ :: _, [] => by simp [allIdx, Idx]
  | lv :: lvs, c :: ix => by
    simp only [allIdx, List.mem_flatMap, List.mem_range, List.mem_map, List.cons.injEq, Idx]
    constructor
    · rintro ⟨c', hc', ix', hix', rfl, rfl⟩
      exact ⟨hc', mem_allIdx.1 hix'⟩
    · rintro ⟨hc, hix⟩
      exact ⟨c, hc, ix, mem_allIdx.2 hix, rfl, rfl⟩

theorem length_allIdx : ∀ lvs : List CosetLevel, (allIdx lvs).length = (lvs.map (·.nc)).prod
  | [] => rfl
  | lv :: lvs => by
    simp only [allIdx, List.length_flatMap, List.length_map, length_allIdx lvs, List.map_cons,
      List.prod_cons, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]

variable {W : Type*} [Group W] (cs : CoxeterSystem M W)

/-- The product of a word in the simple reflections. -/
abbrev wp (w : List ℕ) : W := cs.wordProd (w.map (letter r))

/-- The element of the index list `ix`: the product of the coset representatives, bottom level
first. -/
def elem : List CosetLevel → List ℕ → W
  | lv :: lvs, c :: ix => elem lvs ix * wp cs (lv.cw.getD c [])
  | _, _ => 1

variable {P}

theorem getD_mem {α : Type*} {l : List α} {i : ℕ} (hi : i < l.length) (d : α) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

/-- The element of an index list is a word in the letters of the top subgroup. -/
theorem exists_word : ∀ {L : List ℕ} {lvs : List CosetLevel}, P.ChainOK L lvs →
    ∀ {ix : List ℕ}, Idx lvs ix → ∃ w : List ℕ, (∀ k ∈ w, k ∈ L) ∧ elem cs lvs ix = wp cs w
  | _, [], _, [], _ => ⟨[], by simp, rfl⟩
  | L, lv :: lvs, h, c :: ix, hix => by
    obtain ⟨w, hw, e⟩ := exists_word h.2 hix.2
    refine ⟨w ++ lv.cw.getD c [], fun k hk => ?_, ?_⟩
    · rcases List.mem_append.1 hk with hk | hk
      · exact h.1.pl_sub k (hw k hk)
      · exact h.1.cw_sub _ (getD_mem (h.1.cw_length ▸ hix.1) _) k hk
    · rw [elem, e, wp, wp, wp, List.map_append, CoxeterSystem.wordProd_append]

variable (hm : ∀ i < r, ∀ j < r, P.mTab i j = M (letter r i) (letter r j))
include hm

theorem elem_mul_simple : ∀ {L : List ℕ} {lvs : List CosetLevel}, P.ChainOK L lvs →
    (∀ k ∈ L, k < r) → ∀ {ix : List ℕ}, Idx lvs ix → ∀ j ∈ L,
      ∃ ix', Idx lvs ix' ∧ elem cs lvs ix * cs.simple (letter r j) = elem cs lvs ix'
  | L, [], h, _, _, _, j, hj => by
    simp only [ChainOK] at h
    subst h
    simp at hj
  | L, lv :: lvs, h, hL, c :: ix, hix, j, hj => by
    obtain ⟨hc', hk, hops⟩ := h.1.ctab c hix.1 j hj
    have e1 := wordProd_applyOps cs hm hops
    simp only [List.map_append, CoxeterSystem.wordProd_append, List.map_cons, List.map_nil,
      CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_nil, mul_one] at e1
    have hpl : ∀ k ∈ lv.pl, k < r := fun k hk => hL k (h.1.pl_sub k hk)
    by_cases hk0 : (lv.ctab c j).1 = 0
    · refine ⟨(lv.ctab c j).2 :: ix, ⟨hc', hix.2⟩, ?_⟩
      simp only [elem, wp, mul_assoc, e1, target, hk0, ite_true, List.nil_append]
    · have hk' := hk.resolve_left hk0
      obtain ⟨ix', hix', e2⟩ := elem_mul_simple h.2 hpl hix.2 _ hk'
      refine ⟨(lv.ctab c j).2 :: ix', ⟨hc', hix'⟩, ?_⟩
      simp only [elem, wp, mul_assoc, e1, target, hk0, ite_false, List.map_append,
        List.map_cons, List.map_nil, CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_cons,
        CoxeterSystem.wordProd_nil, mul_one]
      rw [← mul_assoc, e2]

omit hm in
theorem elem_zero : ∀ {L : List ℕ} {lvs : List CosetLevel}, P.ChainOK L lvs →
    Idx lvs (lvs.map fun _ => 0) ∧ elem cs lvs (lvs.map fun _ => 0) = 1
  | _, [], _ => ⟨trivial, rfl⟩
  | L, lv :: lvs, h => by
    obtain ⟨h1, h2⟩ := elem_zero (L := lv.pl) h.2
    refine ⟨⟨h.1.nc_pos, h1⟩, ?_⟩
    rw [List.map_cons, elem, h2, h.1.cw_zero]
    simp [wp]

omit hm

variable (hP : P.Valid)
include hP

/-- Every element is `elem cs P.levels ix`. -/
theorem exists_elem_eq (x : W) : ∃ ix, Idx P.levels ix ∧ elem cs P.levels ix = x := by
  have hc := P.chainOK_of_check hP.chain
  induction x using cs.simple_induction_right with
  | one => exact ⟨_, (elem_zero cs hc).1, (elem_zero cs hc).2⟩
  | mul_simple_right x j ih =>
    obtain ⟨ix, hix, rfl⟩ := ih
    obtain ⟨ix', hix', e⟩ := elem_mul_simple cs hP.mTab hc (fun k hk => List.mem_range.1 hk) hix
      j (List.mem_range.2 j.isLt)
    rw [letter_of_lt] at e
    exact ⟨ix', hix', e.symm⟩

theorem elem_surjective :
    Function.Surjective fun i : Fin (allIdx P.levels).length =>
      elem cs P.levels ((allIdx P.levels).getD i []) := by
  intro x
  obtain ⟨ix, hix, rfl⟩ := exists_elem_eq cs hP x
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 (mem_allIdx.2 hix)
  refine ⟨⟨i, hi⟩, ?_⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, e]

include cs in
theorem finite : Finite W := Finite.of_surjective _ (elem_surjective cs hP)

include cs in
/-- The group has at most `∏ nc` elements. -/
theorem card_le : Nat.card W ≤ (P.levels.map (·.nc)).prod := by
  have := Nat.card_le_card_of_surjective _ (elem_surjective cs hP)
  simpa [length_allIdx] using this

/-! ### The permutation representation -/

omit hP in
variable (P) in
/-- The homomorphism to the permutations of `Fin d` given by `genPerm`. -/
def perm : W →* Equiv.Perm (Fin P.d) := cs.lift ⟨P.genPerm, P.liftable⟩

omit [NeZero r] hP in
theorem perm_simple (i : Fin r) : P.perm cs (cs.simple i) = P.genPerm i :=
  cs.lift_apply_simple _ i

omit [NeZero r] hP in
theorem genPerm_mul_self (i : Fin r) : P.genPerm i * P.genPerm i = 1 := by
  have := P.liftable i i
  rwa [M.diagonal i, pow_one] at this

omit [NeZero r] hP in
theorem genPerm_inv (i : Fin r) : (P.genPerm i)⁻¹ = P.genPerm i :=
  inv_eq_of_mul_eq_one_right (genPerm_mul_self i)

theorem applyW_eq {l : List ℕ} (hl : ∀ k ∈ l, k < r) {y : ℕ} (hy : y < P.d) :
    P.applyW l y = (P.perm cs (wp cs l) ⟨y, hy⟩ : ℕ) := by
  induction l with
  | nil => simp [applyW, wp]
  | cons j l ih =>
    have hj := hl j (by simp)
    have ih := ih fun k hk => hl k (by simp [hk])
    simp only [applyW, List.foldr_cons] at ih ⊢
    rw [ih, hP.gv j hj _ (Fin.isLt _)]
    simp only [wp, List.map_cons, CoxeterSystem.wordProd_cons, map_mul, Equiv.Perm.mul_apply,
      perm_simple]

theorem applyInvW_eq {l : List ℕ} (hl : ∀ k ∈ l, k < r) {y : ℕ} (hy : y < P.d) :
    P.applyInvW l y = ((P.perm cs (wp cs l))⁻¹ ⟨y, hy⟩ : ℕ) := by
  induction l generalizing y with
  | nil => simp [applyInvW, wp]
  | cons j l ih =>
    have hj := hl j (by simp)
    have hy' : P.gv j y < P.d := by rw [hP.gv j hj _ hy]; exact Fin.isLt _
    have ih := ih (fun k hk => hl k (by simp [hk])) hy'
    simp only [applyInvW, List.foldl_cons] at ih ⊢
    rw [ih]
    simp only [wp, List.map_cons, CoxeterSystem.wordProd_cons, map_mul, mul_inv_rev,
      Equiv.Perm.mul_apply, perm_simple, genPerm_inv]
    congr 2
    ext
    exact hP.gv j hj _ hy

theorem perm_fix {l pl : List ℕ} {x₀ : ℕ} (hx : x₀ < P.d) (hpl : ∀ k ∈ pl, k < r)
    (hfix : ∀ k ∈ pl, P.gv k x₀ = x₀) (hl : ∀ k ∈ l, k ∈ pl) :
    P.perm cs (wp cs l) ⟨x₀, hx⟩ = ⟨x₀, hx⟩ := by
  ext
  rw [← applyW_eq cs hP (fun k hk => hpl k (hl k hk)) hx]
  induction l with
  | nil => rfl
  | cons k l ih =>
    simp only [applyW, List.foldr_cons] at ih ⊢
    rw [ih fun k' hk' => hl k' (by simp [hk']), hfix k (hl k (by simp))]

theorem perm_elem_injective : ∀ {L : List ℕ} {lvs : List CosetLevel}, P.ChainOK L lvs →
    (∀ k ∈ L, k < r) → ∀ {ix ix' : List ℕ}, Idx lvs ix → Idx lvs ix' →
      P.perm cs (elem cs lvs ix) = P.perm cs (elem cs lvs ix') → ix = ix'
  | _, [], _, _, [], [], _, _, _ => rfl
  | L, lv :: lvs, h, hL, c :: ix, c' :: ix', hix, hix', e => by
    have hpl : ∀ k ∈ lv.pl, k < r := fun k hk => hL k (h.1.pl_sub k hk)
    have hcw : ∀ {c}, c < lv.nc → ∀ k ∈ lv.cw.getD c [], k < r := fun hc k hk =>
      hL k (h.1.cw_sub _ (getD_mem (h.1.cw_length ▸ hc) _) k hk)
    have hx := h.1.x₀_lt
    have hfix : ∀ {ix}, Idx lvs ix →
        (P.perm cs (elem cs lvs ix))⁻¹ ⟨lv.x₀, hx⟩ = ⟨lv.x₀, hx⟩ := by
      intro ix hix
      obtain ⟨w, hw, e⟩ := exists_word cs h.2 hix
      rw [Equiv.Perm.inv_eq_iff_eq, e, perm_fix cs hP hx hpl h.1.x₀_fixed hw]
    simp only [elem, map_mul] at e
    have hcc : c = c' := by
      have e' := congrArg (fun p : Equiv.Perm (Fin P.d) => p⁻¹ ⟨lv.x₀, hx⟩) e
      simp only [mul_inv_rev, Equiv.Perm.mul_apply, hfix hix.2, hfix hix'.2] at e'
      have e' := congrArg Fin.val e'
      rw [← applyInvW_eq cs hP (hcw hix.1) hx, ← applyInvW_eq cs hP (hcw hix'.1) hx] at e'
      have hl := h.1.labels
      have h1 : c < lv.cw.length := h.1.cw_length ▸ hix.1
      have h2 : c' < lv.cw.length := h.1.cw_length ▸ hix'.1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at e'
      exact (hl.getElem_inj_iff (hi := by simpa using h1) (hj := by simpa using h2)).1
        (by simpa using e')
    subst hcc
    rw [perm_elem_injective h.2 hpl hix.2 hix'.2 (mul_right_cancel e)]

/-- The permutation representation is faithful. -/
theorem perm_injective : Function.Injective (P.perm cs) := by
  intro x y hxy
  have hc := P.chainOK_of_check hP.chain
  obtain ⟨ix, hix, rfl⟩ := exists_elem_eq cs hP x
  obtain ⟨ix', hix', rfl⟩ := exists_elem_eq cs hP y
  rw [perm_elem_injective cs hP hc (fun k hk => List.mem_range.1 hk) hix hix' hxy]

end NestedCosetModel

end CoxeterMatrix
