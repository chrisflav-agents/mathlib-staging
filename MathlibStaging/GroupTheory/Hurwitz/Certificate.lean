/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.GroupTheory.Hurwitz
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Data.Nat.Bitwise

/-!
# Certificates for Lewis's conjecture in a finite group

This file provides a Boolean checker, proved correct once, that verifies Lewis's conjecture
(`Hurwitz.LewisConjecture`) for a finite group `G` with a set of involutions `T`, from a finite
table of normal forms (`Hurwitz.lewisConjecture_of_table`). The checker only manipulates natural
numbers, so that it can be evaluated by the kernel (`decide +kernel`).

The group is described by an enumeration `elem : ℕ → G` of its `N` elements, with `elem 0 = 1`,
and the `n` elements of `T` by `ρ : ℕ → G`, with `ρ k = elem (R k)` for `k < n`. Multiplication
on the right by `ρ k` is the table `rm`, and conjugation of `ρ b` by `ρ a` is the table `cj`.
These specifications are collected in `Hurwitz.Certificate.Tables.IsModel`. The tables of the
group and of its subgroups form the structure `Hurwitz.Certificate.Tables`, which is shared with
the conjugation-reduced checker of `MathlibStaging.GroupTheory.Hurwitz.ConjCertificate`.

The certificate (`Hurwitz.Certificate.Data`) consists of:

* a list of subgroups, each given by the mask of the elements of `T` it contains, the mask of its
  elements (indices for `elem`, checked to be closed under multiplication by the generating
  elements of `T`) and its conjugacy classes of elements of `T` (a representative and a mask);
* a list of normal forms, lists of indices of elements of `T`, each with the index of the
  subgroup it generates;
* for every normal form `w` and every `t < n` a braid word taking `w ++ [t]` to a normal form
  followed by pairs of equal elements.

Bit masks are natural numbers; `Nat.testBit m k` says whether `k` is in the mask `m`.
-/

@[expose] public section

namespace Hurwitz.Certificate

/-- The tables of a finite group with a set `T` of involutions and some of its subgroups, shared
by the certificates for Lewis's conjecture (see the module docstring). -/
structure Tables where
  /-- The number of elements of `T`. -/
  n : ℕ
  /-- The order of the group. -/
  N : ℕ
  /-- The index of the `k`-th element of `T` in the enumeration of the group. -/
  R : ℕ → ℕ
  /-- Multiplication on the right by the `k`-th element of `T`. -/
  rm : ℕ → ℕ → ℕ
  /-- `cj a b` is the index of `ρ a * ρ b * (ρ a)⁻¹`. -/
  cj : ℕ → ℕ → ℕ
  /-- Number of iterations used to compute conjugacy orbits. -/
  fuel : ℕ
  /-- Subgroups: (mask of elements of `T`, mask of elements, classes (representative, mask)). -/
  subs : List (ℕ × ℕ × List (ℕ × ℕ))

/-- The data of a certificate for Lewis's conjecture, see the module docstring. -/
structure Data extends Tables where
  /-- Normal forms, with the index of the subgroup they generate. -/
  nf : List (List ℕ × ℕ)
  /-- For every normal form `w` and `t < n`: (index of the target normal form, the list of pair
  elements, the braid word encoded in base `16` with digits `move + 1`). -/
  table : List (List (ℕ × List ℕ × ℕ))

namespace Tables

variable (D : Tables)

/-- A Hurwitz move on a list of indices: the move `2 * i` is `σᵢ₊₁⁻¹` and the move `2 * i + 1` is
`σᵢ₊₁`, acting on the entries at positions `i` and `i + 1` (counted from `0`). -/
def move (m : ℕ) (l : List ℕ) : List ℕ :=
  match l.drop (m / 2) with
  | a :: b :: r =>
    l.take (m / 2) ++ (if m % 2 = 0 then D.cj a b :: a :: r else b :: D.cj b a :: r)
  | _ => l

/-- Apply the braid word encoded by `c` (base `b`, digits `move + 1`, least significant digit
first), using at most `f` moves. -/
def runBase (b : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, l => l
  | f + 1, c, l => if c = 0 then l else runBase b f (c / b) (D.move (c % b - 1) l)

/-- Apply the braid word encoded by `c` in base `16`, using at most `f` moves. -/
def run (f c : ℕ) (l : List ℕ) : List ℕ := D.runBase 16 f c l

/-- The mask of a list. -/
def bitsOf (l : List ℕ) : ℕ := l.foldr (fun k acc => acc ||| 2 ^ k) 0

/-- The elements `k < n` of a mask. -/
def elts (m : ℕ) : List ℕ := (List.range D.n).filter (m.testBit ·)

/-- One step of the computation of the closure of a mask under conjugation by `gens`. -/
def conjStep (gens : List ℕ) (cur : ℕ) : ℕ :=
  cur ||| bitsOf ((D.elts cur).flatMap fun k => gens.map fun s => D.cj s k)

/-- The closure of `start` under conjugation by `gens`, computed with `fuel` steps. -/
def orbit (gens : List ℕ) (start : ℕ) : ℕ := (D.conjStep gens)^[D.fuel] start

/-- `a ⊆ b` for masks. -/
def subset (a b : ℕ) : Bool := a &&& b == a

/-- The check for a subgroup. -/
def checkSub (s : ℕ × ℕ × List (ℕ × ℕ)) : Bool :=
  let m := s.1
  let els := s.2.1
  let cls := s.2.2
  let gens := D.elts m
  decide (m < 2 ^ D.n) && els.testBit 0 &&
    (List.range D.N).all (fun e => !els.testBit e || gens.all fun k => els.testBit (D.rm e k)) &&
    (List.range D.n).all (fun k => !els.testBit (D.R k) || m.testBit k) &&
    gens.all (fun k => (cls.filter fun c => c.2.testBit k).length == 1) &&
    cls.all fun c =>
      subset c.2 m && c.2.testBit c.1 &&
        gens.all (fun s => (D.elts c.2).all fun k => c.2.testBit (D.cj s k)) &&
        subset c.2 (D.orbit gens (2 ^ c.1))

/-- Whether all entries of a list are distinct. -/
def allDistinct : List ℕ → Bool
  | [] => true
  | x :: l => !l.contains x && allDistinct l

/-- The subgroup with index `j`. -/
def sub (j : ℕ) : ℕ × ℕ × List (ℕ × ℕ) := D.subs.getD j (0, 0, [])

/-- The index of the product of a list. -/
def prodIdx (w : List ℕ) : ℕ := w.foldl D.rm 0

/-- The parities of the numbers of entries of `w` in the classes `cls`. -/
def parity (cls : List (ℕ × ℕ)) (w : List ℕ) : ℕ :=
  cls.foldr (fun c acc => 2 * acc + w.countP (c.2.testBit ·) % 2) 0

/-- The check for a normal form `(w, j)`: `j` is a valid index, the entries of `w` lie in the
subgroup `j`, and every element of `T` in the subgroup is obtained from the entries of `w` by
conjugation. -/
def checkNF (x : List ℕ × ℕ) : Bool :=
  let m := (D.sub x.2).1
  decide (x.2 < D.subs.length) && x.1.all (m.testBit ·) &&
    subset m (D.orbit x.1 (bitsOf x.1))

/-- The checks on the tables `R` and `rm`. -/
def checkBasic : Bool :=
  decide (0 < D.n) && decide (0 < D.N) &&
    (List.range D.n).all (fun k => decide (D.R k < D.N)) &&
    allDistinct ((List.range D.n).map D.R) &&
    (List.range D.N).all fun e => (List.range D.n).all fun k => decide (D.rm e k < D.N)

/-- The checks on the subgroups. -/
def checkSubs : Bool := D.subs.all D.checkSub && allDistinct (D.subs.map (·.1))

end Tables

namespace Data

open Tables

variable (D : Data)

/-- The invariants of a normal form `(w, j)`. -/
def key (x : List ℕ × ℕ) : ℕ :=
  D.prodIdx x.1 + D.N * (x.2 + D.subs.length * parity (D.sub x.2).2.2 x.1)

/-- The checks on the normal forms in `[lo, lo + len)`. -/
def checkNFs (lo len : ℕ) : Bool :=
  (List.range' lo len).all fun i => D.checkNF (D.nf.getD i ([], 0))

/-- Distinct normal forms have distinct invariants, the empty list is a normal form, and the
table has one row for each normal form. -/
def checkKeys : Bool :=
  allDistinct (D.nf.map D.key) && D.nf.any (·.1 == []) && D.table.length == D.nf.length

/-- The check of one table entry for the normal form `w` and `t`. -/
def checkEntry (w : List ℕ) (t : ℕ) (e : ℕ × List ℕ × ℕ) : Bool :=
  let x := D.nf.getD e.1 ([], 0)
  decide (e.1 < D.nf.length) && D.run 32 e.2.2 (w ++ [t]) == x.1 ++ pairs e.2.1 &&
    e.2.1.all ((D.sub x.2).1.testBit ·)

/-- The check of the row of the table for the normal form with index `i`. -/
def checkRow (i : ℕ) : Bool :=
  let row := D.table.getD i []
  row.length == D.n &&
    ((List.range D.n).zip row).all fun x => D.checkEntry (D.nf.getD i ([], 0)).1 x.1 x.2

/-- The check of the rows with indices in `[lo, lo + len)`. -/
def checkRows (lo len : ℕ) : Bool := (List.range' lo len).all D.checkRow

end Data

end Hurwitz.Certificate

/-! ### Soundness of the checker -/

namespace Hurwitz.Certificate

namespace Tables

variable (D : Tables) {G : Type*} [Group G]

/-- The specification of the tables of `D` for an enumeration `elem` of a group and a family
`ρ` of involutions, see the module docstring. -/
structure IsModel (elem ρ : ℕ → G) : Prop where
  elem_zero : elem 0 = 1
  elem_rm : ∀ e < D.N, ∀ k < D.n, elem (D.rm e k) = elem e * ρ k
  elem_inj : ∀ e < D.N, ∀ f < D.N, elem e = elem f → e = f
  ρ_eq : ∀ k < D.n, ρ k = elem (D.R k)
  ρ_mod : ∀ k, ρ k = ρ (k % D.n)
  cj_lt : ∀ a < D.n, ∀ b < D.n, D.cj a b < D.n
  ρ_cj : ∀ a < D.n, ∀ b < D.n, ρ (D.cj a b) = ρ a * ρ b * (ρ a)⁻¹
  ρ_sq : ∀ k, ρ k * ρ k = 1

variable {D} {elem ρ : ℕ → G}

/-! #### Bits -/

theorem testBit_bitsOf (l : List ℕ) (k : ℕ) : (bitsOf l).testBit k = true ↔ k ∈ l := by
  induction l with
  | nil => simp [bitsOf]
  | cons x l ih =>
    simp only [bitsOf, List.foldr_cons] at ih ⊢
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq,
      List.mem_cons, eq_comm, or_comm]

theorem mem_elts {m k : ℕ} : k ∈ D.elts m ↔ k < D.n ∧ m.testBit k = true := by
  simp [elts]

theorem subset_iff {a b : ℕ} :
    subset a b = true ↔ ∀ k, a.testBit k = true → b.testBit k = true := by
  constructor
  · intro h k hk
    have h' : a &&& b = a := by simpa [subset] using h
    rw [← h', Nat.testBit_and] at hk
    simp only [Bool.and_eq_true] at hk
    exact hk.2
  · intro h
    simp only [subset, beq_iff_eq]
    refine Nat.eq_of_testBit_eq fun k => ?_
    rw [Nat.testBit_and]
    cases ha : a.testBit k
    · simp
    · simp [h k ha]

theorem testBit_conjStep {gens : List ℕ} {cur k : ℕ} :
    (D.conjStep gens cur).testBit k = true ↔ cur.testBit k = true ∨
      ∃ k', (k' < D.n ∧ cur.testBit k' = true) ∧ ∃ s ∈ gens, D.cj s k' = k := by
  simp [conjStep, testBit_bitsOf, mem_elts]

/-- Induction along the computation of an orbit. -/
theorem orbit_induction {gens : List ℕ} {start : ℕ} (P : ℕ → Prop)
    (hstart : ∀ k, start.testBit k = true → P k)
    (hstep : ∀ k < D.n, ∀ s ∈ gens, P k → P (D.cj s k)) :
    ∀ k, (D.orbit gens start).testBit k = true → P k := by
  unfold orbit
  induction D.fuel with
  | zero => simpa using hstart
  | succ f ih =>
    intro k hk
    rw [Function.iterate_succ_apply', testBit_conjStep] at hk
    rcases hk with hk | ⟨k', ⟨hk', hb⟩, s, hs, rfl⟩
    · exact ih k hk
    · exact hstep k' hk' s hs (ih k' hb)

theorem lt_of_testBit {m k : ℕ} (hm : m < 2 ^ D.n) (h : m.testBit k = true) : k < D.n := by
  by_contra! hk
  rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right two_pos hk))] at h
  exact Bool.false_ne_true h

theorem allDistinct_iff {l : List ℕ} : allDistinct l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [allDistinct]
  | cons x l ih => simp [allDistinct, ih]

/-! #### Hurwitz moves -/

section moves

variable (hM : D.IsModel elem ρ)
include hM

theorem move_lt {m : ℕ} {l : List ℕ} (hl : ∀ x ∈ l, x < D.n) : ∀ x ∈ D.move m l, x < D.n := by
  unfold move
  split
  · next a b r h =>
    have hab : a < D.n ∧ b < D.n ∧ ∀ x ∈ r, x < D.n := by
      have : ∀ x ∈ l.drop (m / 2), x < D.n := fun x hx => hl x (List.mem_of_mem_drop hx)
      rw [h] at this
      simpa using this
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with hx | hx
    · exact hl x (List.mem_of_mem_take hx)
    · split_ifs at hx <;> simp only [List.mem_cons] at hx <;>
        rcases hx with rfl | rfl | hx <;>
        first | exact hM.cj_lt _ hab.1 _ hab.2.1 | exact hM.cj_lt _ hab.2.1 _ hab.1 | exact hab.1 |
          exact hab.2.1 | exact hab.2.2 x hx
  · exact hl

theorem move_equiv (m : ℕ) {l : List ℕ} (hl : ∀ x ∈ l, x < D.n) :
    l.map ρ ∼ₕ (D.move m l).map ρ := by
  unfold move
  split
  · next a b r h =>
    have hab : a < D.n ∧ b < D.n := by
      have : ∀ x ∈ l.drop (m / 2), x < D.n := fun x hx => hl x (List.mem_of_mem_drop hx)
      rw [h] at this
      simp only [List.mem_cons] at this
      exact ⟨this a (by simp), this b (by simp)⟩
    have hl' : l = l.take (m / 2) ++ a :: b :: r := by rw [← h, List.take_append_drop]
    generalize l.take (m / 2) = L at hl' ⊢
    subst hl'
    split_ifs
    · have := Step.mk (L.map ρ) (r.map ρ) (ρ a) (ρ b)
      rw [← hM.ρ_cj a hab.1 b hab.2] at this
      simpa using HurwitzEquiv.of_step this
    · have := Step.mk (L.map ρ) (r.map ρ) (ρ b) (ρ (D.cj b a))
      have e : ρ b * ρ (D.cj b a) * (ρ b)⁻¹ = ρ a := by
        rw [hM.ρ_cj b hab.2 a hab.1]
        have h1 : (ρ b)⁻¹ = ρ b := inv_eq_of_mul_eq_one_right (hM.ρ_sq b)
        rw [h1, ← mul_assoc, ← mul_assoc, hM.ρ_sq b, one_mul, mul_assoc, hM.ρ_sq b, mul_one]
      rw [e] at this
      simpa using (HurwitzEquiv.of_step this).symm
  · rfl

theorem runBase_lt (b f c : ℕ) {l : List ℕ} (hl : ∀ x ∈ l, x < D.n) :
    ∀ x ∈ D.runBase b f c l, x < D.n := by
  induction f generalizing c l with
  | zero => exact hl
  | succ f ih =>
    simp only [runBase]
    split_ifs
    · exact hl
    · exact ih _ (move_lt hM hl)

theorem runBase_equiv (b f c : ℕ) {l : List ℕ} (hl : ∀ x ∈ l, x < D.n) :
    l.map ρ ∼ₕ (D.runBase b f c l).map ρ := by
  induction f generalizing c l with
  | zero => rfl
  | succ f ih =>
    simp only [runBase]
    split_ifs
    · rfl
    · exact (move_equiv hM _ hl).trans (ih _ (move_lt hM hl))

theorem run_lt (f c : ℕ) {l : List ℕ} (hl : ∀ x ∈ l, x < D.n) : ∀ x ∈ D.run f c l, x < D.n :=
  runBase_lt hM 16 f c hl

theorem run_equiv (f c : ℕ) {l : List ℕ} (hl : ∀ x ∈ l, x < D.n) :
    l.map ρ ∼ₕ (D.run f c l).map ρ :=
  runBase_equiv hM 16 f c hl

end moves

/-! #### Subgroups -/

theorem rm_lt (hb : D.checkBasic = true) {e k : ℕ} (he : e < D.N) (hk : k < D.n) :
    D.rm e k < D.N := by
  simp only [checkBasic, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    at hb
  exact hb.2 e he k hk

theorem R_lt (hb : D.checkBasic = true) {k : ℕ} (hk : k < D.n) : D.R k < D.N := by
  simp only [checkBasic, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    at hb
  exact hb.1.1.2 k hk

theorem N_pos (hb : D.checkBasic = true) : 0 < D.N := by
  simp only [checkBasic, Bool.and_eq_true, decide_eq_true_eq] at hb
  exact hb.1.1.1.2

theorem n_pos (hb : D.checkBasic = true) : 0 < D.n := by
  simp only [checkBasic, Bool.and_eq_true, decide_eq_true_eq] at hb
  exact hb.1.1.1.1

variable (D) in
/-- The facts extracted from `checkSub`. -/
structure SubOK (s : ℕ × ℕ × List (ℕ × ℕ)) : Prop where
  lt : s.1 < 2 ^ D.n
  zero : s.2.1.testBit 0 = true
  closed : ∀ e < D.N, s.2.1.testBit e = true → ∀ k < D.n, s.1.testBit k = true →
    s.2.1.testBit (D.rm e k) = true
  refl : ∀ k < D.n, s.2.1.testBit (D.R k) = true → s.1.testBit k = true
  unique : ∀ k < D.n, s.1.testBit k = true → (s.2.2.filter fun c => c.2.testBit k).length = 1
  cls_sub : ∀ c ∈ s.2.2, ∀ k, c.2.testBit k = true → s.1.testBit k = true
  rep : ∀ c ∈ s.2.2, c.2.testBit c.1 = true
  cls_closed : ∀ c ∈ s.2.2, ∀ t < D.n, s.1.testBit t = true → ∀ k < D.n, c.2.testBit k = true →
    c.2.testBit (D.cj t k) = true
  cls_orbit : ∀ c ∈ s.2.2, ∀ k, c.2.testBit k = true →
    (D.orbit (D.elts s.1) (2 ^ c.1)).testBit k = true

theorem subOK_of_checkSub {s : ℕ × ℕ × List (ℕ × ℕ)} (h : D.checkSub s = true) : D.SubOK s := by
  simp only [checkSub, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', mem_elts, beq_iff_eq, subset_iff] at h
  obtain ⟨⟨⟨⟨⟨hlt, h0⟩, hcl⟩, hR⟩, hu⟩, hc⟩ := h
  refine ⟨hlt, h0, fun e he hb k hk hm => ?_, fun k hk hb => ?_, fun k hk hm => hu k ⟨hk, hm⟩,
    fun c hc' => (hc c hc').1.1.1, fun c hc' => (hc c hc').1.1.2,
    fun c hc' t ht hm k hk hb => (hc c hc').1.2 t ⟨ht, hm⟩ k ⟨hk, hb⟩,
    fun c hc' => (hc c hc').2⟩
  · rcases hcl e he with h | h
    · simp [h] at hb
    · exact h k ⟨hk, hm⟩
  · rcases hR k hk with h | h
    · simp [h] at hb
    · exact h

variable (D) in
/-- The facts extracted from `checkNF`: the subgroup index is valid, the entries of `w` lie in the
subgroup, and every element of `T` in the subgroup is in the orbit of the entries of `w` under
conjugation by the entries of `w`. -/
structure NFOK (x : List ℕ × ℕ) : Prop where
  lt : x.2 < D.subs.length
  sub : ∀ k ∈ x.1, (D.sub x.2).1.testBit k = true
  orbit : ∀ k, (D.sub x.2).1.testBit k = true → (D.orbit x.1 (bitsOf x.1)).testBit k = true

theorem nfOK_of_checkNF {x : List ℕ × ℕ} (h : D.checkNF x = true) : D.NFOK x := by
  simp only [checkNF, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, subset_iff] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem subOK_sub (hs : D.checkSubs = true) {j : ℕ} (hj : j < D.subs.length) :
    D.SubOK (D.sub j) := by
  simp only [checkSubs, Bool.and_eq_true, List.all_eq_true] at hs
  refine subOK_of_checkSub (hs.1 _ ?_)
  simp [sub, List.getElem?_eq_getElem hj]

section model

variable (hM : D.IsModel elem ρ)
include hM

theorem inv_ρ (k : ℕ) : (ρ k)⁻¹ = ρ k := inv_eq_of_mul_eq_one_right (hM.ρ_sq k)

theorem ρ_injOn (hb : D.checkBasic = true) {k k' : ℕ} (hk : k < D.n) (hk' : k' < D.n)
    (h : ρ k = ρ k') : k = k' := by
  have hb' := hb
  simp only [checkBasic, Bool.and_eq_true, decide_eq_true_eq, allDistinct_iff] at hb'
  rw [hM.ρ_eq k hk, hM.ρ_eq k' hk'] at h
  have := hM.elem_inj _ (R_lt hb hk) _ (R_lt hb hk') h
  exact List.inj_on_of_nodup_map hb'.1.2 (List.mem_range.2 hk) (List.mem_range.2 hk') this

variable {s : ℕ × ℕ × List (ℕ × ℕ)} {w : List ℕ}

/-- Every element of the subgroup generated by (the images of) the entries of `w` is listed in
the element mask of `s`. -/
theorem exists_elem_of_mem_closure (hb : D.checkBasic = true) (hs : D.SubOK s)
    (hw : ∀ k ∈ w, s.1.testBit k = true) {x : G} (hx : x ∈ closure (w.map ρ)) :
    ∃ e < D.N, s.2.1.testBit e = true ∧ elem e = x := by
  induction hx using Subgroup.closure_induction_right with
  | one => exact ⟨0, N_pos hb, hs.zero, hM.elem_zero⟩
  | mul_right x _ y hy ih =>
    obtain ⟨e, he, hbit, rfl⟩ := ih
    obtain ⟨k, hkw, rfl⟩ := List.mem_map.1 hy
    have hk := lt_of_testBit hs.lt (hw k hkw)
    exact ⟨D.rm e k, rm_lt hb he hk, hs.closed e he hbit k hk (hw k hkw), hM.elem_rm e he k hk⟩
  | mul_inv_right x _ y hy ih =>
    obtain ⟨e, he, hbit, rfl⟩ := ih
    obtain ⟨k, hkw, rfl⟩ := List.mem_map.1 hy
    have hk := lt_of_testBit hs.lt (hw k hkw)
    exact ⟨D.rm e k, rm_lt hb he hk, hs.closed e he hbit k hk (hw k hkw),
      by rw [inv_ρ hM, hM.elem_rm e he k hk]⟩

theorem testBit_of_mem_closure (hb : D.checkBasic = true) (hs : D.SubOK s)
    (hw : ∀ k ∈ w, s.1.testBit k = true) {k : ℕ} (hk : k < D.n) (h : ρ k ∈ closure (w.map ρ)) :
    s.1.testBit k = true := by
  obtain ⟨e, he, hbit, he'⟩ := exists_elem_of_mem_closure hM hb hs hw h
  rw [hM.ρ_eq k hk] at he'
  rw [hM.elem_inj _ he _ (R_lt hb hk) he'] at hbit
  exact hs.refl k hk hbit

/-- Conjugation by elements of the generated subgroup preserves `T`. -/
theorem conj_mem_closure {k s' : ℕ} (hk : k < D.n) (hs' : s' < D.n)
    (hkc : ρ k ∈ closure (w.map ρ)) (hsc : ρ s' ∈ closure (w.map ρ)) :
    ρ (D.cj s' k) ∈ closure (w.map ρ) := by
  rw [hM.ρ_cj s' hs' k hk]
  exact (closure _).mul_mem ((closure _).mul_mem hsc hkc) ((closure _).inv_mem hsc)

/-- The lower bound: every element of `T` in the subgroup `j` of a normal form is in the subgroup
generated by its entries. -/
theorem mem_closure_of_testBit (hs : D.checkSubs = true) {x : List ℕ × ℕ} (hx : D.NFOK x) {k : ℕ}
    (hk : (D.sub x.2).1.testBit k = true) : ρ k ∈ closure (x.1.map ρ) := by
  have hsub := subOK_sub hs hx.lt
  refine orbit_induction (fun k => ρ k ∈ closure (x.1.map ρ)) (fun k hk => ?_)
    (fun k hk s' hs' h => ?_) k (hx.orbit k hk)
  · rw [testBit_bitsOf] at hk
    exact mem_closure (List.mem_map_of_mem hk)
  · exact conj_mem_closure hM hk (lt_of_testBit hsub.lt (hx.sub s' hs')) h
      (mem_closure (List.mem_map_of_mem hs'))

omit [Group G] hM in
theorem lt_of_mem_nf (hs : D.checkSubs = true) {x : List ℕ × ℕ} (hx : D.NFOK x) {k : ℕ}
    (hk : k ∈ x.1) : k < D.n :=
  lt_of_testBit (subOK_sub hs hx.lt).lt (hx.sub k hk)

theorem mem_closure_iff (hb : D.checkBasic = true) (hs : D.checkSubs = true) {x : List ℕ × ℕ}
    (hx : D.NFOK x) {k : ℕ} (hk : k < D.n) :
    ρ k ∈ closure (x.1.map ρ) ↔ (D.sub x.2).1.testBit k = true :=
  ⟨testBit_of_mem_closure hM hb (subOK_sub hs hx.lt) hx.sub hk, mem_closure_of_testBit hM hs hx⟩

open scoped Classical in
/-- The classes of a subgroup: for `k` in the subgroup, `ρ k` is conjugate to the representative
`ρ c.1` of a class `c` if and only if `k` is in the mask `c.2`. -/
theorem mk_eq_mk_iff_testBit (hb : D.checkBasic = true) (hs : D.checkSubs = true)
    {x : List ℕ × ℕ} (hx : D.NFOK x) {c : ℕ × ℕ} (hc : c ∈ (D.sub x.2).2.2) {k : ℕ}
    (hk : k < D.n) (hkm : (D.sub x.2).1.testBit k = true) :
    Quotient.mk (conjSetoid (closure (x.1.map ρ))) (ρ k) = Quotient.mk _ (ρ c.1) ↔
      c.2.testBit k = true := by
  set H := closure (x.1.map ρ)
  have hsub := subOK_sub hs hx.lt
  have hmem : ∀ k, (D.sub x.2).1.testBit k = true → ρ k ∈ H := fun k hk =>
    mem_closure_of_testBit hM hs hx hk
  have hc1 : c.1 < D.n := lt_of_testBit hsub.lt (hsub.cls_sub c hc _ (hsub.rep c hc))
  constructor
  · intro h
    obtain ⟨h, hh, hhk⟩ := mk_eq_mk_iff.1 h
    -- the class containing `k`
    have hu := hsub.unique k hk hkm
    obtain ⟨c', hc'⟩ : ∃ c', c' ∈ (D.sub x.2).2.2.filter fun c => c.2.testBit k := by
      rcases h' : (D.sub x.2).2.2.filter fun c => c.2.testBit k with _ | ⟨c', _⟩
      · simp [h'] at hu
      · exact ⟨c', h' ▸ List.mem_cons_self⟩
    simp only [List.mem_filter] at hc'
    -- `H` preserves the class `c'`
    have key : ∀ g ∈ H, ∀ k' < D.n, c'.2.testBit k' = true →
        ∃ k'' < D.n, c'.2.testBit k'' = true ∧ g * ρ k' * g⁻¹ = ρ k'' := by
      intro g hg
      induction hg using Subgroup.closure_induction_right with
      | one => exact fun k' hk' hb' => ⟨k', hk', hb', by simp⟩
      | mul_right g _ y hy ih =>
        intro k' hk' hb'
        obtain ⟨t, htw, rfl⟩ := List.mem_map.1 hy
        have ht := lt_of_testBit hsub.lt (hx.sub t htw)
        obtain ⟨k'', hk'', hb'', e⟩ := ih (D.cj t k') (hM.cj_lt t ht k' hk')
          (hsub.cls_closed c' hc'.1 t ht (hx.sub t htw) k' hk' hb')
        refine ⟨k'', hk'', hb'', ?_⟩
        rw [← e, hM.ρ_cj t ht k' hk']
        group
      | mul_inv_right g _ y hy ih =>
        intro k' hk' hb'
        obtain ⟨t, htw, rfl⟩ := List.mem_map.1 hy
        have ht := lt_of_testBit hsub.lt (hx.sub t htw)
        obtain ⟨k'', hk'', hb'', e⟩ := ih (D.cj t k') (hM.cj_lt t ht k' hk')
          (hsub.cls_closed c' hc'.1 t ht (hx.sub t htw) k' hk' hb')
        refine ⟨k'', hk'', hb'', ?_⟩
        rw [← e, hM.ρ_cj t ht k' hk']
        simp only [mul_inv_rev, inv_ρ hM, mul_assoc]
    obtain ⟨k'', hk'', hb'', e⟩ := key h hh k hk hc'.2
    rw [hhk] at e
    have := ρ_injOn hM hb hc1 hk'' e
    subst this
    -- both `c` and `c'` contain `c.1`, so they are equal
    have hu' := hsub.unique c.1 hc1 (hsub.cls_sub c hc _ (hsub.rep c hc))
    obtain ⟨d, hd⟩ := List.length_eq_one_iff.1 hu'
    have h1 : c ∈ (D.sub x.2).2.2.filter fun c' => c'.2.testBit c.1 := by
      simp [hc, hsub.rep c hc]
    have h2 : c' ∈ (D.sub x.2).2.2.filter fun c' => c'.2.testBit c.1 := by
      simp [hc'.1, hb'']
    rw [hd, List.mem_singleton] at h1 h2
    rw [h1, ← h2]
    exact hc'.2
  · intro h
    have := orbit_induction (D := D) (gens := D.elts (D.sub x.2).1)
      (fun k => ∃ g ∈ H, g * ρ c.1 * g⁻¹ = ρ k) (fun k hk => ?_) (fun k hk t ht ih => ?_) k
      (hsub.cls_orbit c hc k h)
    · obtain ⟨g, hg, e⟩ := this
      exact (mk_eq_mk_iff.2 ⟨g, hg, e⟩).symm
    · rw [Nat.testBit_two_pow, decide_eq_true_eq] at hk
      exact ⟨1, H.one_mem, by simp [hk]⟩
    · obtain ⟨g, hg, e⟩ := ih
      rw [mem_elts] at ht
      refine ⟨ρ t * g, H.mul_mem (hmem t ht.2) hg, ?_⟩
      rw [hM.ρ_cj t ht.1 k hk, ← e]
      group

open scoped Classical in
/-- The number of entries of a list `L` of elements of the subgroup generated by a normal form
`x` in the class `c`. -/
theorem count_classes_of_mem (hb : D.checkBasic = true) (hs : D.checkSubs = true)
    {x : List ℕ × ℕ} (hx : D.NFOK x) {c : ℕ × ℕ} (hc : c ∈ (D.sub x.2).2.2) {L : List ℕ}
    (hL : ∀ k ∈ L, k < D.n ∧ (D.sub x.2).1.testBit k = true) :
    (classes (closure (x.1.map ρ)) (L.map ρ)).count (Quotient.mk _ (ρ c.1)) =
      L.countP (c.2.testBit ·) := by
  rw [classes, Multiset.coe_count, List.count, List.countP_map, List.countP_map]
  refine List.countP_congr fun k hk => ?_
  simp only [Function.comp_apply, beq_iff_eq]
  exact mk_eq_mk_iff_testBit hM hb hs hx hc (hL k hk).1 (hL k hk).2

open scoped Classical in
theorem count_classes (hb : D.checkBasic = true) (hs : D.checkSubs = true) {x : List ℕ × ℕ}
    (hx : D.NFOK x) {c : ℕ × ℕ} (hc : c ∈ (D.sub x.2).2.2) :
    (classes (closure (x.1.map ρ)) (x.1.map ρ)).count (Quotient.mk _ (ρ c.1)) =
      x.1.countP (c.2.testBit ·) :=
  count_classes_of_mem hM hb hs hx hc fun k hk => ⟨lt_of_mem_nf hs hx hk, hx.sub k hk⟩

theorem prodIdx_spec (hb : D.checkBasic = true) {w : List ℕ} (hw : ∀ k ∈ w, k < D.n) :
    ∀ e < D.N, w.foldl D.rm e < D.N ∧ elem (w.foldl D.rm e) = elem e * (w.map ρ).prod := by
  induction w with
  | nil => simp
  | cons k w ih =>
    intro e he
    have hk := hw k (by simp)
    obtain ⟨h1, h2⟩ := ih (fun k hk => hw k (by simp [hk])) _ (rm_lt hb he hk)
    refine ⟨h1, ?_⟩
    rw [List.foldl_cons, h2, hM.elem_rm e he k hk]
    simp [mul_assoc]

end model

theorem getD_eq {α : Type*} {l : List α} {i : ℕ} (hi : i < l.length) (d : α) :
    l.getD i d = l[i] := by
  simp [List.getElem?_eq_getElem hi]

theorem parity_congr {cls : List (ℕ × ℕ)} {w w' : List ℕ}
    (h : ∀ c ∈ cls, w.countP (c.2.testBit ·) % 2 = w'.countP (c.2.testBit ·) % 2) :
    parity cls w = parity cls w' := by
  induction cls with
  | nil => rfl
  | cons c cls ih =>
    simp only [parity, List.foldr_cons] at ih ⊢
    rw [ih fun c hc => h c (by simp [hc]), h c (by simp)]

end Tables

namespace Data

open Tables

variable {D : Data} {G : Type*} [Group G] {elem ρ : ℕ → G}

theorem checkNFs_add (lo a b : ℕ) :
    D.checkNFs lo (a + b) = (D.checkNFs lo a && D.checkNFs (lo + a) b) := by
  rw [checkNFs, checkNFs, checkNFs, ← List.range'_append_1, List.all_append]

theorem checkRows_add (lo a b : ℕ) :
    D.checkRows lo (a + b) = (D.checkRows lo a && D.checkRows (lo + a) b) := by
  rw [checkRows, checkRows, checkRows, ← List.range'_append_1, List.all_append]

theorem checkNFs_mul (lo s k : ℕ) (h : ∀ c < k, D.checkNFs (lo + c * s) s = true) :
    D.checkNFs lo (k * s) = true := by
  induction k with
  | zero => simp [checkNFs]
  | succ k ih =>
    rw [Nat.succ_mul, checkNFs_add, ih fun c hc => h c (by omega), h k (by omega)]
    rfl

theorem checkRows_mul (lo s k : ℕ) (h : ∀ c < k, D.checkRows (lo + c * s) s = true) :
    D.checkRows lo (k * s) = true := by
  induction k with
  | zero => simp [checkRows]
  | succ k ih =>
    rw [Nat.succ_mul, checkRows_add, ih fun c hc => h c (by omega), h k (by omega)]
    rfl

open scoped Classical in
/-- **Soundness of the checker.** If the tables of `D` satisfy their specification for `elem`
and `ρ`, and all checks pass, then Lewis's conjecture holds for the set `Set.range ρ`. -/
theorem lewisConjecture (hM : D.IsModel elem ρ) (hb : D.checkBasic = true)
    (hs : D.checkSubs = true) (hn : D.checkNFs 0 D.nf.length = true) (hk : D.checkKeys = true)
    (ht : D.checkRows 0 D.nf.length = true) : LewisConjecture (Set.range ρ) := by
  have hnf : ∀ i < D.nf.length, D.NFOK (D.nf.getD i ([], 0)) := by
    simp only [checkNFs, List.all_eq_true, List.mem_range'_1] at hn
    exact fun i hi => nfOK_of_checkNF (hn i ⟨Nat.zero_le _, by simpa using hi⟩)
  simp only [checkKeys, Bool.and_eq_true, allDistinct_iff, List.any_eq_true, beq_iff_eq] at hk
  obtain ⟨⟨hkeys, x₀, hx₀, hx₀'⟩, hlen⟩ := hk
  have hsq : ∀ t ∈ Set.range ρ, t * t = 1 := by
    rintro _ ⟨k, rfl⟩
    exact hM.ρ_sq k
  refine lewisConjecture_of_table hsq
    {v | ∃ i < D.nf.length, v = (D.nf.getD i ([], 0)).1.map ρ} ?_ ?_ ?_
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx₀
    exact ⟨i, hi, by rw [getD_eq hi, hx₀']; rfl⟩
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨k, rfl⟩
    set w₀ := (D.nf.getD i ([], 0)).1
    have hn0 := n_pos hb
    set k' := k % D.n
    have hk' : k' < D.n := Nat.mod_lt _ hn0
    -- the table entry
    have hrow := ht
    simp only [checkRows, List.all_eq_true, List.mem_range'_1] at hrow
    have hrow := hrow i ⟨Nat.zero_le _, by simpa using hi⟩
    simp only [checkRow, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hrow
    obtain ⟨hrl, hrow⟩ := hrow
    set row := D.table.getD i []
    have hmem : (k', row[k']'(hrl ▸ hk')) ∈ (List.range D.n).zip row := by
      rw [List.mem_iff_getElem]
      exact ⟨k', by simp [hrl, hk'], by simp⟩
    have he := hrow _ hmem
    simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true]
      at he
    obtain ⟨⟨he1, he2⟩, he3⟩ := he
    set e := row[k']'(hrl ▸ hk')
    set x := D.nf.getD e.1 ([], 0)
    refine ⟨x.1.map ρ, ⟨e.1, he1, rfl⟩, e.2.1.map ρ, ?_, ?_⟩
    · intro y hy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
      exact ⟨⟨p, rfl⟩, mem_closure_of_testBit hM hs (hnf _ he1) (he3 p hp)⟩
    · have hl : ∀ y ∈ w₀ ++ [k'], y < D.n := by
        intro y hy
        simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · exact lt_of_mem_nf hs (hnf i hi) hy
        · exact hk'
      have := run_equiv hM 32 e.2.2 hl
      rw [he2] at this
      simp only [List.map_append, map_pairs] at this
      simpa [hM.ρ_mod k] using this
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨i', hi', rfl⟩ hprod hcl hpar
    set x := D.nf.getD i ([], 0)
    set x' := D.nf.getD i' ([], 0)
    have hx : D.NFOK x := hnf i hi
    have hx' : D.NFOK x' := hnf i' hi'
    -- the products
    have hp : D.prodIdx x.1 = D.prodIdx x'.1 := by
      unfold prodIdx
      have h1 := prodIdx_spec hM hb (fun k hk => lt_of_mem_nf hs hx hk) 0 (N_pos hb)
      have h2 := prodIdx_spec hM hb (fun k hk => lt_of_mem_nf hs hx' hk) 0 (N_pos hb)
      rw [hM.elem_zero, one_mul] at h1 h2
      exact hM.elem_inj _ h1.1 _ h2.1 (by rw [h1.2, h2.2, hprod])
    -- the subgroups
    have hj : x.2 = x'.2 := by
      have hsx := subOK_sub hs hx.lt
      have hsx' := subOK_sub hs hx'.lt
      have hm : (D.sub x.2).1 = (D.sub x'.2).1 := by
        refine Nat.eq_of_testBit_eq fun k => ?_
        by_cases hk : k < D.n
        · rw [Bool.eq_iff_iff, ← mem_closure_iff hM hb hs hx hk,
            ← mem_closure_iff hM hb hs hx' hk, hcl]
        · push Not at hk
          rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hsx.lt (Nat.pow_le_pow_right two_pos hk)),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hsx'.lt (Nat.pow_le_pow_right two_pos hk))]
      simp only [checkSubs, Bool.and_eq_true, allDistinct_iff] at hs
      have := (hs.2.getElem_inj_iff (i := x.2) (j := x'.2) (hi := by simpa using hx.lt)
        (hj := by simpa using hx'.lt)).1
      simp only [List.getElem_map] at this
      exact this (by rwa [sub, sub, getD_eq hx.lt, getD_eq hx'.lt] at hm)
    -- the parities
    have hpar' : parity (D.sub x.2).2.2 x.1 = parity (D.sub x'.2).2.2 x'.1 := by
      rw [← hj]
      refine parity_congr fun c hc => ?_
      have h1 := count_classes hM hb hs hx hc
      have h2 : (classes (closure (x.1.map ρ)) (x'.1.map ρ)).count (Quotient.mk _ (ρ c.1)) =
          x'.1.countP (c.2.testBit ·) := by
        rw [hcl]
        exact count_classes hM hb hs hx' (hj ▸ hc)
      have := hpar (Quotient.mk _ (ρ c.1))
      rw [h1, h2, Nat.even_iff, Nat.even_iff] at this
      omega
    have hkey : D.key x = D.key x' := by
      simp only [key]
      rw [hp, hpar', hj]
    have := (hkeys.getElem_inj_iff (i := i) (j := i') (hi := by simpa using hi)
      (hj := by simpa using hi')).1
    simp only [List.getElem_map] at this
    have e : i = i' := this (by rwa [show x = D.nf[i] from getD_eq hi _,
      show x' = D.nf[i'] from getD_eq hi' _] at hkey)
    subst e
    rfl

end Data

end Hurwitz.Certificate
