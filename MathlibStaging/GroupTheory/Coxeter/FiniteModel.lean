/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.GroupTheory.Coxeter.Inversion
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Finite models of Coxeter groups

Let `M` be a Coxeter matrix of rank `r` whose Coxeter group is finite. A *finite model*
(`CoxeterMatrix.FiniteModel`) of `M` is a finite set of data from which every Coxeter system of
type `M` can be described explicitly, by computations with natural numbers that the kernel
checks (`decide +kernel`):

* *normal words* `words e` for `e < N`, with `words 0 = []`, and a table `smul` of right
  multiplication by the simple reflections;
* for every normal word `ω = words e` and simple reflection `i`, a *rewriting certificate*: a
  sequence of cancellations `s i * s i = 1` and braid relations turning `ω ++ [i]` into
  `words (smul e i)` (`CoxeterMatrix.FiniteModel.checkCerts`). So the elements `wordProd (words e)`
  are closed under right multiplication by the simple reflections, hence they are all elements
  (`CoxeterMatrix.FiniteModel.exists_elem_eq`);
* a permutation representation `genPerm` of the simple reflections on `Fin d` satisfying the
  Coxeter relations (`liftable`), in which the normal words act by distinct permutations
  `codes e`. The homomorphism `cs.lift` then shows that the elements are distinct
  (`CoxeterMatrix.FiniteModel.elem_injective`);
* the reflections, as indices `reflIdx k` of elements, each with a conjugator of a simple
  reflection (`CoxeterMatrix.FiniteModel.isReflection_iff`).

The hypotheses on the data are collected in `CoxeterMatrix.FiniteModel.Valid`. The argument
works in the Coxeter system itself: no isomorphism with a concrete group is needed.

## Main definitions

* `CoxeterMatrix.FiniteModel`: the data.
* `CoxeterMatrix.FiniteModel.Valid`: the checks.
* `CoxeterMatrix.FiniteModel.elem cs e`: the element of the Coxeter system `cs` with index `e`.

## Main results

* `CoxeterMatrix.FiniteModel.exists_elem_eq`, `CoxeterMatrix.FiniteModel.elem_injective`: the
  enumeration is a bijection from `{0, …, N - 1}`.
* `CoxeterMatrix.FiniteModel.mulIdx_spec`: multiplication, as a table.
* `CoxeterMatrix.FiniteModel.isReflection_iff`: the reflections are the elements `refl cs k`.
-/

@[expose] public section

namespace CoxeterMatrix

/-! ### Rewriting words with the Coxeter relations -/

/-- A letter, as an index of a simple reflection of a Coxeter matrix of rank `r`. -/
def letter (r : ℕ) [NeZero r] (i : ℕ) : Fin r := ⟨i % r, Nat.mod_lt _ (NeZero.pos r)⟩

theorem letter_of_lt {r : ℕ} [NeZero r] (i : Fin r) : letter r i = i := by
  ext
  simp [letter, Nat.mod_eq_of_lt i.isLt]

/-- The alternating word `[…, j, i, j]` of length `m`, ending in `j`, as in
`CoxeterSystem.alternatingWord`. -/
def altN (i j : ℕ) : ℕ → List ℕ
  | 0 => []
  | m + 1 => altN j i m ++ [j]

theorem map_altN {r : ℕ} [NeZero r] (i j m : ℕ) :
    (altN i j m).map (letter r) = CoxeterSystem.alternatingWord (letter r i) (letter r j) m := by
  induction m generalizing i j with
  | zero => rfl
  | succ m ih => simp [altN, CoxeterSystem.alternatingWord, ih]

variable {r : ℕ} [NeZero r] (M : CoxeterMatrix (Fin r))

/-- The entries of the Coxeter matrix, indexed by natural numbers. -/
def mN (i j : ℕ) : ℕ := M (letter r i) (letter r j)

/-- A rewriting step `(p, i, j)` at position `p`: for `i = j` the cancellation of `i i`, for
`i ≠ j` the braid relation replacing the alternating word ending in `j` of length `m i j` by the
one ending in `i`. -/
def applyOp (op : ℕ × ℕ × ℕ) (w : List ℕ) : Option (List ℕ) :=
  if op.2.1 < r ∧ op.2.2 < r then
    if op.2.1 = op.2.2 then
      if (w.drop op.1).take 2 = [op.2.1, op.2.1] then some (w.take op.1 ++ w.drop (op.1 + 2))
      else none
    else
      if (w.drop op.1).take (M.mN op.2.1 op.2.2) = altN op.2.1 op.2.2 (M.mN op.2.1 op.2.2) then
        some (w.take op.1 ++ altN op.2.2 op.2.1 (M.mN op.2.1 op.2.2) ++
          w.drop (op.1 + M.mN op.2.1 op.2.2))
      else none
  else none

/-- Apply a list of rewriting steps. -/
def applyOps : List (ℕ × ℕ × ℕ) → List ℕ → Option (List ℕ)
  | [], w => some w
  | op :: ops, w => (M.applyOp op w).bind (applyOps ops)

section rewriting

variable {M} {W : Type*} [Group W] (cs : CoxeterSystem M W)

theorem wordProd_applyOp {op : ℕ × ℕ × ℕ} {w w' : List ℕ} (h : M.applyOp op w = some w') :
    cs.wordProd (w.map (letter r)) = cs.wordProd (w'.map (letter r)) := by
  obtain ⟨p, i, j⟩ := op
  simp only [applyOp] at h
  split_ifs at h with hij hij' hw hw
  · obtain rfl := hij'
    cases h
    have : w = w.take p ++ [i, i] ++ w.drop (p + 2) := by
      rw [← hw, ← List.drop_drop, List.append_assoc, List.take_append_drop, List.take_append_drop]
    conv_lhs => rw [this]
    simp only [List.map_append, CoxeterSystem.wordProd_append, List.map_cons, List.map_nil,
      CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_nil, mul_one]
    rw [CoxeterSystem.simple_mul_simple_self, mul_one]
  · cases h
    have : w = w.take p ++ altN i j (M.mN i j) ++ w.drop (p + M.mN i j) := by
      rw [← hw, ← List.drop_drop, List.append_assoc, List.take_append_drop, List.take_append_drop]
    conv_lhs => rw [this]
    simp only [List.map_append, CoxeterSystem.wordProd_append, map_altN]
    congr 2
    have h := cs.wordProd_braidWord_eq (letter r i) (letter r j)
    rw [CoxeterSystem.braidWord, CoxeterSystem.braidWord,
      M.symmetric (letter r j) (letter r i)] at h
    exact h

theorem wordProd_applyOps {ops : List (ℕ × ℕ × ℕ)} {w w' : List ℕ}
    (h : M.applyOps ops w = some w') :
    cs.wordProd (w.map (letter r)) = cs.wordProd (w'.map (letter r)) := by
  induction ops generalizing w with
  | nil => simp only [applyOps, Option.some.injEq] at h; rw [h]
  | cons op ops ih =>
    simp only [applyOps, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, h⟩ := h
    exact (wordProd_applyOp cs hv).trans (ih h)

end rewriting

/-! ### Permutations as lists of values -/

/-- A permutation of `Fin d`, as the list of its values. -/
def code {d : ℕ} (p : Equiv.Perm (Fin d)) : List ℕ := (List.finRange d).map fun x => (p x : ℕ)

/-- The product of permutations, on lists of values. -/
def mulCode (a b : List ℕ) : List ℕ := b.map fun j => a.getD j 0

theorem code_mul {d : ℕ} (p q : Equiv.Perm (Fin d)) :
    code (p * q) = mulCode (code p) (code q) := by
  refine List.ext_getElem (by simp [code, mulCode]) fun n h₁ h₂ => ?_
  simp [code, mulCode, List.getD_eq_getElem?_getD, Equiv.Perm.mul_apply]

theorem code_one (d : ℕ) : code (1 : Equiv.Perm (Fin d)) = List.range d := by
  refine List.ext_getElem (by simp [code]) fun n h₁ h₂ => ?_
  simp [code]

/-! ### Finite models -/

/-- A finite model of the Coxeter groups of type `M`, see the module docstring. -/
structure FiniteModel where
  /-- The order of the group. -/
  N : ℕ
  /-- The normal words of the elements. -/
  words : List (List ℕ)
  /-- `smul e i` is the index of the product of the element `e` and the simple reflection `i`,
  for `i < r`. -/
  smul : ℕ → ℕ → ℕ
  /-- Rewriting certificates: entry `r * e + i` turns `words e ++ [i]` into `words (smul e i)`. -/
  certs : List (List (ℕ × ℕ × ℕ))
  /-- The degree of the permutation representation. -/
  d : ℕ
  /-- The permutations of `Fin d` given by the simple reflections. -/
  genPerm : Fin r → Equiv.Perm (Fin d)
  /-- The permutations satisfy the Coxeter relations. -/
  liftable : M.IsLiftable genPerm
  /-- The permutations of the simple reflections, as lists of values. -/
  genCodes : List (List ℕ)
  /-- The permutations of the elements, as lists of values. -/
  codes : List (List ℕ)
  /-- The number of reflections. -/
  nr : ℕ
  /-- The indices of the reflections. -/
  reflIdx : List ℕ
  /-- For each reflection `t`, an element `x` and a simple reflection `i` with `t * x = x * i`. -/
  reflConj : List (ℕ × ℕ)

namespace FiniteModel

variable {M} (P : M.FiniteModel)

/-- The index of the product of the element `e` and the element `f`. -/
def mulIdx (e f : ℕ) : ℕ := (P.words.getD f []).foldl (fun e g => P.smul e (g % r)) e

/-- The check of the rewriting certificates with indices in `[lo, lo + len)`. -/
def checkCerts (lo len : ℕ) : Bool :=
  (List.range' lo len).all fun x =>
    decide (P.smul (x / r) (x % r) < P.N) &&
      M.applyOps (P.certs.getD x []) (P.words.getD (x / r) [] ++ [x % r]) ==
        some (P.words.getD (P.smul (x / r) (x % r)) [])

/-- The permutation of the word `ω`, computed on lists. -/
def wordCode (ω : List ℕ) : List ℕ :=
  ω.foldl (fun c g => mulCode c (P.genCodes.getD (g % r) [])) (List.range P.d)

/-- The check of the permutations of the normal words with indices in `[lo, lo + len)`. -/
def checkCodes (lo len : ℕ) : Bool :=
  (List.range' lo len).all fun e => P.wordCode (P.words.getD e []) == P.codes.getD e []

/-- The check of the reflection data: `reflConj` gives conjugators. -/
def checkReflConj : Bool :=
  (List.range P.nr).all fun k =>
    decide ((P.reflConj.getD k (0, 0)).1 < P.N) && decide ((P.reflConj.getD k (0, 0)).2 < r) &&
      decide (P.reflIdx.getD k 0 < P.N) &&
      P.mulIdx (P.reflIdx.getD k 0) (P.reflConj.getD k (0, 0)).1 ==
        P.smul (P.reflConj.getD k (0, 0)).1 (P.reflConj.getD k (0, 0)).2

/-- The check that the conjugates of the simple reflections by the elements with indices in
`[lo, lo + len)` are reflections. -/
def checkReflAll (lo len : ℕ) : Bool :=
  (List.range' lo len).all fun e => (List.range r).all fun i =>
    (List.range P.nr).any fun k => P.mulIdx (P.reflIdx.getD k 0) e == P.smul e i

/-- Whether a list of natural numbers is strictly increasing. -/
def increasing : List ℕ → Bool
  | a :: b :: l => decide (a < b) && increasing (b :: l)
  | _ => true

/-- The mask of a list of natural numbers. -/
def maskOf (l : List ℕ) : ℕ := l.foldr (fun k acc => acc ||| 2 ^ k) 0

/-- A certificate that the codes are distinct: `order` lists every index `e < N` (checked with a
mask) and the keys of the codes (read in base `d`) along `order` are strictly increasing. This is
linear in `N`, unlike a direct check of `List.Nodup`. -/
def checkOrder (order : List ℕ) : Bool :=
  maskOf order == 2 ^ P.codes.length - 1 &&
    increasing (order.map fun e => (P.codes.getD e []).foldr (fun x acc => x + P.d * acc) 0)

/-- The checks of a finite model. -/
structure Valid : Prop where
  words_zero : P.words.getD 0 [] = []
  certs : P.checkCerts 0 (r * P.N) = true
  genCodes : ∀ g < r, code (P.genPerm (letter r g)) = P.genCodes.getD g []
  codes : P.checkCodes 0 P.N = true
  nodup : P.codes.Nodup
  length : P.codes.length = P.N
  nr_pos : 0 < P.nr
  reflConj : P.checkReflConj = true
  reflAll : P.checkReflAll 0 P.N = true

theorem checkCerts_add (lo a b : ℕ) :
    P.checkCerts lo (a + b) = (P.checkCerts lo a && P.checkCerts (lo + a) b) := by
  rw [checkCerts, checkCerts, checkCerts, ← List.range'_append_1, List.all_append]

omit [NeZero r] in
theorem checkCodes_add (lo a b : ℕ) :
    P.checkCodes lo (a + b) = (P.checkCodes lo a && P.checkCodes (lo + a) b) := by
  rw [checkCodes, checkCodes, checkCodes, ← List.range'_append_1, List.all_append]

omit [NeZero r] in
theorem checkReflAll_add (lo a b : ℕ) :
    P.checkReflAll lo (a + b) = (P.checkReflAll lo a && P.checkReflAll (lo + a) b) := by
  rw [checkReflAll, checkReflAll, checkReflAll, ← List.range'_append_1, List.all_append]

/-- A check is true on `[lo, lo + k * s)` if it is true on the chunks
`[lo + c * s, lo + (c + 1) * s)`. -/
theorem all_range'_mul {p : ℕ → Bool} (lo s k : ℕ)
    (h : ∀ c < k, (List.range' (lo + c * s) s).all p = true) :
    (List.range' lo (k * s)).all p = true := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← List.range'_append_1, List.all_append, ih fun c hc => h c (by omega),
      h k (by omega)]
    rfl

omit [NeZero r] in
theorem testBit_maskOf (l : List ℕ) (k : ℕ) : (maskOf l).testBit k = true ↔ k ∈ l := by
  induction l with
  | nil => simp [maskOf]
  | cons x l ih =>
    simp only [maskOf, List.foldr_cons] at ih ⊢
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq,
      List.mem_cons, eq_comm, or_comm]

omit [NeZero r] in
theorem pairwise_of_increasing : ∀ {l : List ℕ}, increasing l = true → l.Pairwise (· < ·)
  | [] , _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
    simp only [increasing, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_of_increasing h.2
    refine List.Pairwise.cons (fun c hc => ?_) ih
    rcases List.mem_cons.1 hc with rfl | hc
    · exact h.1
    · exact h.1.trans (List.rel_of_pairwise_cons ih hc)

omit [NeZero r] in
theorem nodup_of_checkOrder {order : List ℕ} (h : P.checkOrder order = true) : P.codes.Nodup := by
  simp only [checkOrder, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hmask, hinc⟩ := h
  have hmem : ∀ i < P.codes.length, i ∈ order := by
    intro i hi
    rw [← testBit_maskOf, hmask, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact hi
  have hnd := (pairwise_of_increasing hinc).imp (fun h => ne_of_lt h) |>.nodup
  rw [List.nodup_iff_injective_get]
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  simp only [List.get_eq_getElem] at hij
  obtain ⟨p, hp, hpi⟩ := List.getElem_of_mem (hmem i hi)
  obtain ⟨q, hq, hqj⟩ := List.getElem_of_mem (hmem j hj)
  have : p = q := by
    refine (hnd.getElem_inj_iff (hi := by simpa using hp) (hj := by simpa using hq)).1 ?_
    simp only [List.getElem_map, hpi, hqj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hj, Option.getD_some, hij]
  subst this
  ext
  simp only
  rw [← hpi, ← hqj]

variable {P} (hP : P.Valid) {W : Type*} [Group W] (cs : CoxeterSystem M W)
include hP

/-- The element with index `e`, the product of the normal word `words[e]`. -/
def elem (e : ℕ) : W := cs.wordProd ((P.words.getD e []).map (letter r))

omit hP in
theorem elem_def (e : ℕ) : P.elem cs e = cs.wordProd ((P.words.getD e []).map (letter r)) := rfl

theorem elem_zero : P.elem cs 0 = 1 := by
  rw [elem, hP.words_zero]
  simp

theorem reflIdx_lt {k : ℕ} (hk : k < P.nr) : P.reflIdx.getD k 0 < P.N := by
  have := hP.reflConj
  simp only [checkReflConj, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at this
  exact (this k hk).1.2

theorem N_pos : 0 < P.N := lt_of_le_of_lt (Nat.zero_le _) (reflIdx_lt hP hP.nr_pos)

theorem cert_spec {e : ℕ} (he : e < P.N) (g : ℕ) :
    P.smul e (g % r) < P.N ∧ M.applyOps (P.certs.getD (r * e + g % r) [])
      (P.words.getD e [] ++ [g % r]) = some (P.words.getD (P.smul e (g % r)) []) := by
  have := hP.certs
  simp only [checkCerts, List.all_eq_true, List.mem_range'_1, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at this
  have hr := NeZero.pos r
  have h := this (r * e + g % r) ⟨Nat.zero_le _, by
    have := Nat.mod_lt g hr
    have : r * e + r ≤ r * P.N := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ he
    omega⟩
  have h1 : (r * e + g % r) / r = e := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt (Nat.mod_lt g hr), zero_add]
  have h2 : (r * e + g % r) % r = g % r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_mod]
  rwa [h1, h2] at h

theorem smul_lt {e : ℕ} (he : e < P.N) (g : ℕ) : P.smul e (g % r) < P.N :=
  (cert_spec hP he g).1

theorem elem_smul {e : ℕ} (he : e < P.N) (g : ℕ) :
    P.elem cs (P.smul e (g % r)) = P.elem cs e * cs.simple (letter r g) := by
  have := wordProd_applyOps cs (cert_spec hP he g).2
  rw [elem, ← this]
  simp [CoxeterSystem.wordProd_append, elem, letter]

theorem mulIdx_spec {e : ℕ} (he : e < P.N) (f : ℕ) :
    P.mulIdx e f < P.N ∧ P.elem cs (P.mulIdx e f) = P.elem cs e * P.elem cs f := by
  suffices ∀ (ω : List ℕ) (e : ℕ), e < P.N →
      ω.foldl (fun e g => P.smul e (g % r)) e < P.N ∧
        P.elem cs (ω.foldl (fun e g => P.smul e (g % r)) e) =
          P.elem cs e * cs.wordProd (ω.map (letter r)) from
    this _ e he
  intro ω
  induction ω with
  | nil => simp
  | cons g ω ih =>
    intro e he
    obtain ⟨h1, h2⟩ := ih (P.smul e (g % r)) (smul_lt hP he g)
    refine ⟨h1, ?_⟩
    rw [List.foldl_cons, h2, elem_smul hP cs he, List.map_cons, CoxeterSystem.wordProd_cons,
      mul_assoc]

/-- Every element of `W` is one of the elements `elem cs e`. -/
theorem exists_elem_eq (x : W) : ∃ e < P.N, P.elem cs e = x := by
  induction x using cs.simple_induction_right with
  | one =>
    exact ⟨0, N_pos hP, elem_zero hP cs⟩
  | mul_simple_right x i ih =>
    obtain ⟨e, he, rfl⟩ := ih
    refine ⟨P.smul e (i % r), smul_lt hP he i, ?_⟩
    rw [elem_smul hP cs he, letter_of_lt]

theorem code_genPerm (g : ℕ) : code (P.genPerm (letter r g)) = P.genCodes.getD (g % r) [] := by
  rw [← hP.genCodes _ (Nat.mod_lt _ (NeZero.pos r))]
  congr 2
  ext
  simp [letter]

/-- The elements `elem cs e` for `e < N` are distinct. -/
theorem elem_injective {e f : ℕ} (he : e < P.N) (hf : f < P.N) (h : P.elem cs e = P.elem cs f) :
    e = f := by
  let φ := cs.lift ⟨P.genPerm, P.liftable⟩
  have key : ∀ (ω : List ℕ) (x : W), code (φ (x * cs.wordProd (ω.map (letter r)))) =
      ω.foldl (fun c g => mulCode c (P.genCodes.getD (g % r) [])) (code (φ x)) := by
    intro ω
    induction ω with
    | nil => simp
    | cons g ω ih =>
      intro x
      rw [List.map_cons, CoxeterSystem.wordProd_cons, ← mul_assoc, ih, List.foldl_cons, map_mul,
        code_mul, CoxeterSystem.lift_apply_simple, code_genPerm hP]
  have hc : ∀ e < P.N, code (φ (P.elem cs e)) = P.codes.getD e [] := by
    intro e he
    have h := key (P.words.getD e []) 1
    rw [one_mul, map_one, code_one] at h
    rw [elem, h]
    have := hP.codes
    simp only [checkCodes, List.all_eq_true, List.mem_range'_1, beq_iff_eq] at this
    exact this e ⟨Nat.zero_le _, by simpa using he⟩
  have := congrArg (fun x => code (φ x)) h
  simp only [hc e he, hc f hf] at this
  have hl := hP.length
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hl ▸ he),
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hl ▸ hf)] at this
  simp only [Option.getD_some] at this
  exact (hP.nodup.getElem_inj_iff).1 this

/-! ### Reflections -/

omit hP in
variable (P) in
/-- The `k`-th reflection. -/
def refl (k : ℕ) : W := P.elem cs (P.reflIdx.getD (k % P.nr) 0)

omit hP in
theorem refl_eq {k : ℕ} (hk : k < P.nr) : P.refl cs k = P.elem cs (P.reflIdx.getD k 0) := by
  rw [refl, Nat.mod_eq_of_lt hk]

/-- The reflections of `cs` are the elements `refl cs k`. -/
theorem isReflection_iff (t : W) : cs.IsReflection t ↔ t ∈ Set.range (P.refl cs) := by
  have h₁ := hP.reflConj
  have h₂ := hP.reflAll
  simp only [checkReflConj, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h₁
  simp only [checkReflAll, List.all_eq_true, List.mem_range'_1, List.mem_range, beq_iff_eq,
    List.any_eq_true] at h₂
  constructor
  · rintro ⟨w, i, rfl⟩
    obtain ⟨e, he, rfl⟩ := exists_elem_eq hP cs w
    obtain ⟨k, hk, hke⟩ := h₂ e ⟨Nat.zero_le _, by simpa using he⟩ i i.isLt
    refine ⟨k, ?_⟩
    have h := congrArg (P.elem cs) hke
    rw [(mulIdx_spec hP cs (reflIdx_lt hP hk) e).2, ← Nat.mod_eq_of_lt i.isLt,
      elem_smul hP cs he, letter_of_lt] at h
    rw [refl_eq cs hk, eq_mul_inv_iff_mul_eq, h]
  · rintro ⟨k, rfl⟩
    have hk : k % P.nr < P.nr := Nat.mod_lt _ hP.nr_pos
    obtain ⟨⟨⟨hx, hi⟩, _⟩, h⟩ := h₁ (k % P.nr) hk
    refine ⟨P.elem cs (P.reflConj.getD (k % P.nr) (0, 0)).1,
      letter r (P.reflConj.getD (k % P.nr) (0, 0)).2, ?_⟩
    have h' := congrArg (P.elem cs) h
    rw [(mulIdx_spec hP cs (reflIdx_lt hP hk) _).2, ← Nat.mod_eq_of_lt hi,
      elem_smul hP cs hx] at h'
    rw [refl, eq_mul_inv_iff_mul_eq, h']

end FiniteModel

end CoxeterMatrix
