/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.GroupTheory.Coxeter.Inversion
public import Mathlib.GroupTheory.Perm.Basic
public import MathlibStaging.GroupTheory.Coxeter.H3.BasicData

/-!
# The elements of the Coxeter group of type H₃

For an arbitrary Coxeter system `cs` of type `CoxeterMatrix.H₃`, this file enumerates the 120
elements of the group, proves that the enumeration is a bijection, and describes its 15
reflections. Everything is reduced to computations with natural numbers that the kernel checks
(`decide +kernel`):

* every element is the product of one of 120 explicit *normal words*, because for every normal
  word `ω` and simple reflection `i` an explicit sequence of rewriting steps (cancellations
  `s i * s i = 1` and braid relations) turns `ω ++ [i]` into a normal word
  (`CoxeterMatrix.H₃.exists_elem_eq`);
* the 120 normal words give distinct elements, because they act by distinct permutations on the
  12 vertices of the icosahedron (`CoxeterMatrix.H₃.elem_injective`); this uses the
  homomorphism `cs.lift` to `Equiv.Perm (Fin 12)`.

## Main results

* `CoxeterMatrix.H₃.elem`: the enumeration `ℕ → W` of the elements.
* `CoxeterMatrix.H₃.elem_smul`: right multiplication by a simple reflection, as a table.
* `CoxeterMatrix.H₃.exists_elem_eq`, `CoxeterMatrix.H₃.elem_injective`: the enumeration is a
  bijection from `{0, …, 119}`.
* `CoxeterMatrix.H₃.isReflection_iff`: the reflections are the 15 elements `elem (reflIdx[k])`.
-/

@[expose] public section

namespace CoxeterMatrix.H₃

/-! ### Rewriting words with the Coxeter relations -/

/-- A letter, as an index of a simple reflection. -/
def toB (i : ℕ) : Fin 3 := ⟨i % 3, Nat.mod_lt _ (by norm_num)⟩

/-- The entries of the Coxeter matrix of type H₃. -/
def mN (i j : ℕ) : ℕ := CoxeterMatrix.H₃ (toB i) (toB j)

/-- The alternating word `[…, j, i, j]` of length `m`, ending in `j`, as in
`CoxeterSystem.alternatingWord`. -/
def altN (i j : ℕ) : ℕ → List ℕ
  | 0 => []
  | m + 1 => altN j i m ++ [j]

theorem map_altN (i j m : ℕ) :
    (altN i j m).map toB = CoxeterSystem.alternatingWord (toB i) (toB j) m := by
  induction m generalizing i j with
  | zero => rfl
  | succ m ih => simp [altN, CoxeterSystem.alternatingWord, ih]

/-- A rewriting step `(p, i, j)` at position `p`: for `i = j` the cancellation of `i i`, for
`i ≠ j` the braid relation replacing the alternating word ending in `j` of length `m i j` by the
one ending in `i`. -/
def applyOp (op : ℕ × ℕ × ℕ) (w : List ℕ) : Option (List ℕ) :=
  if op.2.1 < 3 ∧ op.2.2 < 3 then
    if op.2.1 = op.2.2 then
      if (w.drop op.1).take 2 = [op.2.1, op.2.1] then some (w.take op.1 ++ w.drop (op.1 + 2))
      else none
    else
      if (w.drop op.1).take (mN op.2.1 op.2.2) = altN op.2.1 op.2.2 (mN op.2.1 op.2.2) then
        some (w.take op.1 ++ altN op.2.2 op.2.1 (mN op.2.1 op.2.2) ++
          w.drop (op.1 + mN op.2.1 op.2.2))
      else none
  else none

/-- Apply a list of rewriting steps. -/
def applyOps : List (ℕ × ℕ × ℕ) → List ℕ → Option (List ℕ)
  | [], w => some w
  | op :: ops, w => (applyOp op w).bind (applyOps ops)

section rewriting

variable {W : Type*} [Group W] (cs : CoxeterSystem CoxeterMatrix.H₃ W)

theorem wordProd_applyOp {op : ℕ × ℕ × ℕ} {w w' : List ℕ} (h : applyOp op w = some w') :
    cs.wordProd (w.map toB) = cs.wordProd (w'.map toB) := by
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
    have : w = w.take p ++ altN i j (mN i j) ++ w.drop (p + mN i j) := by
      rw [← hw, ← List.drop_drop, List.append_assoc, List.take_append_drop, List.take_append_drop]
    conv_lhs => rw [this]
    simp only [List.map_append, CoxeterSystem.wordProd_append, map_altN]
    congr 2
    have h := cs.wordProd_braidWord_eq (toB i) (toB j)
    rw [CoxeterSystem.braidWord, CoxeterSystem.braidWord,
      CoxeterMatrix.H₃.symmetric (toB j) (toB i)] at h
    exact h

theorem wordProd_applyOps {ops : List (ℕ × ℕ × ℕ)} {w w' : List ℕ} (h : applyOps ops w = some w') :
    cs.wordProd (w.map toB) = cs.wordProd (w'.map toB) := by
  induction ops generalizing w with
  | nil => simp only [applyOps, Option.some.injEq] at h; rw [h]
  | cons op ops ih =>
    simp only [applyOps, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, h⟩ := h
    exact (wordProd_applyOp cs hv).trans (ih h)

end rewriting

/-! ### The enumeration of the elements -/

/-- The index of the product of the element `e` and the simple reflection `g`. -/
def smul (e g : ℕ) : ℕ := (smulTab >>> (7 * (3 * e + g % 3))) % 128

/-- The index of the product of the elements `e` and `f`. -/
def mulIdx (e f : ℕ) : ℕ := (words.getD f []).foldl smul e

/-- The check of the rewriting certificates with indices in `[lo, lo + len)`. -/
def checkCerts (lo len : ℕ) : Bool :=
  (List.range' lo len).all fun x =>
    decide (smul (x / 3) (x % 3) < 120) &&
      applyOps (certs.getD x []) (words.getD (x / 3) [] ++ [x % 3]) ==
        some (words.getD (smul (x / 3) (x % 3)) [])

theorem checkCerts_eq : checkCerts 0 360 = true := by decide +kernel

variable {W : Type*} [Group W] (cs : CoxeterSystem CoxeterMatrix.H₃ W)

/-- The element with index `e`, the product of the normal word `words[e]`. -/
def elem (e : ℕ) : W := cs.wordProd ((words.getD e []).map toB)

theorem elem_zero : elem cs 0 = 1 := by
  simp [elem, words, words0]

theorem smul_lt {e g : ℕ} (he : e < 120) : smul e g < 120 := by
  have := checkCerts_eq
  simp only [checkCerts, List.all_eq_true, List.mem_range'_1, Bool.and_eq_true,
    decide_eq_true_eq] at this
  have h := (this (3 * e + g % 3) ⟨Nat.zero_le _, by omega⟩).1
  have h1 : (3 * e + g % 3) / 3 = e := by omega
  have h2 : (3 * e + g % 3) % 3 = g % 3 := by omega
  rw [h1, h2] at h
  simpa [smul] using h

theorem elem_smul {e : ℕ} (he : e < 120) (g : ℕ) :
    elem cs (smul e g) = elem cs e * cs.simple (toB g) := by
  have := checkCerts_eq
  simp only [checkCerts, List.all_eq_true, List.mem_range'_1, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at this
  have h := (this (3 * e + g % 3) ⟨Nat.zero_le _, by omega⟩).2
  have h1 : (3 * e + g % 3) / 3 = e := by omega
  have h2 : (3 * e + g % 3) % 3 = g % 3 := by omega
  rw [h1, h2] at h
  have h3 : smul e (g % 3) = smul e g := by simp [smul]
  rw [h3] at h
  have := wordProd_applyOps cs h
  rw [elem, ← this]
  simp [CoxeterSystem.wordProd_append, elem, toB]

theorem mulIdx_spec {e : ℕ} (he : e < 120) (f : ℕ) :
    mulIdx e f < 120 ∧ elem cs (mulIdx e f) = elem cs e * elem cs f := by
  suffices ∀ (ω : List ℕ) (e : ℕ), e < 120 →
      ω.foldl smul e < 120 ∧ elem cs (ω.foldl smul e) = elem cs e * cs.wordProd (ω.map toB) from
    this _ e he
  intro ω
  induction ω with
  | nil => simp
  | cons g ω ih =>
    intro e he
    obtain ⟨h1, h2⟩ := ih (smul e g) (smul_lt he)
    refine ⟨h1, ?_⟩
    rw [List.foldl_cons, h2, elem_smul cs he, List.map_cons, CoxeterSystem.wordProd_cons,
      mul_assoc]

/-- Every element of `W` is one of the 120 elements `elem cs e`. -/
theorem exists_elem_eq (x : W) : ∃ e < 120, elem cs e = x := by
  induction x using cs.simple_induction_right with
  | one => exact ⟨0, by norm_num, elem_zero cs⟩
  | mul_simple_right x i ih =>
    obtain ⟨e, he, rfl⟩ := ih
    refine ⟨smul e i, smul_lt he, ?_⟩
    rw [elem_smul cs he]
    congr
    ext
    simp [toB, Nat.mod_eq_of_lt i.isLt]

/-! ### Injectivity, via the permutation representation on the vertices of the icosahedron -/

/-- The permutation of the vertices of the icosahedron given by the simple reflection `0`. -/
def gen0 : Equiv.Perm (Fin 12) := Function.Involutive.toPerm gen0Fun fun x => by revert x; decide

/-- The permutation of the vertices of the icosahedron given by the simple reflection `1`. -/
def gen1 : Equiv.Perm (Fin 12) := Function.Involutive.toPerm gen1Fun fun x => by revert x; decide

/-- The permutation of the vertices of the icosahedron given by the simple reflection `2`. -/
def gen2 : Equiv.Perm (Fin 12) := Function.Involutive.toPerm gen2Fun fun x => by revert x; decide

/-- The permutations of the vertices of the icosahedron given by the simple reflections. -/
def genPerm (i : Fin 3) : Equiv.Perm (Fin 12) := ![gen0, gen1, gen2] i

theorem isLiftable_genPerm : CoxeterMatrix.H₃.IsLiftable genPerm := by
  unfold CoxeterMatrix.IsLiftable
  decide +kernel

/-- A permutation of `Fin 12`, as the list of its values. -/
def code (p : Equiv.Perm (Fin 12)) : List ℕ := (List.finRange 12).map fun x => (p x : ℕ)

/-- The product of permutations, on lists of values. -/
def mulCode (a b : List ℕ) : List ℕ := b.map fun j => a.getD j 0

theorem code_mul (p q : Equiv.Perm (Fin 12)) : code (p * q) = mulCode (code p) (code q) := by
  refine List.ext_getElem (by simp [code, mulCode]) fun n h₁ h₂ => ?_
  simp [code, mulCode, List.getD_eq_getElem?_getD, Equiv.Perm.mul_apply]

theorem code_injective : Function.Injective code := by
  intro p q h
  ext x
  have := congrArg (fun l => l.getD x 0) h
  simpa [code] using this

theorem code_one : code 1 = List.range 12 := by decide

theorem code_genPerm (g : ℕ) : code (genPerm (toB g)) = genCodes.getD (g % 3) [] := by
  have : ∀ g' < 3, code (genPerm (toB g')) = genCodes.getD g' [] := by decide +kernel
  rw [← this _ (Nat.mod_lt _ (by norm_num))]
  simp [toB]

/-- The permutation of the word `ω`, computed on lists. -/
def wordCode (ω : List ℕ) : List ℕ :=
  ω.foldl (fun c g => mulCode c (genCodes.getD (g % 3) [])) (List.range 12)

theorem checkCodes : (List.range 120).all (fun e => wordCode (words.getD e []) == codes.getD e [])
    = true := by decide +kernel

theorem codes_nodup : codes.Nodup := by decide +kernel

theorem codes_length : codes.length = 120 := by decide +kernel

theorem elem_injective {e f : ℕ} (he : e < 120) (hf : f < 120) (h : elem cs e = elem cs f) :
    e = f := by
  let φ := cs.lift ⟨genPerm, isLiftable_genPerm⟩
  have key : ∀ (ω : List ℕ) (x : W), code (φ (x * cs.wordProd (ω.map toB))) =
      ω.foldl (fun c g => mulCode c (genCodes.getD (g % 3) [])) (code (φ x)) := by
    intro ω
    induction ω with
    | nil => simp
    | cons g ω ih =>
      intro x
      rw [List.map_cons, CoxeterSystem.wordProd_cons, ← mul_assoc, ih, List.foldl_cons, map_mul,
        code_mul, CoxeterSystem.lift_apply_simple, code_genPerm]
  have hc : ∀ e < 120, code (φ (elem cs e)) = codes.getD e [] := by
    intro e he
    have h := key (words.getD e []) 1
    rw [one_mul, map_one, code_one] at h
    rw [elem, h]
    have := checkCodes
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at this
    exact this e he
  have := congrArg (fun x => code (φ x)) h
  simp only [hc e he, hc f hf] at this
  rw [getD_eq_getElem' he, getD_eq_getElem' hf] at this
  exact (codes_nodup.getElem_inj_iff).1 this
where
  getD_eq_getElem' {e : ℕ} (he : e < 120) : codes.getD e [] = codes[e]'(codes_length ▸ he) := by
    simp [List.getElem?_eq_getElem (codes_length ▸ he)]

/-! ### Reflections -/

/-- The check of the reflection data: `reflConj` gives conjugators, and every conjugate of a
simple reflection is one of the 15 reflections. -/
def checkRefl : Bool :=
  (List.range 15).all (fun k =>
      decide ((reflConj.getD k (0, 0)).1 < 120) && decide ((reflConj.getD k (0, 0)).2 < 3) &&
      decide (reflIdx.getD k 0 < 120) &&
      mulIdx (reflIdx.getD k 0) (reflConj.getD k (0, 0)).1 ==
        smul (reflConj.getD k (0, 0)).1 (reflConj.getD k (0, 0)).2) &&
    (List.range 120).all fun e => (List.range 3).all fun i =>
      (List.range 15).any fun k => mulIdx (reflIdx.getD k 0) e == smul e i

theorem checkRefl_eq : checkRefl = true := by decide +kernel

/-- The `k`-th reflection. -/
def refl (k : ℕ) : W := elem cs (reflIdx.getD (k % 15) 0)

theorem reflIdx_lt {k : ℕ} (hk : k < 15) : reflIdx.getD k 0 < 120 := by
  have := checkRefl_eq
  simp only [checkRefl, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at this
  exact (this.1 k hk).1.2

theorem isReflection_iff (t : W) : cs.IsReflection t ↔ t ∈ Set.range (refl cs) := by
  have := checkRefl_eq
  simp only [checkRefl, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, List.any_eq_true] at this
  obtain ⟨h₁, h₂⟩ := this
  constructor
  · rintro ⟨w, i, rfl⟩
    obtain ⟨e, he, rfl⟩ := exists_elem_eq cs w
    obtain ⟨k, hk, hke⟩ := h₂ e he i i.isLt
    refine ⟨k, ?_⟩
    have h := congrArg (elem cs) hke
    rw [(mulIdx_spec cs (reflIdx_lt hk) e).2, elem_smul cs he] at h
    have hi : toB i = i := by ext; simp [toB, Nat.mod_eq_of_lt i.isLt]
    rw [hi] at h
    rw [refl, Nat.mod_eq_of_lt hk, eq_mul_inv_iff_mul_eq, h]
  · rintro ⟨k, rfl⟩
    have hk : k % 15 < 15 := Nat.mod_lt _ (by norm_num)
    obtain ⟨⟨⟨hx, hi⟩, _⟩, h⟩ := h₁ (k % 15) hk
    refine ⟨elem cs (reflConj.getD (k % 15) (0, 0)).1, toB (reflConj.getD (k % 15) (0, 0)).2, ?_⟩
    have h' := congrArg (elem cs) h
    rw [(mulIdx_spec cs (reflIdx_lt hk) _).2, elem_smul cs hx] at h'
    rw [refl, eq_mul_inv_iff_mul_eq, h']

end CoxeterMatrix.H₃
