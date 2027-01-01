/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.GroupTheory.Coxeter.Inversion
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fin.VecNotation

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

/-! ### Data -/

/-- The permutation of the vertices of the icosahedron given by the simple reflection `0`. -/
def gen0Fun : Fin 12 → Fin 12 := ![0, 1, 7, 8, 11, 6, 5, 2, 3, 9, 10, 4]

/-- The permutation of the vertices of the icosahedron given by the simple reflection `1`. -/
def gen1Fun : Fin 12 → Fin 12 := ![4, 8, 2, 3, 0, 10, 6, 9, 1, 7, 5, 11]

/-- The permutation of the vertices of the icosahedron given by the simple reflection `2`. -/
def gen2Fun : Fin 12 → Fin 12 := ![1, 0, 2, 5, 4, 3, 8, 7, 6, 10, 9, 11]

/-- A chunk of `words`. -/
def words0 : List (List ℕ) := [
  [],
  [0],
  [1],
  [2],
  [0, 1],
  [0, 2],
  [1, 0],
  [1, 2],
  [2, 1],
  [0, 1, 0],
  [0, 1, 2],
  [0, 2, 1],
  [1, 0, 2],
  [1, 2, 1],
  [2, 1, 0],
  [2, 1, 2],
  [0, 1, 0, 2],
  [0, 1, 2, 1],
  [0, 2, 1, 0],
  [0, 2, 1, 2],
  [1, 0, 2, 1],
  [1, 2, 1, 0],
  [1, 2, 1, 2],
  [2, 1, 0, 2],
  [2, 1, 2, 1],
  [0, 1, 0, 2, 1],
  [0, 1, 2, 1, 0],
  [0, 1, 2, 1, 2],
  [0, 2, 1, 0, 2],
  [0, 2, 1, 2, 1],
  [1, 0, 2, 1, 0],
  [1, 0, 2, 1, 2],
  [1, 2, 1, 0, 2],
  [1, 2, 1, 2, 1],
  [2, 1, 0, 2, 1],
  [2, 1, 2, 1, 0],
  [0, 1, 0, 2, 1, 0],
  [0, 1, 0, 2, 1, 2],
  [0, 1, 2, 1, 0, 2],
  [0, 1, 2, 1, 2, 1]]

/-- A chunk of `words`. -/
def words1 : List (List ℕ) := [
  [0, 2, 1, 0, 2, 1],
  [0, 2, 1, 2, 1, 0],
  [1, 0, 2, 1, 0, 2],
  [1, 0, 2, 1, 2, 1],
  [1, 2, 1, 0, 2, 1],
  [1, 2, 1, 2, 1, 0],
  [2, 1, 0, 2, 1, 0],
  [2, 1, 0, 2, 1, 2],
  [0, 1, 0, 2, 1, 0, 2],
  [0, 1, 0, 2, 1, 2, 1],
  [0, 1, 2, 1, 0, 2, 1],
  [0, 1, 2, 1, 2, 1, 0],
  [0, 2, 1, 0, 2, 1, 0],
  [0, 2, 1, 0, 2, 1, 2],
  [1, 0, 2, 1, 0, 2, 1],
  [1, 0, 2, 1, 2, 1, 0],
  [1, 2, 1, 0, 2, 1, 0],
  [1, 2, 1, 0, 2, 1, 2],
  [2, 1, 0, 2, 1, 0, 2],
  [2, 1, 0, 2, 1, 2, 1],
  [0, 1, 0, 2, 1, 0, 2, 1],
  [0, 1, 0, 2, 1, 2, 1, 0],
  [0, 1, 2, 1, 0, 2, 1, 0],
  [0, 1, 2, 1, 0, 2, 1, 2],
  [0, 2, 1, 0, 2, 1, 0, 2],
  [0, 2, 1, 0, 2, 1, 2, 1],
  [1, 0, 2, 1, 0, 2, 1, 0],
  [1, 0, 2, 1, 0, 2, 1, 2],
  [1, 2, 1, 0, 2, 1, 0, 2],
  [1, 2, 1, 0, 2, 1, 2, 1],
  [2, 1, 0, 2, 1, 0, 2, 1],
  [2, 1, 0, 2, 1, 2, 1, 0],
  [0, 1, 0, 2, 1, 0, 2, 1, 0],
  [0, 1, 0, 2, 1, 0, 2, 1, 2],
  [0, 1, 2, 1, 0, 2, 1, 0, 2],
  [0, 1, 2, 1, 0, 2, 1, 2, 1],
  [0, 2, 1, 0, 2, 1, 0, 2, 1],
  [0, 2, 1, 0, 2, 1, 2, 1, 0],
  [1, 0, 2, 1, 0, 2, 1, 0, 2],
  [1, 0, 2, 1, 0, 2, 1, 2, 1]]

/-- A chunk of `words`. -/
def words2 : List (List ℕ) := [
  [1, 2, 1, 0, 2, 1, 0, 2, 1],
  [1, 2, 1, 0, 2, 1, 2, 1, 0],
  [2, 1, 0, 2, 1, 0, 2, 1, 0],
  [2, 1, 0, 2, 1, 0, 2, 1, 2],
  [0, 1, 0, 2, 1, 0, 2, 1, 0, 2],
  [0, 1, 0, 2, 1, 0, 2, 1, 2, 1],
  [0, 1, 2, 1, 0, 2, 1, 0, 2, 1],
  [0, 1, 2, 1, 0, 2, 1, 2, 1, 0],
  [0, 2, 1, 0, 2, 1, 0, 2, 1, 0],
  [0, 2, 1, 0, 2, 1, 0, 2, 1, 2],
  [1, 0, 2, 1, 0, 2, 1, 0, 2, 1],
  [1, 0, 2, 1, 0, 2, 1, 2, 1, 0],
  [1, 2, 1, 0, 2, 1, 0, 2, 1, 0],
  [1, 2, 1, 0, 2, 1, 0, 2, 1, 2],
  [2, 1, 0, 2, 1, 0, 2, 1, 0, 2],
  [0, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1],
  [0, 1, 0, 2, 1, 0, 2, 1, 2, 1, 0],
  [0, 1, 2, 1, 0, 2, 1, 0, 2, 1, 0],
  [0, 1, 2, 1, 0, 2, 1, 0, 2, 1, 2],
  [0, 2, 1, 0, 2, 1, 0, 2, 1, 0, 2],
  [1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 0],
  [1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 2],
  [1, 2, 1, 0, 2, 1, 0, 2, 1, 0, 2],
  [2, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1],
  [0, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 0],
  [0, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 2],
  [0, 1, 2, 1, 0, 2, 1, 0, 2, 1, 0, 2],
  [0, 2, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1],
  [1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 0, 2],
  [1, 2, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1],
  [2, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 2],
  [0, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 0, 2],
  [0, 1, 2, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1],
  [0, 2, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 2],
  [1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1],
  [1, 2, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 2],
  [0, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1],
  [0, 1, 2, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 2],
  [1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 2],
  [0, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 2]]

/-- Normal words (shortest words, in breadth-first order) for the 120 elements of `W(H₃)`; the letters are the indices of the simple reflections. -/
def words : List (List ℕ) := words0 ++ words1 ++ words2

/-- The table of right multiplication by the simple reflections: entry `3 * e + i`, with `7` bits per entry, is the index of the product of the element `e` and `s i`. -/
def smulTab : ℕ := 359975390288089432705709844810122585333684790068416542974869358504216506955064588107210206881075198295241813882120074823220089338635933254606847607219963161953397900912563101915678449294645633439792221786859582586665073253597839065609489583398277328775304917574363742370230485520983184766811062682186743827415153432234960553478368534112326964656444937430120153402439065562537463722289391587104353583040492596582346876560430847492279407019588507131824495106169923470896566116684079137794255544452164508962128872367112950174721067055945000382764633578535009134097687937610570969037331950378968142970323152582796886630123319598048652107161144642056663988894364978893886639369458108510919822717567639427289478365891213976384074533006491687747697404611694939914497

/-- A chunk of `certs`. -/
def certs0 : List (List (ℕ × ℕ × ℕ)) := [
  [],
  [],
  [],
  [(0, 0, 0)],
  [],
  [],
  [],
  [(0, 1, 1)],
  [],
  [(0, 2, 0)],
  [],
  [(0, 2, 2)],
  [],
  [(1, 1, 1)],
  [],
  [(0, 0, 2), (1, 0, 0)],
  [],
  [(1, 2, 2)],
  [(1, 0, 0)],
  [(0, 0, 1)],
  [],
  [(1, 2, 0)],
  [],
  [(1, 2, 2)],
  [],
  [(1, 1, 1)],
  [],
  [(2, 0, 0)],
  [(0, 1, 0), (2, 1, 1)],
  [],
  [(2, 2, 0)],
  [],
  [(2, 2, 2)],
  [],
  [(2, 1, 1)],
  [],
  [(1, 0, 2), (2, 0, 0)],
  [],
  [(2, 2, 2)],
  [],
  [(2, 1, 1)],
  [],
  [(2, 0, 0)],
  [(1, 0, 1), (0, 2, 0)],
  [],
  [(2, 2, 0)],
  [],
  [(2, 2, 2)],
  [(2, 0, 2), (3, 0, 0)],
  [],
  [(3, 2, 2)],
  [],
  [(3, 1, 1)],
  [],
  [(3, 0, 0)],
  [(0, 0, 2), (1, 1, 0), (3, 1, 1)],
  [],
  [(3, 2, 0)],
  [],
  [(3, 2, 2)],
  [],
  [(3, 1, 1)],
  [],
  [(3, 0, 0)],
  [(2, 0, 1), (1, 2, 0)],
  [],
  [(3, 2, 0)],
  [],
  [(3, 2, 2)],
  [(2, 0, 2), (3, 0, 0)],
  [],
  [(3, 2, 2)],
  [],
  [(3, 1, 1)],
  [(0, 1, 2)],
  [],
  [(4, 1, 1)],
  [],
  [(4, 0, 0)],
  [(3, 0, 1), (2, 2, 0)],
  [],
  [(4, 2, 0)],
  [],
  [(4, 2, 2)],
  [(3, 0, 2), (4, 0, 0)],
  [],
  [(4, 2, 2)],
  [],
  [(4, 1, 1)],
  [(1, 1, 2)],
  [(4, 0, 0)],
  [(1, 0, 2), (2, 1, 0), (4, 1, 1)],
  [],
  [(4, 2, 0)],
  [],
  [(4, 2, 2)],
  [(3, 0, 2), (4, 0, 0)],
  [],
  [(4, 2, 2)],
  [],
  [(4, 1, 1)],
  [(0, 2, 1), (4, 2, 2)],
  [],
  [(4, 1, 1)],
  [],
  [(4, 0, 0)],
  [(3, 0, 1), (2, 2, 0)],
  [(4, 0, 2), (0, 1, 2)],
  [(5, 0, 0)],
  [(2, 0, 2), (3, 1, 0), (5, 1, 1)],
  [],
  [(5, 2, 0)],
  [],
  [(5, 2, 2)],
  [(4, 0, 2), (5, 0, 0)],
  [],
  [(5, 2, 2)],
  [],
  [(5, 1, 1)],
  [(1, 2, 1), (5, 2, 2)]]

/-- A chunk of `certs`. -/
def certs1 : List (List (ℕ × ℕ × ℕ)) := [
  [],
  [(5, 1, 1)],
  [],
  [(5, 0, 0)],
  [(4, 0, 1), (3, 2, 0)],
  [(5, 0, 2), (1, 1, 2)],
  [(4, 0, 2), (5, 0, 0)],
  [],
  [(5, 2, 2)],
  [],
  [(5, 1, 1)],
  [(2, 1, 2), (0, 0, 1)],
  [],
  [(5, 1, 1)],
  [],
  [(5, 0, 0)],
  [(4, 0, 1), (3, 2, 0)],
  [(0, 2, 1), (4, 2, 0), (5, 2, 2)],
  [(5, 0, 0)],
  [(2, 0, 2), (3, 1, 0), (5, 1, 1)],
  [],
  [(5, 2, 0)],
  [],
  [(5, 2, 2)],
  [(5, 0, 2), (6, 0, 0)],
  [],
  [(6, 2, 2)],
  [],
  [(6, 1, 1)],
  [(0, 1, 0), (2, 2, 1), (6, 2, 2)],
  [],
  [(6, 1, 1)],
  [],
  [(6, 0, 0)],
  [(5, 0, 1), (4, 2, 0)],
  [(1, 2, 1), (5, 2, 0), (6, 2, 2)],
  [(6, 0, 0)],
  [(3, 0, 2), (4, 1, 0), (6, 1, 1)],
  [],
  [(6, 2, 0)],
  [],
  [(6, 2, 2)],
  [],
  [(6, 1, 1)],
  [],
  [(6, 0, 0)],
  [(5, 0, 1), (4, 2, 0)],
  [(6, 0, 2), (2, 1, 2), (0, 0, 1)],
  [(6, 0, 0)],
  [(3, 0, 2), (4, 1, 0), (6, 1, 1)],
  [],
  [(6, 2, 0)],
  [],
  [(6, 2, 2)],
  [(5, 0, 2), (6, 0, 0)],
  [],
  [(6, 2, 2)],
  [],
  [(6, 1, 1)],
  [(3, 1, 2), (1, 0, 1), (0, 2, 0)],
  [],
  [(7, 1, 1)],
  [],
  [(7, 0, 0)],
  [(6, 0, 1), (5, 2, 0)],
  [(0, 1, 0), (2, 2, 1), (6, 2, 0), (7, 2, 2)],
  [(7, 0, 0)],
  [(4, 0, 2), (5, 1, 0), (7, 1, 1)],
  [],
  [(7, 2, 0)],
  [],
  [(7, 2, 2)],
  [(6, 0, 2), (7, 0, 0)],
  [],
  [(7, 2, 2)],
  [],
  [(7, 1, 1)],
  [(0, 0, 2), (1, 1, 0), (3, 2, 1), (7, 2, 2)],
  [(7, 0, 0)],
  [(4, 0, 2), (5, 1, 0), (7, 1, 1)],
  [],
  [(7, 2, 0)],
  [],
  [(7, 2, 2)],
  [(6, 0, 2), (7, 0, 0)],
  [],
  [(7, 2, 2)],
  [],
  [(7, 1, 1)],
  [(4, 1, 2), (2, 0, 1), (1, 2, 0)],
  [],
  [(7, 1, 1)],
  [],
  [(7, 0, 0)],
  [(6, 0, 1), (5, 2, 0)],
  [(7, 0, 2), (3, 1, 2), (1, 0, 1), (0, 2, 0)],
  [(8, 0, 0)],
  [(5, 0, 2), (6, 1, 0), (8, 1, 1)],
  [],
  [(8, 2, 0)],
  [],
  [(8, 2, 2)],
  [(7, 0, 2), (8, 0, 0)],
  [],
  [(8, 2, 2)],
  [],
  [(8, 1, 1)],
  [(5, 1, 2), (3, 0, 1), (2, 2, 0)],
  [],
  [(8, 1, 1)],
  [],
  [(8, 0, 0)],
  [(7, 0, 1), (6, 2, 0)],
  [(0, 0, 2), (1, 1, 0), (3, 2, 1), (7, 2, 0), (8, 2, 2)],
  [(7, 0, 2), (8, 0, 0)],
  [],
  [(8, 2, 2)],
  [],
  [(8, 1, 1)],
  [(1, 0, 2), (2, 1, 0), (4, 2, 1), (8, 2, 2)]]

/-- A chunk of `certs`. -/
def certs2 : List (List (ℕ × ℕ × ℕ)) := [
  [],
  [(8, 1, 1)],
  [],
  [(8, 0, 0)],
  [(7, 0, 1), (6, 2, 0)],
  [(8, 0, 2), (4, 1, 2), (2, 0, 1), (1, 2, 0)],
  [(8, 0, 0)],
  [(5, 0, 2), (6, 1, 0), (8, 1, 1)],
  [],
  [(8, 2, 0)],
  [(2, 0, 2), (3, 1, 0), (5, 2, 1), (4, 0, 2), (0, 1, 2), (4, 0, 1), (3, 2, 0)],
  [(8, 2, 2)],
  [(8, 0, 2), (9, 0, 0)],
  [],
  [(9, 2, 2)],
  [],
  [(9, 1, 1)],
  [(2, 0, 2), (3, 1, 0), (5, 2, 1), (9, 2, 2)],
  [],
  [(9, 1, 1)],
  [],
  [(9, 0, 0)],
  [(8, 0, 1), (7, 2, 0)],
  [(9, 0, 2), (5, 1, 2), (3, 0, 1), (2, 2, 0)],
  [(9, 0, 0)],
  [(6, 0, 2), (7, 1, 0), (9, 1, 1)],
  [],
  [(9, 2, 0)],
  [(3, 0, 2), (4, 1, 0), (6, 2, 1), (5, 0, 2), (1, 1, 2), (5, 0, 1), (4, 2, 0)],
  [(9, 2, 2)],
  [],
  [(9, 1, 1)],
  [],
  [(9, 0, 0)],
  [(8, 0, 1), (7, 2, 0)],
  [(1, 0, 2), (2, 1, 0), (4, 2, 1), (8, 2, 0), (9, 2, 2)],
  [(9, 0, 0)],
  [(6, 0, 2), (7, 1, 0), (9, 1, 1)],
  [],
  [(9, 2, 0)],
  [(3, 0, 2), (4, 1, 0), (0, 2, 1), (4, 2, 0), (5, 1, 2), (9, 1, 1), (3, 0, 1), (2, 2, 0)],
  [(9, 2, 2)],
  [(8, 0, 2), (9, 0, 0)],
  [],
  [(9, 2, 2)],
  [],
  [(10, 1, 1)],
  [],
  [(10, 0, 0)],
  [(9, 0, 1), (8, 2, 0)],
  [(2, 0, 2), (3, 1, 0), (5, 2, 1), (9, 2, 0), (10, 2, 2)],
  [(10, 0, 0)],
  [(7, 0, 2), (8, 1, 0), (10, 1, 1)],
  [],
  [(10, 2, 0)],
  [(4, 0, 2), (5, 1, 0), (1, 2, 1), (5, 2, 0), (6, 1, 2), (10, 1, 1), (4, 0, 1), (3, 2, 0)],
  [(10, 2, 2)],
  [(9, 0, 2), (10, 0, 0)],
  [],
  [(10, 2, 2)],
  [(10, 0, 0)],
  [(7, 0, 2), (8, 1, 0), (10, 1, 1)],
  [],
  [(10, 2, 0)],
  [(4, 0, 2), (5, 1, 0), (7, 2, 1), (6, 0, 2), (2, 1, 2), (0, 0, 1), (6, 0, 1), (5, 2, 0)],
  [(10, 2, 2)],
  [(9, 0, 2), (10, 0, 0)],
  [],
  [(10, 2, 2)],
  [(2, 0, 2), (8, 0, 2), (3, 1, 0), (9, 1, 0), (5, 2, 1), (4, 0, 2), (0, 1, 2), (4, 0, 1), (3, 2, 0), (9, 2, 0)],
  [(10, 1, 1)],
  [],
  [(11, 0, 0)],
  [(8, 0, 2), (9, 1, 0), (11, 1, 1)],
  [],
  [(11, 2, 0)],
  [(5, 0, 2), (0, 1, 0), (6, 1, 0), (2, 2, 1), (6, 2, 0), (7, 1, 2), (11, 1, 1), (5, 0, 1), (4, 2, 0)],
  [(11, 2, 2)],
  [(10, 0, 2), (11, 0, 0)],
  [],
  [(11, 2, 2)],
  [(3, 0, 2), (9, 0, 2), (4, 1, 0), (10, 1, 0), (6, 2, 1), (5, 0, 2), (1, 1, 2), (5, 0, 1), (4, 2, 0), (10, 2, 0)],
  [(11, 1, 1)],
  [],
  [(10, 0, 2), (11, 0, 0)],
  [],
  [(11, 2, 2)],
  [(3, 0, 2), (9, 0, 2), (4, 1, 0), (0, 2, 1), (4, 2, 0), (5, 1, 2), (9, 0, 1), (11, 0, 0), (3, 0, 1), (2, 2, 0), (8, 2, 0)],
  [(11, 1, 1)],
  [],
  [(2, 0, 2), (8, 0, 2), (3, 1, 0), (11, 2, 0), (9, 1, 0), (5, 2, 1), (4, 0, 2), (0, 1, 2), (4, 0, 1), (3, 2, 0), (9, 2, 0)],
  [(5, 0, 2), (6, 1, 0), (8, 2, 1), (7, 0, 2), (3, 1, 2), (1, 0, 1), (7, 0, 1), (0, 2, 0), (6, 2, 0)],
  [(11, 2, 2)],
  [(11, 0, 2), (12, 0, 0)],
  [],
  [(12, 2, 2)],
  [(4, 0, 2), (10, 0, 2), (5, 1, 0), (1, 2, 1), (5, 2, 0), (6, 1, 2), (10, 0, 1), (12, 0, 0), (4, 0, 1), (3, 2, 0), (9, 2, 0)],
  [(12, 1, 1)],
  [],
  [(3, 0, 2), (9, 0, 2), (4, 1, 0), (12, 2, 0), (10, 1, 0), (6, 2, 1), (5, 0, 2), (1, 1, 2), (5, 0, 1), (4, 2, 0), (10, 2, 0)],
  [(0, 0, 2), (6, 0, 2), (1, 1, 0), (7, 1, 0), (3, 2, 1), (7, 2, 0), (8, 1, 2), (12, 1, 1), (6, 0, 1), (5, 2, 0)],
  [(12, 2, 2)],
  [(4, 0, 2), (10, 0, 2), (5, 1, 0), (11, 1, 0), (7, 2, 1), (6, 0, 2), (2, 1, 2), (0, 0, 1), (6, 0, 1), (5, 2, 0), (11, 2, 0)],
  [(12, 1, 1)],
  [],
  [(3, 0, 2), (9, 0, 2), (4, 1, 0), (0, 2, 1), (4, 2, 0), (5, 1, 2), (9, 0, 1), (11, 0, 2), (12, 0, 0), (3, 0, 1), (2, 2, 0), (8, 2, 0)],
  [(6, 0, 2), (7, 1, 0), (9, 2, 1), (8, 0, 2), (4, 1, 2), (2, 0, 1), (8, 0, 1), (1, 2, 0), (7, 2, 0)],
  [(12, 2, 2)],
  [(5, 0, 2), (11, 0, 2), (0, 1, 0), (6, 1, 0), (2, 2, 1), (6, 2, 0), (7, 1, 2), (11, 0, 1), (13, 0, 0), (5, 0, 1), (4, 2, 0), (10, 2, 0)],
  [(13, 1, 1)],
  [],
  [(4, 0, 2), (10, 0, 2), (5, 1, 0), (1, 2, 1), (5, 2, 0), (6, 1, 2), (10, 0, 1), (12, 0, 2), (13, 0, 0), (4, 0, 1), (3, 2, 0), (9, 2, 0)],
  [(7, 0, 2), (8, 1, 0), (10, 2, 1), (9, 0, 2), (5, 1, 2), (3, 0, 1), (9, 0, 1), (2, 2, 0), (8, 2, 0)],
  [(13, 2, 2)],
  [(4, 0, 2), (10, 0, 2), (5, 1, 0), (13, 2, 0), (11, 1, 0), (7, 2, 1), (6, 0, 2), (2, 1, 2), (0, 0, 1), (6, 0, 1), (5, 2, 0), (11, 2, 0)],
  [(1, 0, 2), (7, 0, 2), (2, 1, 0), (8, 1, 0), (4, 2, 1), (8, 2, 0), (9, 1, 2), (13, 1, 1), (7, 0, 1), (6, 2, 0)],
  [(13, 2, 2)],
  [(5, 0, 2), (11, 0, 2), (0, 1, 0), (6, 1, 0), (2, 2, 1), (6, 2, 0), (7, 1, 2), (11, 0, 1), (13, 0, 2), (14, 0, 0), (5, 0, 1), (4, 2, 0), (10, 2, 0)],
  [(2, 0, 2), (8, 0, 2), (3, 1, 0), (9, 1, 0), (5, 2, 1), (9, 2, 0), (10, 1, 2), (14, 1, 1), (8, 0, 1), (7, 2, 0)],
  [(14, 2, 2)]]

/-- For every element `e` and simple reflection `i`, at index `3 * e + i`, a list of rewriting steps taking `words[e] ++ [i]` to `words[smul e i]`. -/
def certs : List (List (ℕ × ℕ × ℕ)) := certs0 ++ certs1 ++ certs2

/-- A chunk of `codes`. -/
def codes0 : List (List ℕ) := [
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
  [0, 1, 7, 8, 11, 6, 5, 2, 3, 9, 10, 4],
  [4, 8, 2, 3, 0, 10, 6, 9, 1, 7, 5, 11],
  [1, 0, 2, 5, 4, 3, 8, 7, 6, 10, 9, 11],
  [11, 3, 7, 8, 0, 10, 5, 9, 1, 2, 6, 4],
  [1, 0, 7, 6, 11, 8, 3, 2, 5, 10, 9, 4],
  [4, 8, 9, 1, 11, 6, 10, 2, 3, 7, 5, 0],
  [8, 4, 2, 10, 0, 3, 1, 9, 6, 5, 7, 11],
  [4, 6, 2, 5, 1, 9, 8, 10, 0, 7, 3, 11],
  [11, 3, 9, 1, 4, 5, 10, 7, 8, 2, 6, 0],
  [3, 11, 7, 10, 0, 8, 1, 9, 5, 6, 2, 4],
  [11, 5, 7, 6, 1, 9, 3, 10, 0, 2, 8, 4],
  [8, 4, 9, 6, 11, 1, 3, 2, 10, 5, 7, 0],
  [0, 6, 2, 10, 8, 7, 1, 5, 4, 9, 3, 11],
  [4, 6, 10, 0, 11, 8, 9, 2, 5, 7, 3, 1],
  [6, 4, 2, 9, 1, 5, 0, 10, 8, 3, 7, 11],
  [3, 11, 9, 5, 4, 1, 8, 7, 10, 6, 2, 0],
  [0, 5, 7, 10, 3, 2, 1, 6, 11, 9, 8, 4],
  [11, 5, 10, 0, 4, 3, 9, 7, 6, 2, 8, 1],
  [5, 11, 7, 9, 1, 6, 0, 10, 3, 8, 2, 4],
  [11, 10, 9, 6, 8, 7, 3, 5, 4, 2, 1, 0],
  [0, 6, 5, 4, 11, 1, 7, 2, 10, 9, 3, 8],
  [6, 0, 2, 7, 8, 10, 4, 5, 1, 3, 9, 11],
  [6, 4, 10, 8, 11, 0, 5, 2, 9, 3, 7, 1],
  [1, 8, 2, 9, 6, 7, 0, 3, 4, 10, 5, 11],
  [4, 10, 9, 5, 3, 2, 8, 6, 11, 7, 1, 0],
  [0, 5, 6, 11, 4, 1, 2, 7, 10, 9, 8, 3],
  [5, 0, 7, 2, 3, 10, 11, 6, 1, 8, 9, 4],
  [5, 11, 10, 3, 4, 0, 6, 7, 9, 8, 2, 1],
  [1, 3, 7, 9, 5, 2, 0, 8, 11, 10, 6, 4],
  [11, 10, 5, 4, 0, 3, 7, 9, 6, 2, 1, 8],
  [10, 11, 9, 7, 8, 6, 4, 5, 3, 1, 2, 0],
  [6, 0, 5, 1, 11, 4, 10, 2, 7, 3, 9, 8],
  [8, 1, 2, 7, 6, 9, 4, 3, 0, 5, 10, 11],
  [11, 9, 10, 8, 6, 7, 5, 3, 4, 2, 0, 1],
  [1, 8, 3, 4, 11, 0, 7, 2, 9, 10, 5, 6],
  [4, 10, 6, 11, 0, 8, 2, 9, 5, 7, 1, 3],
  [10, 4, 9, 2, 3, 5, 11, 6, 8, 1, 7, 0],
  [5, 0, 6, 1, 4, 11, 10, 7, 2, 8, 9, 3],
  [3, 1, 7, 2, 5, 9, 11, 8, 0, 6, 10, 4]]

/-- A chunk of `codes`. -/
def codes1 : List (List ℕ) := [
  [4, 9, 10, 3, 5, 2, 6, 8, 11, 7, 0, 1],
  [1, 3, 8, 11, 4, 0, 2, 7, 9, 10, 6, 5],
  [10, 11, 5, 3, 0, 4, 6, 9, 7, 1, 2, 8],
  [8, 3, 9, 7, 10, 2, 4, 1, 11, 5, 6, 0],
  [11, 7, 5, 1, 6, 9, 10, 3, 0, 2, 4, 8],
  [8, 1, 3, 0, 11, 4, 9, 2, 7, 5, 10, 6],
  [11, 9, 3, 4, 1, 5, 7, 10, 8, 2, 0, 6],
  [9, 11, 10, 7, 6, 8, 4, 3, 5, 0, 2, 1],
  [10, 4, 6, 8, 0, 11, 5, 9, 2, 1, 7, 3],
  [3, 8, 9, 2, 10, 7, 11, 1, 4, 6, 5, 0],
  [4, 2, 6, 1, 5, 9, 10, 8, 0, 7, 11, 3],
  [3, 1, 8, 0, 4, 11, 9, 7, 2, 6, 10, 5],
  [4, 9, 8, 11, 1, 6, 2, 10, 3, 7, 0, 5],
  [9, 4, 10, 2, 5, 3, 11, 8, 6, 0, 7, 1],
  [0, 7, 5, 3, 10, 2, 6, 1, 11, 9, 4, 8],
  [8, 3, 1, 11, 0, 4, 2, 9, 7, 5, 6, 10],
  [11, 7, 3, 0, 8, 10, 9, 5, 1, 2, 4, 6],
  [7, 11, 5, 9, 6, 1, 0, 3, 10, 4, 2, 8],
  [9, 11, 3, 5, 1, 4, 8, 10, 7, 0, 2, 6],
  [6, 5, 10, 7, 9, 2, 4, 0, 11, 3, 8, 1],
  [0, 2, 6, 8, 10, 7, 5, 1, 4, 9, 11, 3],
  [3, 8, 1, 4, 0, 11, 7, 9, 2, 6, 5, 10],
  [4, 2, 8, 0, 3, 10, 9, 6, 1, 7, 11, 5],
  [2, 4, 6, 9, 5, 1, 0, 8, 10, 11, 7, 3],
  [9, 4, 8, 6, 1, 11, 3, 10, 2, 0, 7, 5],
  [5, 6, 10, 2, 9, 7, 11, 0, 4, 8, 3, 1],
  [0, 7, 1, 11, 8, 6, 2, 5, 3, 9, 4, 10],
  [7, 0, 5, 2, 10, 3, 11, 1, 6, 4, 9, 8],
  [7, 11, 3, 10, 8, 0, 1, 5, 9, 4, 2, 6],
  [6, 10, 5, 9, 7, 2, 0, 4, 11, 3, 1, 8],
  [1, 7, 3, 5, 9, 2, 8, 0, 11, 10, 4, 6],
  [6, 5, 0, 11, 1, 4, 2, 10, 7, 3, 8, 9],
  [0, 2, 1, 4, 3, 5, 7, 6, 8, 9, 11, 10],
  [2, 0, 6, 7, 10, 8, 4, 1, 5, 11, 9, 3],
  [2, 4, 8, 10, 3, 0, 1, 6, 9, 11, 7, 5],
  [5, 10, 6, 9, 2, 7, 0, 11, 4, 8, 1, 3],
  [1, 2, 8, 6, 9, 7, 3, 0, 4, 10, 11, 5],
  [5, 6, 0, 4, 1, 11, 7, 10, 2, 8, 3, 9],
  [7, 0, 1, 6, 8, 11, 3, 5, 2, 4, 9, 10],
  [10, 6, 5, 2, 7, 9, 11, 4, 0, 1, 3, 8]]

/-- A chunk of `codes`. -/
def codes2 : List (List ℕ) := [
  [8, 9, 3, 10, 7, 2, 1, 4, 11, 5, 0, 6],
  [6, 10, 4, 11, 8, 0, 2, 5, 9, 3, 1, 7],
  [1, 7, 0, 11, 6, 8, 2, 3, 5, 10, 4, 9],
  [7, 1, 3, 2, 9, 5, 11, 0, 8, 4, 10, 6],
  [2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10],
  [10, 5, 6, 7, 2, 9, 4, 11, 0, 1, 8, 3],
  [3, 9, 8, 10, 2, 7, 1, 11, 4, 6, 0, 5],
  [5, 10, 11, 4, 3, 0, 7, 6, 9, 8, 1, 2],
  [1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9],
  [2, 1, 8, 7, 9, 6, 4, 0, 3, 11, 10, 5],
  [8, 2, 1, 6, 7, 9, 3, 4, 0, 5, 11, 10],
  [10, 6, 4, 0, 8, 11, 9, 5, 2, 1, 3, 7],
  [8, 9, 4, 11, 6, 1, 2, 3, 10, 5, 0, 7],
  [9, 8, 3, 2, 7, 10, 11, 4, 1, 0, 5, 6],
  [7, 1, 0, 8, 6, 11, 5, 3, 2, 4, 10, 9],
  [3, 7, 1, 5, 2, 9, 8, 11, 0, 6, 4, 10],
  [10, 5, 11, 0, 3, 4, 9, 6, 7, 1, 8, 2],
  [3, 9, 11, 4, 5, 1, 7, 8, 10, 6, 0, 2],
  [9, 3, 8, 7, 2, 10, 4, 11, 1, 0, 6, 5],
  [2, 1, 0, 3, 5, 4, 6, 8, 7, 11, 10, 9],
  [8, 2, 4, 0, 10, 3, 9, 1, 6, 5, 11, 7],
  [2, 8, 1, 9, 7, 6, 0, 4, 3, 11, 5, 10],
  [9, 8, 4, 1, 6, 11, 10, 3, 2, 0, 5, 7],
  [6, 2, 0, 8, 7, 10, 5, 4, 1, 3, 11, 9],
  [3, 7, 11, 0, 10, 8, 9, 1, 5, 6, 4, 2],
  [7, 3, 1, 9, 2, 5, 0, 11, 8, 4, 6, 10],
  [9, 3, 11, 1, 5, 4, 10, 8, 7, 0, 6, 2],
  [5, 7, 0, 3, 2, 10, 6, 11, 1, 8, 4, 9],
  [2, 8, 4, 3, 10, 0, 6, 1, 9, 11, 5, 7],
  [6, 2, 4, 1, 9, 5, 10, 0, 8, 3, 11, 7],
  [2, 6, 0, 10, 7, 8, 1, 4, 5, 11, 3, 9],
  [7, 3, 11, 8, 10, 0, 5, 1, 9, 4, 6, 2],
  [5, 7, 11, 1, 9, 6, 10, 0, 3, 8, 4, 2],
  [7, 5, 0, 10, 2, 3, 1, 11, 6, 4, 8, 9],
  [10, 9, 4, 3, 2, 5, 6, 11, 8, 1, 0, 7],
  [2, 6, 4, 5, 9, 1, 8, 0, 10, 11, 3, 7],
  [10, 9, 11, 8, 7, 6, 5, 4, 3, 1, 0, 2],
  [7, 5, 11, 6, 9, 1, 3, 0, 10, 4, 8, 2],
  [9, 10, 4, 5, 2, 3, 8, 11, 6, 0, 1, 7],
  [9, 10, 11, 6, 7, 8, 3, 4, 5, 0, 1, 2]]

/-- The permutations of the vertices of the icosahedron given by the 120 elements. -/
def codes : List (List ℕ) := codes0 ++ codes1 ++ codes2

/-- The permutations given by the simple reflections, as lists. -/
def genCodes : List (List ℕ) := [[0, 1, 7, 8, 11, 6, 5, 2, 3, 9, 10, 4], [4, 8, 2, 3, 0, 10, 6, 9, 1, 7, 5, 11], [1, 0, 2, 5, 4, 3, 8, 7, 6, 10, 9, 11]]

/-- The indices of the 15 reflections. -/
def reflIdx : List ℕ := [1, 2, 3, 9, 13, 15, 26, 28, 33, 51, 54, 72, 83, 99, 114]

/-- For each reflection `t`, an element `x` and a simple reflection `s i` with `t * x = x * s i`. -/
def reflConj : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (1, 1), (2, 2), (3, 1), (4, 2), (5, 1), (7, 1), (10, 1), (12, 1), (16, 1), (23, 1), (28, 1), (42, 1)]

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
