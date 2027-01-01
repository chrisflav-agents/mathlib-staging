/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.GroupTheory.Coxeter.FiniteModel
public import MathlibStaging.GroupTheory.Coxeter.H3.BasicData

/-!
# The elements of the Coxeter group of type H₃

For an arbitrary Coxeter system `cs` of type `CoxeterMatrix.H₃`, this file enumerates the 120
elements of the group, proves that the enumeration is a bijection, and describes its 15
reflections, as an instance of `CoxeterMatrix.FiniteModel`. Everything is reduced to
computations with natural numbers that the kernel checks (`decide +kernel`):

* every element is the product of one of 120 explicit *normal words*, because for every normal
  word `ω` and simple reflection `i` an explicit sequence of rewriting steps (cancellations
  `s i * s i = 1` and braid relations) turns `ω ++ [i]` into a normal word
  (`CoxeterMatrix.H₃.exists_elem_eq`);
* the 120 normal words give distinct elements, because they act by distinct permutations on the
  12 vertices of the icosahedron (`CoxeterMatrix.H₃.elem_injective`); this uses the
  homomorphism `cs.lift` to `Equiv.Perm (Fin 12)`.

## Main results

* `CoxeterMatrix.H₃.model`, `CoxeterMatrix.H₃.valid`: the finite model and its checks.
* `CoxeterMatrix.H₃.elem`: the enumeration `ℕ → W` of the elements.
* `CoxeterMatrix.H₃.mulIdx_spec`: multiplication, as a table.
* `CoxeterMatrix.H₃.exists_elem_eq`, `CoxeterMatrix.H₃.elem_injective`: the enumeration is a
  bijection from `{0, …, 119}`.
* `CoxeterMatrix.H₃.isReflection_iff`: the reflections are the 15 elements `elem (reflIdx[k])`.
-/

@[expose] public section

namespace CoxeterMatrix.H₃

/-! ### The finite model -/

/-- The index of the product of the element `e` and the simple reflection `g`. -/
def smul (e g : ℕ) : ℕ := (smulTab >>> (7 * (3 * e + g % 3))) % 128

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

/-- The finite model of the Coxeter groups of type H₃. -/
def model : CoxeterMatrix.H₃.FiniteModel where
  mTab i j := ([[1, 3, 2], [3, 1, 5], [2, 5, 1]].getD i []).getD j 0
  N := 120
  words := words
  smul := smul
  certs := CoxeterMatrix.FiniteModel.chunksOf 3 120 certs
  d := 12
  genPerm := genPerm
  liftable := isLiftable_genPerm
  genCodes := genCodes
  codes := codes
  nr := 15
  reflIdx := reflIdx
  reflConj := reflConj

theorem checkCerts_all : model.checkCerts 0 120 = true := by decide +kernel

theorem checkCodes_all : model.checkCodes 0 120 = true := by decide +kernel

theorem checkReflAll_all : model.checkReflAll 0 120 = true := by decide +kernel

theorem valid : model.Valid where
  mTab := by decide +kernel
  words_zero := rfl
  certs := model.certs_of_chunks (by decide +kernel) (by decide +kernel) 120 1 rfl fun c hc => by
    obtain rfl : c = 0 := by omega
    exact checkCerts_all
  genCodes := by decide +kernel
  codes := model.codes_of_chunks (by decide +kernel) (by decide +kernel) 120 1 rfl fun c hc => by
    obtain rfl : c = 0 := by omega
    exact checkCodes_all
  nodup := by decide +kernel
  length := by decide +kernel
  nr_pos := by decide
  reflConj := by decide +kernel
  reflAll := model.reflAll_of_chunks (by decide +kernel) 120 1 rfl fun c hc => by
    obtain rfl : c = 0 := by omega
    exact checkReflAll_all

/-! ### The elements and the reflections -/

/-- The index of the product of the elements `e` and `f`. -/
def mulIdx (e f : ℕ) : ℕ := model.mulIdx e f

variable {W : Type*} [Group W] (cs : CoxeterSystem CoxeterMatrix.H₃ W)

/-- The element with index `e`, the product of the normal word `words[e]`. -/
def elem (e : ℕ) : W := model.elem cs e

theorem elem_zero : elem cs 0 = 1 := model.elem_zero valid cs

theorem mulIdx_spec {e : ℕ} (he : e < 120) (f : ℕ) :
    mulIdx e f < 120 ∧ elem cs (mulIdx e f) = elem cs e * elem cs f :=
  model.mulIdx_spec valid cs he f

/-- Every element of `W` is one of the 120 elements `elem cs e`. -/
theorem exists_elem_eq (x : W) : ∃ e < 120, elem cs e = x := model.exists_elem_eq valid cs x

theorem elem_injective {e f : ℕ} (he : e < 120) (hf : f < 120) (h : elem cs e = elem cs f) :
    e = f :=
  model.elem_injective valid cs he hf h

/-- The `k`-th reflection. -/
def refl (k : ℕ) : W := elem cs (reflIdx.getD (k % 15) 0)

theorem reflIdx_lt {k : ℕ} (hk : k < 15) : reflIdx.getD k 0 < 120 := model.reflIdx_lt valid hk

theorem isReflection_iff (t : W) : cs.IsReflection t ↔ t ∈ Set.range (refl cs) :=
  model.isReflection_iff valid cs t

end CoxeterMatrix.H₃
