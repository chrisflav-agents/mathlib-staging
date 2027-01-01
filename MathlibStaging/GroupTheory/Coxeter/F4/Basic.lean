/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.GroupTheory.Coxeter.F4.Model
public import Mathlib.Tactic.IntervalCases

/-!
# The elements of the Coxeter group of type F₄

For an arbitrary Coxeter system `cs` of type `CoxeterMatrix.F₄`, this file enumerates the 1152
elements of the group, proves that the enumeration is a bijection, and describes its 24
reflections, as an instance of `CoxeterMatrix.FiniteModel`. Everything is reduced to
computations with natural numbers that the kernel checks (`decide +kernel`):

* every element is the product of one of 1152 explicit *normal words*, because for every normal
  word `ω` and simple reflection `i` an explicit sequence of rewriting steps (cancellations
  `s i * s i = 1` and braid relations) turns `ω ++ [i]` into a normal word
  (`CoxeterMatrix.F₄.exists_elem_eq`);
* the 1152 normal words give distinct elements, because they act by distinct permutations on the
  24 short roots (`CoxeterMatrix.F₄.elem_injective`); this uses the homomorphism `cs.lift` to
  `Equiv.Perm (Fin 24)`, whose existence is the check of the Coxeter relations of the four
  permutations (`CoxeterMatrix.F₄.isLiftable_genPerm`).

## Main results

* `CoxeterMatrix.F₄.valid`: the checks of the finite model `CoxeterMatrix.F₄.model`.
* `CoxeterMatrix.F₄.elem`: the enumeration `ℕ → W` of the elements.
* `CoxeterMatrix.F₄.mulIdx_spec`: multiplication, as a table.
* `CoxeterMatrix.F₄.exists_elem_eq`, `CoxeterMatrix.F₄.elem_injective`: the enumeration is a
  bijection from `{0, …, 1151}`.
* `CoxeterMatrix.F₄.isReflection_iff`: the reflections are the 24 elements `elem (reflIdx[k])`.
-/

@[expose] public section

-- The kernel checks below use several GB of memory each; check them one at a time.
set_option Elab.async false

namespace CoxeterMatrix.F₄

/-! ### The checks -/

theorem checkCodes_0 : model.checkCodes 0 96 = true := by decide +kernel

theorem checkCodes_1 : model.checkCodes 96 96 = true := by decide +kernel

theorem checkCodes_2 : model.checkCodes 192 96 = true := by decide +kernel

theorem checkCodes_3 : model.checkCodes 288 96 = true := by decide +kernel

theorem checkCodes_4 : model.checkCodes 384 96 = true := by decide +kernel

theorem checkCodes_5 : model.checkCodes 480 96 = true := by decide +kernel

theorem checkCodes_6 : model.checkCodes 576 96 = true := by decide +kernel

theorem checkCodes_7 : model.checkCodes 672 96 = true := by decide +kernel

theorem checkCodes_8 : model.checkCodes 768 96 = true := by decide +kernel

theorem checkCodes_9 : model.checkCodes 864 96 = true := by decide +kernel

theorem checkCodes_10 : model.checkCodes 960 96 = true := by decide +kernel

theorem checkCodes_11 : model.checkCodes 1056 96 = true := by decide +kernel

theorem checkReflAll_0 : model.checkReflAll 0 96 = true := by decide +kernel

theorem checkReflAll_1 : model.checkReflAll 96 96 = true := by decide +kernel

theorem checkReflAll_2 : model.checkReflAll 192 96 = true := by decide +kernel

theorem checkReflAll_3 : model.checkReflAll 288 96 = true := by decide +kernel

theorem checkReflAll_4 : model.checkReflAll 384 96 = true := by decide +kernel

theorem checkReflAll_5 : model.checkReflAll 480 96 = true := by decide +kernel

theorem checkReflAll_6 : model.checkReflAll 576 96 = true := by decide +kernel

theorem checkReflAll_7 : model.checkReflAll 672 96 = true := by decide +kernel

theorem checkReflAll_8 : model.checkReflAll 768 96 = true := by decide +kernel

theorem checkReflAll_9 : model.checkReflAll 864 96 = true := by decide +kernel

theorem checkReflAll_10 : model.checkReflAll 960 96 = true := by decide +kernel

theorem checkReflAll_11 : model.checkReflAll 1056 96 = true := by decide +kernel

theorem checkReflConj : model.checkReflConj = true := by decide +kernel

theorem checkOrder : model.checkOrder codeOrder = true := by decide +kernel

theorem valid : model.Valid where
  mTab := by decide +kernel
  words_zero := rfl
  certs := model.certs_of_chunks (by decide +kernel) (by decide +kernel) 144 8 rfl fun c hc => by
    interval_cases c
    · exact checkCerts_0
    · exact checkCerts_1
    · exact checkCerts_2
    · exact checkCerts_3
    · exact checkCerts_4
    · exact checkCerts_5
    · exact checkCerts_6
    · exact checkCerts_7
  genCodes := by decide +kernel
  codes := model.codes_of_chunks (by decide +kernel) (by decide +kernel) 96 12 rfl fun c hc => by
    interval_cases c
    · exact checkCodes_0
    · exact checkCodes_1
    · exact checkCodes_2
    · exact checkCodes_3
    · exact checkCodes_4
    · exact checkCodes_5
    · exact checkCodes_6
    · exact checkCodes_7
    · exact checkCodes_8
    · exact checkCodes_9
    · exact checkCodes_10
    · exact checkCodes_11
  nodup := model.nodup_of_checkOrder checkOrder
  length := by decide +kernel
  nr_pos := by decide
  reflConj := checkReflConj
  reflAll := model.reflAll_of_chunks (by decide +kernel) 96 12 rfl fun c hc => by
    interval_cases c
    · exact checkReflAll_0
    · exact checkReflAll_1
    · exact checkReflAll_2
    · exact checkReflAll_3
    · exact checkReflAll_4
    · exact checkReflAll_5
    · exact checkReflAll_6
    · exact checkReflAll_7
    · exact checkReflAll_8
    · exact checkReflAll_9
    · exact checkReflAll_10
    · exact checkReflAll_11

/-! ### The elements and the reflections -/

/-- The index of the product of the elements `e` and `f`. -/
def mulIdx (e f : ℕ) : ℕ := model.mulIdx e f

variable {W : Type*} [Group W] (cs : CoxeterSystem CoxeterMatrix.F₄ W)

/-- The element with index `e`, the product of the normal word `words[e]`. -/
def elem (e : ℕ) : W := model.elem cs e

theorem elem_zero : elem cs 0 = 1 := model.elem_zero valid cs

theorem mulIdx_spec {e : ℕ} (he : e < 1152) (f : ℕ) :
    mulIdx e f < 1152 ∧ elem cs (mulIdx e f) = elem cs e * elem cs f :=
  model.mulIdx_spec valid cs he f

/-- Every element of `W` is one of the 1152 elements `elem cs e`. -/
theorem exists_elem_eq (x : W) : ∃ e < 1152, elem cs e = x := model.exists_elem_eq valid cs x

theorem elem_injective {e f : ℕ} (he : e < 1152) (hf : f < 1152) (h : elem cs e = elem cs f) :
    e = f :=
  model.elem_injective valid cs he hf h

/-- The `k`-th reflection. -/
def refl (k : ℕ) : W := elem cs (reflIdx.getD (k % 24) 0)

theorem reflIdx_lt {k : ℕ} (hk : k < 24) : reflIdx.getD k 0 < 1152 := model.reflIdx_lt valid hk

theorem isReflection_iff (t : W) : cs.IsReflection t ↔ t ∈ Set.range (refl cs) :=
  model.isReflection_iff valid cs t

end CoxeterMatrix.F₄
