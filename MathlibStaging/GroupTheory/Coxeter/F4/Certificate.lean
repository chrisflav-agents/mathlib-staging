/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.GroupTheory.Coxeter.F4.Basic
public import MathlibStaging.GroupTheory.Coxeter.F4.HurwitzData
public import MathlibStaging.GroupTheory.Hurwitz.ConjCertificate
public import Mathlib.Tactic.IntervalCases

/-!
# The certificate for Lewis's conjecture in type F₄

This file assembles the data of `MathlibStaging.GroupTheory.Coxeter.F4.HurwitzData` into a
certificate `CoxeterMatrix.F₄.data` for the checker `Hurwitz.ConjCertificate.Data`, and proves
that its tables describe every Coxeter system of type F₄ (`CoxeterMatrix.F₄.isModel`). The checks
of the certificate are in `MathlibStaging.GroupTheory.Coxeter.F4.Reps` and
`MathlibStaging.GroupTheory.Coxeter.F4.Lewis`.
-/

@[expose] public section

-- The kernel checks below use several GB of memory each; check them one at a time.
set_option Elab.async false

namespace CoxeterMatrix.F₄

open Hurwitz HurwitzData

/-- The certificate for Lewis's conjecture in type F₄. -/
def data : Hurwitz.ConjCertificate.Data where
  n := 24
  N := 1152
  R k := reflIdx.getD k 0
  rm e k := (rmTab >>> (11 * (24 * e + k % 24))) % 2048
  cj a b := (cjTab >>> (5 * (24 * (a % 24) + b % 24))) % 32
  fuel := 7
  subs := subs
  cjE e k := (cjETab >>> (5 * (24 * e + k % 24))) % 32
  reps := reps
  table := table
  stab := stab
  trans := trans
  sfuel := 25
  canon := canon
  joins := joins

/-! ### The tables of `data` -/

/-- The check of the tables `rm` and `cjE` of `data` for the elements in `[lo, lo + len)`. -/
def checkElems (lo len : ℕ) : Bool :=
  (List.range' lo len).all fun e => (List.range 24).all fun k =>
    data.rm e k == mulIdx e (reflIdx.getD k 0) && decide (data.cjE e k < 24) &&
      mulIdx (reflIdx.getD (data.cjE e k) 0) e == mulIdx e (reflIdx.getD k 0)

theorem checkElems_0 : checkElems 0 96 = true := by decide +kernel

theorem checkElems_1 : checkElems 96 96 = true := by decide +kernel

theorem checkElems_2 : checkElems 192 96 = true := by decide +kernel

theorem checkElems_3 : checkElems 288 96 = true := by decide +kernel

theorem checkElems_4 : checkElems 384 96 = true := by decide +kernel

theorem checkElems_5 : checkElems 480 96 = true := by decide +kernel

theorem checkElems_6 : checkElems 576 96 = true := by decide +kernel

theorem checkElems_7 : checkElems 672 96 = true := by decide +kernel

theorem checkElems_8 : checkElems 768 96 = true := by decide +kernel

theorem checkElems_9 : checkElems 864 96 = true := by decide +kernel

theorem checkElems_10 : checkElems 960 96 = true := by decide +kernel

theorem checkElems_11 : checkElems 1056 96 = true := by decide +kernel

theorem checkElems_all : checkElems 0 (12 * 96) = true :=
  FiniteModel.all_range'_mul 0 96 12 fun c hc => by
    interval_cases c
    · exact checkElems_0
    · exact checkElems_1
    · exact checkElems_2
    · exact checkElems_3
    · exact checkElems_4
    · exact checkElems_5
    · exact checkElems_6
    · exact checkElems_7
    · exact checkElems_8
    · exact checkElems_9
    · exact checkElems_10
    · exact checkElems_11

theorem checkCj : (List.range 24).all (fun a => (List.range 24).all fun b =>
    decide (data.cj a b < 24) &&
      mulIdx (reflIdx.getD (data.cj a b) 0) (reflIdx.getD a 0) ==
        mulIdx (reflIdx.getD a 0) (reflIdx.getD b 0)) = true := by decide +kernel

theorem checkSq : (List.range 24).all (fun k =>
    mulIdx (reflIdx.getD k 0) (reflIdx.getD k 0) == 0) = true := by decide +kernel

variable {W : Type*} [Group W] (cs : CoxeterSystem CoxeterMatrix.F₄ W)

theorem refl_mul_refl (k : ℕ) : refl cs k * refl cs k = 1 := by
  have hk : k % 24 < 24 := Nat.mod_lt _ (by norm_num)
  have := checkSq
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at this
  rw [refl, ← (mulIdx_spec cs (reflIdx_lt hk) _).2, this _ hk, elem_zero]

theorem elem_reflIdx {k : ℕ} (hk : k < 24) : elem cs (reflIdx.getD k 0) = refl cs k := by
  rw [refl, Nat.mod_eq_of_lt hk]

theorem isModel : data.IsModel (elem cs) (refl cs) where
  elem_zero := elem_zero cs
  elem_rm e he k hk := by
    have := checkElems_all
    simp only [checkElems, List.all_eq_true, List.mem_range'_1, List.mem_range, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq] at this
    have hk' : k < 24 := hk
    rw [(this e ⟨Nat.zero_le _, by have h' : e < 1152 := he; omega⟩ k hk).1.1,
      (mulIdx_spec cs he _).2, elem_reflIdx cs hk']
  elem_inj e he f hf h := elem_injective cs he hf h
  ρ_eq k hk := (elem_reflIdx cs hk).symm
  ρ_mod k := by simp [refl, data]
  cj_lt a ha b hb := by
    have := checkCj
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at this
    exact (this a ha b hb).1
  ρ_cj a ha b hb := by
    have := checkCj
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at this
    obtain ⟨hc, h⟩ := this a ha b hb
    have h' := congrArg (elem cs) h
    rw [(mulIdx_spec cs (reflIdx_lt hc) _).2, (mulIdx_spec cs (reflIdx_lt ha) _).2] at h'
    rw [elem_reflIdx cs hc, elem_reflIdx cs ha, elem_reflIdx cs hb] at h'
    rw [eq_mul_inv_iff_mul_eq, h']
  ρ_sq := refl_mul_refl cs
  elem_surj := exists_elem_eq cs
  cjE_lt e he k hk := by
    have := checkElems_all
    simp only [checkElems, List.all_eq_true, List.mem_range'_1, List.mem_range, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq] at this
    exact (this e ⟨Nat.zero_le _, by have h' : e < 1152 := he; omega⟩ k hk).1.2
  ρ_cjE e he k hk := by
    have := checkElems_all
    simp only [checkElems, List.all_eq_true, List.mem_range'_1, List.mem_range, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq] at this
    obtain ⟨⟨-, hc⟩, h⟩ := this e ⟨Nat.zero_le _, by have h' : e < 1152 := he; omega⟩ k hk
    have h' := congrArg (elem cs) h
    rw [(mulIdx_spec cs (reflIdx_lt hc) _).2, (mulIdx_spec cs he _).2] at h'
    rw [elem_reflIdx cs hc, elem_reflIdx cs hk] at h'
    rw [eq_mul_inv_iff_mul_eq, h']

end CoxeterMatrix.F₄
