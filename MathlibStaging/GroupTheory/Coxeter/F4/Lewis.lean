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
# Lewis's conjecture for the Coxeter group of type F₄

Lewis's conjecture (Douvropoulos–Lewis, arXiv 2209.00774, Conjecture 1; P. Wegener,
arXiv 2609.27060, Conjecture 1.1) says that in a finite Coxeter group `W` two reflection
factorizations of the same element are Hurwitz equivalent if and only if they generate the same
subgroup `H` of `W` and have the same multiset of `H`-conjugacy classes. Here we prove it for the
type F₄, for every Coxeter system of that type, all reflection subgroups at once and
factorizations of every length.

The proof checks the certificate of `MathlibStaging.GroupTheory.Coxeter.F4.HurwitzData` with the
verified checker up to conjugation `Hurwitz.ConjCertificate.Data.lewisConjecture`, using the
description of the group and its reflections from `MathlibStaging.GroupTheory.Coxeter.F4.Basic`.
All computations are checked by the kernel.

## Main results

* `CoxeterMatrix.F₄.lewisConjecture`: Lewis's conjecture for every Coxeter system of type F₄.
* `CoxeterMatrix.F₄.hurwitzEquiv_iff`: the same statement, spelled out.
-/

@[expose] public section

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
  sfuel := 24
  canon := canon
  joins := joins

/-! ### The tables of `data` -/

theorem checkRm : (List.range 1152).all (fun e => (List.range 24).all fun k =>
    data.rm e k == mulIdx e (reflIdx.getD k 0)) = true := by decide +kernel

theorem checkCj : (List.range 24).all (fun a => (List.range 24).all fun b =>
    decide (data.cj a b < 24) &&
      mulIdx (reflIdx.getD (data.cj a b) 0) (reflIdx.getD a 0) ==
        mulIdx (reflIdx.getD a 0) (reflIdx.getD b 0)) = true := by decide +kernel

theorem checkCjE : (List.range 1152).all (fun e => (List.range 24).all fun k =>
    decide (data.cjE e k < 24) &&
      mulIdx (reflIdx.getD (data.cjE e k) 0) e == mulIdx e (reflIdx.getD k 0)) = true := by
  decide +kernel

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
    have := checkRm
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at this
    have hk' : k < 24 := hk
    rw [this e he k hk, (mulIdx_spec cs he _).2, elem_reflIdx cs hk']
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
    have := checkCjE
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at this
    exact (this e he k hk).1
  ρ_cjE e he k hk := by
    have := checkCjE
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at this
    obtain ⟨hc, h⟩ := this e he k hk
    have h' := congrArg (elem cs) h
    rw [(mulIdx_spec cs (reflIdx_lt hc) _).2, (mulIdx_spec cs he _).2] at h'
    rw [elem_reflIdx cs hc, elem_reflIdx cs hk] at h'
    rw [eq_mul_inv_iff_mul_eq, h']

/-! ### The checks -/

theorem checkBasic : data.checkBasic = true := by decide +kernel

theorem checkSubs : data.checkSubs = true := by decide +kernel

theorem checkJoins : data.checkJoins = true := by decide +kernel

theorem reps_length : data.reps.length = 13 * 25 := by decide +kernel

theorem checkReps_0 : data.checkReps 0 25 = true := by decide +kernel

theorem checkReps_1 : data.checkReps 25 25 = true := by decide +kernel

theorem checkReps_2 : data.checkReps 50 25 = true := by decide +kernel

theorem checkReps_3 : data.checkReps 75 25 = true := by decide +kernel

theorem checkReps_4 : data.checkReps 100 25 = true := by decide +kernel

theorem checkReps_5 : data.checkReps 125 25 = true := by decide +kernel

theorem checkReps_6 : data.checkReps 150 25 = true := by decide +kernel

theorem checkReps_7 : data.checkReps 175 25 = true := by decide +kernel

theorem checkReps_8 : data.checkReps 200 25 = true := by decide +kernel

theorem checkReps_9 : data.checkReps 225 25 = true := by decide +kernel

theorem checkReps_10 : data.checkReps 250 25 = true := by decide +kernel

theorem checkReps_11 : data.checkReps 275 25 = true := by decide +kernel

theorem checkReps_12 : data.checkReps 300 25 = true := by decide +kernel

theorem checkRows_0 : data.checkRows 0 25 = true := by decide +kernel

theorem checkRows_1 : data.checkRows 25 25 = true := by decide +kernel

theorem checkRows_2 : data.checkRows 50 25 = true := by decide +kernel

theorem checkRows_3 : data.checkRows 75 25 = true := by decide +kernel

theorem checkRows_4 : data.checkRows 100 25 = true := by decide +kernel

theorem checkRows_5 : data.checkRows 125 25 = true := by decide +kernel

theorem checkRows_6 : data.checkRows 150 25 = true := by decide +kernel

theorem checkRows_7 : data.checkRows 175 25 = true := by decide +kernel

theorem checkRows_8 : data.checkRows 200 25 = true := by decide +kernel

theorem checkRows_9 : data.checkRows 225 25 = true := by decide +kernel

theorem checkRows_10 : data.checkRows 250 25 = true := by decide +kernel

theorem checkRows_11 : data.checkRows 275 25 = true := by decide +kernel

theorem checkRows_12 : data.checkRows 300 25 = true := by decide +kernel

theorem checkReps_all : data.checkReps 0 data.reps.length = true := by
  rw [reps_length]
  refine Hurwitz.ConjCertificate.Data.checkReps_mul _ _ _ fun c hc => ?_
  interval_cases c
  · exact checkReps_0
  · exact checkReps_1
  · exact checkReps_2
  · exact checkReps_3
  · exact checkReps_4
  · exact checkReps_5
  · exact checkReps_6
  · exact checkReps_7
  · exact checkReps_8
  · exact checkReps_9
  · exact checkReps_10
  · exact checkReps_11
  · exact checkReps_12

theorem checkRows_all : data.checkRows 0 data.reps.length = true := by
  rw [reps_length]
  refine Hurwitz.ConjCertificate.Data.checkRows_mul _ _ _ fun c hc => ?_
  interval_cases c
  · exact checkRows_0
  · exact checkRows_1
  · exact checkRows_2
  · exact checkRows_3
  · exact checkRows_4
  · exact checkRows_5
  · exact checkRows_6
  · exact checkRows_7
  · exact checkRows_8
  · exact checkRows_9
  · exact checkRows_10
  · exact checkRows_11
  · exact checkRows_12

/-! ### Lewis's conjecture -/

/-- **Lewis's conjecture for F₄.** In a Coxeter group of type F₄, two lists of reflections are
Hurwitz equivalent if and only if they have the same product, generate the same subgroup `H` and
have the same multiset of `H`-conjugacy classes. -/
theorem lewisConjecture : LewisConjecture {t | cs.IsReflection t} := by
  have : {t | cs.IsReflection t} = Set.range (refl cs) := Set.ext (isReflection_iff cs)
  rw [this]
  exact Hurwitz.ConjCertificate.Data.lewisConjecture (isModel cs) checkBasic checkSubs
    checkReps_all checkRows_all checkJoins

/-- **Lewis's conjecture for F₄**, spelled out: two reflection factorizations `l` and `l'` in a
Coxeter group of type F₄ are Hurwitz equivalent if and only if they are factorizations of the
same element, generate the same subgroup `H` and have the same multiset of `H`-conjugacy
classes. -/
theorem hurwitzEquiv_iff {l l' : List W} (hl : ∀ t ∈ l, cs.IsReflection t)
    (hl' : ∀ t ∈ l', cs.IsReflection t) :
    Hurwitz.HurwitzEquiv l l' ↔ l.prod = l'.prod ∧ Hurwitz.closure l = Hurwitz.closure l' ∧
      Hurwitz.classes (Hurwitz.closure l) l = Hurwitz.classes (Hurwitz.closure l) l' :=
  lewisConjecture cs l l' hl hl'

end CoxeterMatrix.F₄
