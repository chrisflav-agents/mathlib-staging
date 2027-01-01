/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.GroupTheory.Coxeter.H3.Basic
public import MathlibStaging.GroupTheory.Coxeter.H3.HurwitzData
public import MathlibStaging.GroupTheory.Hurwitz.Certificate
public import Mathlib.Tactic.IntervalCases

/-!
# Lewis's conjecture for the Coxeter group of type H₃

Lewis's conjecture (Douvropoulos–Lewis, arXiv 2209.00774, Conjecture 1; P. Wegener,
arXiv 2609.27060, Conjecture 1.1) says that in a finite Coxeter group `W` two reflection
factorizations of the same element are Hurwitz equivalent if and only if they generate the same
subgroup `H` of `W` and have the same multiset of `H`-conjugacy classes. It was known for the
types A, B, D and the dihedral types; here we prove it for the type H₃, for every Coxeter system of
that type, all reflection subgroups at once and factorizations of every length.

The proof checks the certificate of `MathlibStaging.GroupTheory.Coxeter.H3.HurwitzData` with the
verified checker `Hurwitz.Certificate.Data.lewisConjecture`, using the description of the group
and its reflections from `MathlibStaging.GroupTheory.Coxeter.H3.Basic`. All computations are
checked by the kernel.

## Main results

* `CoxeterMatrix.H₃.lewisConjecture`: Lewis's conjecture for every Coxeter system of type H₃.
* `CoxeterMatrix.H₃.hurwitzEquiv_iff`: the same statement, spelled out.
-/

@[expose] public section

namespace CoxeterMatrix.H₃

open Hurwitz HurwitzData

/-- The certificate for Lewis's conjecture in type H₃. -/
def data : Hurwitz.Certificate.Data where
  n := 15
  N := 120
  R k := reflIdx.getD k 0
  rm e k := (rmTab >>> (7 * (15 * e + k % 15))) % 128
  cj a b := (cjTab >>> (4 * (15 * (a % 15) + b % 15))) % 16
  fuel := 6
  subs := subs
  nf := nf
  table := table

/-! ### The tables of `data` -/

theorem checkRm : (List.range 120).all (fun e => (List.range 15).all fun k =>
    data.rm e k == mulIdx e (reflIdx.getD k 0)) = true := by decide +kernel

theorem checkCj : (List.range 15).all (fun a => (List.range 15).all fun b =>
    decide (data.cj a b < 15) &&
      mulIdx (reflIdx.getD (data.cj a b) 0) (reflIdx.getD a 0) ==
        mulIdx (reflIdx.getD a 0) (reflIdx.getD b 0)) = true := by decide +kernel

theorem checkSq : (List.range 15).all (fun k =>
    mulIdx (reflIdx.getD k 0) (reflIdx.getD k 0) == 0) = true := by decide +kernel

variable {W : Type*} [Group W] (cs : CoxeterSystem CoxeterMatrix.H₃ W)

theorem refl_mul_refl (k : ℕ) : refl cs k * refl cs k = 1 := by
  have hk : k % 15 < 15 := Nat.mod_lt _ (by norm_num)
  have := checkSq
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at this
  rw [refl, ← (mulIdx_spec cs (reflIdx_lt hk) _).2, this _ hk, elem_zero]

theorem isModel : data.IsModel (elem cs) (refl cs) where
  elem_zero := elem_zero cs
  elem_rm e he k hk := by
    have := checkRm
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at this
    have hk' : k < 15 := hk
    rw [this e he k hk, (mulIdx_spec cs he _).2, refl, Nat.mod_eq_of_lt hk']
  elem_inj e he f hf h := elem_injective cs he hf h
  ρ_eq k hk := by
    have hk' : k < 15 := hk
    rw [refl, Nat.mod_eq_of_lt hk']
    rfl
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
    have hr : ∀ k < 15, elem cs (reflIdx.getD k 0) = refl cs k := fun k hk => by
      rw [refl, Nat.mod_eq_of_lt hk]
    rw [hr _ hc, hr _ ha, hr _ hb] at h'
    rw [eq_mul_inv_iff_mul_eq, h']
  ρ_sq := refl_mul_refl cs

/-! ### The checks -/

theorem checkBasic : data.checkBasic = true := by decide +kernel

theorem checkSubs : data.checkSubs = true := by decide +kernel

theorem checkKeys : data.checkKeys = true := by decide +kernel

theorem nf_length : data.nf.length = 7 * 53 := by decide +kernel

theorem checkNFs_0 : data.checkNFs 0 53 = true := by decide +kernel

theorem checkNFs_1 : data.checkNFs 53 53 = true := by decide +kernel

theorem checkNFs_2 : data.checkNFs 106 53 = true := by decide +kernel

theorem checkNFs_3 : data.checkNFs 159 53 = true := by decide +kernel

theorem checkNFs_4 : data.checkNFs 212 53 = true := by decide +kernel

theorem checkNFs_5 : data.checkNFs 265 53 = true := by decide +kernel

theorem checkNFs_6 : data.checkNFs 318 53 = true := by decide +kernel

theorem checkRows_0 : data.checkRows 0 53 = true := by decide +kernel

theorem checkRows_1 : data.checkRows 53 53 = true := by decide +kernel

theorem checkRows_2 : data.checkRows 106 53 = true := by decide +kernel

theorem checkRows_3 : data.checkRows 159 53 = true := by decide +kernel

theorem checkRows_4 : data.checkRows 212 53 = true := by decide +kernel

theorem checkRows_5 : data.checkRows 265 53 = true := by decide +kernel

theorem checkRows_6 : data.checkRows 318 53 = true := by decide +kernel

theorem checkNFs_all : data.checkNFs 0 data.nf.length = true := by
  rw [nf_length]
  refine Hurwitz.Certificate.Data.checkNFs_mul _ _ _ fun c hc => ?_
  interval_cases c
  · exact checkNFs_0
  · exact checkNFs_1
  · exact checkNFs_2
  · exact checkNFs_3
  · exact checkNFs_4
  · exact checkNFs_5
  · exact checkNFs_6

theorem checkRows_all : data.checkRows 0 data.nf.length = true := by
  rw [nf_length]
  refine Hurwitz.Certificate.Data.checkRows_mul _ _ _ fun c hc => ?_
  interval_cases c
  · exact checkRows_0
  · exact checkRows_1
  · exact checkRows_2
  · exact checkRows_3
  · exact checkRows_4
  · exact checkRows_5
  · exact checkRows_6

/-! ### Lewis's conjecture -/

/-- **Lewis's conjecture for H₃.** In a Coxeter group of type H₃, two lists of reflections are
Hurwitz equivalent if and only if they have the same product, generate the same subgroup `H` and
have the same multiset of `H`-conjugacy classes. -/
theorem lewisConjecture : LewisConjecture {t | cs.IsReflection t} := by
  have : {t | cs.IsReflection t} = Set.range (refl cs) := Set.ext (isReflection_iff cs)
  rw [this]
  exact Hurwitz.Certificate.Data.lewisConjecture (isModel cs) checkBasic checkSubs checkNFs_all
    checkKeys checkRows_all

/-- **Lewis's conjecture for H₃**, spelled out: two reflection factorizations `l` and `l'` in a
Coxeter group of type H₃ are Hurwitz equivalent if and only if they are factorizations of the
same element, generate the same subgroup `H` and have the same multiset of `H`-conjugacy
classes. -/
theorem hurwitzEquiv_iff {l l' : List W} (hl : ∀ t ∈ l, cs.IsReflection t)
    (hl' : ∀ t ∈ l', cs.IsReflection t) :
    Hurwitz.HurwitzEquiv l l' ↔ l.prod = l'.prod ∧ Hurwitz.closure l = Hurwitz.closure l' ∧
      Hurwitz.classes (Hurwitz.closure l) l = Hurwitz.classes (Hurwitz.closure l) l' :=
  lewisConjecture cs l l' hl hl'

end CoxeterMatrix.H₃
