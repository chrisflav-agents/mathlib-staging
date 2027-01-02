/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.GroupTheory.Coxeter.E7.Subs
public import MathlibStaging.GroupTheory.Coxeter.E7.Global
public import MathlibStaging.GroupTheory.Coxeter.E7.Reps0
public import MathlibStaging.GroupTheory.Coxeter.E7.Reps1
public import MathlibStaging.GroupTheory.Coxeter.E7.Reps2
public import MathlibStaging.GroupTheory.Coxeter.E7.Reps3
public import MathlibStaging.GroupTheory.Coxeter.E7.Reps4
public import MathlibStaging.GroupTheory.Coxeter.E7.Reps5
public import MathlibStaging.GroupTheory.Coxeter.E7.Reps6
public import MathlibStaging.GroupTheory.Coxeter.E7.Reps7
public import MathlibStaging.GroupTheory.Coxeter.E7.Reps8
public import MathlibStaging.GroupTheory.Coxeter.E7.Reps9
public import MathlibStaging.GroupTheory.Coxeter.E7.Reps10
public import MathlibStaging.GroupTheory.Coxeter.E7.Reps11
public import MathlibStaging.GroupTheory.Coxeter.E7.Reps12
public import MathlibStaging.GroupTheory.Coxeter.E7.Reps13
public import MathlibStaging.GroupTheory.Coxeter.E7.Reps14
public import MathlibStaging.GroupTheory.Coxeter.E7.Rows0
public import MathlibStaging.GroupTheory.Coxeter.E7.Rows1
public import MathlibStaging.GroupTheory.Coxeter.E7.Rows2
public import MathlibStaging.GroupTheory.Coxeter.E7.Rows3
public import MathlibStaging.GroupTheory.Coxeter.E7.Rows4
public import MathlibStaging.GroupTheory.Coxeter.E7.Rows5
public import MathlibStaging.GroupTheory.Coxeter.E7.Rows6
public import MathlibStaging.GroupTheory.Coxeter.E7.Rows7
public import MathlibStaging.GroupTheory.Coxeter.E7.Rows8
public import MathlibStaging.GroupTheory.Coxeter.E7.Rows9
public import MathlibStaging.GroupTheory.Coxeter.E7.Rows10
public import MathlibStaging.GroupTheory.Coxeter.E7.Rows11
public import MathlibStaging.GroupTheory.Coxeter.E7.Rows12
public import MathlibStaging.GroupTheory.Coxeter.E7.Rows13
public import MathlibStaging.GroupTheory.Coxeter.E7.Rows14
public import MathlibStaging.GroupTheory.Coxeter.E7.Rows15
public import MathlibStaging.GroupTheory.Coxeter.E7.Rows16
public import MathlibStaging.GroupTheory.Coxeter.E7.Rows17
public import MathlibStaging.GroupTheory.Coxeter.E7.Rows18
public import MathlibStaging.GroupTheory.Coxeter.E7.Rows19
public import MathlibStaging.GroupTheory.Coxeter.E7.Rows20
public import MathlibStaging.GroupTheory.Coxeter.E7.Rows21
public import MathlibStaging.GroupTheory.Coxeter.E7.Rows22
public import MathlibStaging.GroupTheory.Coxeter.E7.Rows23
public import MathlibStaging.GroupTheory.Coxeter.E7.Rows24
public import MathlibStaging.GroupTheory.Coxeter.E7.Rows25

/-!
# Lewis's conjecture for the Coxeter group of type E₇

Lewis's conjecture (Douvropoulos–Lewis, arXiv 2209.00774, Conjecture 1; P. Wegener,
arXiv 2609.27060, Conjecture 1.1) says that in a finite Coxeter group `W` two reflection
factorizations of the same element are Hurwitz equivalent if and only if they generate the same
subgroup `H` of `W` and have the same multiset of `H`-conjugacy classes. Here we prove it for the
type E₇ (the Weyl group of E₇, of order 2903040), for every Coxeter system of that type, all
reflection subgroups at once and factorizations of every length.

The proof checks the certificate `CoxeterMatrix.E₇.data` of
`MathlibStaging.GroupTheory.Coxeter.E7.Certificate` with the verified checker by stabilizer
chains `Hurwitz.ChainCertificate.Data.lewisConjecture`, using the nested coset model of
`MathlibStaging.GroupTheory.Coxeter.E7.Model` and the reflections of
`MathlibStaging.GroupTheory.Coxeter.E7.Basic`. All computations are checked by the kernel.

## Main results

* `CoxeterMatrix.E₇.lewisConjecture`: Lewis's conjecture for every Coxeter system of type E₇.
* `CoxeterMatrix.E₇.hurwitzEquiv_iff`: the same statement, spelled out.
-/

@[expose] public section

namespace CoxeterMatrix.E₇

open Hurwitz Hurwitz.ChainCertificate Hurwitz.ChainCertificate.Data

/-! ### The checks -/

theorem reps_length : data.orb.reps.length = 832 := by decide +kernel

theorem checkReps_all : data.checkReps 0 data.orb.reps.length = true := by
  rw [reps_length, show (832 : ℕ) = 58 + 59 + 59 + 59 + 59 + 59 + 59 + 59 + 59 + 59 + 59 + 59 +
    59 + 59 + 7 from rfl]
  repeat rw [checkReps_add]
  simp only [Nat.reduceAdd, Bool.and_self,
    checkReps_part0, checkReps_part1, checkReps_part2, checkReps_part3, checkReps_part4,
    checkReps_part5, checkReps_part6, checkReps_part7, checkReps_part8, checkReps_part9,
    checkReps_part10, checkReps_part11, checkReps_part12, checkReps_part13, checkReps_part14]

theorem checkRows_all : data.checkRowsC 0 data.orb.reps.length = true := by
  rw [reps_length, show (832 : ℕ) = 21 + 27 + 29 + 31 + 39 + 36 + 30 + 33 + 32 + 32 + 35 + 37 +
    38 + 36 + 36 + 37 + 43 + 42 + 28 + 32 + 34 + 33 + 29 + 25 + 19 + 18 from rfl]
  repeat rw [checkRowsC_add]
  simp only [Nat.reduceAdd, Bool.and_self,
    checkRows_part0, checkRows_part1, checkRows_part2, checkRows_part3, checkRows_part4,
    checkRows_part5, checkRows_part6, checkRows_part7, checkRows_part8, checkRows_part9,
    checkRows_part10, checkRows_part11, checkRows_part12, checkRows_part13, checkRows_part14,
    checkRows_part15, checkRows_part16, checkRows_part17, checkRows_part18, checkRows_part19,
    checkRows_part20, checkRows_part21, checkRows_part22, checkRows_part23, checkRows_part24,
    checkRows_part25]

variable {W : Type*} [Group W] (cs : CoxeterSystem CoxeterMatrix.E₇ W)

/-! ### Lewis's conjecture -/

/-- **Lewis's conjecture for E₇.** In a Coxeter group of type E₇, two lists of reflections are
Hurwitz equivalent if and only if they have the same product, generate the same subgroup `H` and
have the same multiset of `H`-conjugacy classes. -/
theorem lewisConjecture : LewisConjecture {t | cs.IsReflection t} := by
  have : {t | cs.IsReflection t} = Set.range (refl cs) := Set.ext (isReflection_iff cs)
  rw [this]
  exact Hurwitz.ChainCertificate.Data.lewisConjecture (isModel cs) (perm_injective cs)
    (fun _ _ => Nat.mod_lt _ (by norm_num)) checkSubs_eq checkGlobal_eq checkReps_all
    checkRows_all

/-- **Lewis's conjecture for E₇**, spelled out: two reflection factorizations `l` and `l'` in a
Coxeter group of type E₇ are Hurwitz equivalent if and only if they are factorizations of the
same element, generate the same subgroup `H` and have the same multiset of `H`-conjugacy
classes. -/
theorem hurwitzEquiv_iff {l l' : List W} (hl : ∀ t ∈ l, cs.IsReflection t)
    (hl' : ∀ t ∈ l', cs.IsReflection t) :
    Hurwitz.HurwitzEquiv l l' ↔ l.prod = l'.prod ∧ Hurwitz.closure l = Hurwitz.closure l' ∧
      Hurwitz.classes (Hurwitz.closure l) l = Hurwitz.classes (Hurwitz.closure l) l' :=
  lewisConjecture cs l l' hl hl'

end CoxeterMatrix.E₇
