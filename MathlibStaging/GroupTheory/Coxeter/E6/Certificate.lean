/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.GroupTheory.Coxeter.E6.Basic
public import MathlibStaging.GroupTheory.Coxeter.E6.HurwitzData
public import MathlibStaging.GroupTheory.Coxeter.E6.TableData

/-!
# The certificate for Lewis's conjecture in type E₆

This file assembles the data of `MathlibStaging.GroupTheory.Coxeter.E6.HurwitzData` and
`MathlibStaging.GroupTheory.Coxeter.E6.TableData` into a certificate `CoxeterMatrix.E₆.data`
for the checker `Hurwitz.OrbitCertificate.Data`, and proves that its tables describe every
Coxeter system of type E₆ (`CoxeterMatrix.E₆.isModel`), with the reflections `refl cs` and the
permutation representation on the roots. It also checks the subgroups (`checkSubs_eq`). The
checks of the representatives and of the table are in `MathlibStaging.GroupTheory.Coxeter.E6.Reps`
and `MathlibStaging.GroupTheory.Coxeter.E6.Rows`.
-/

@[expose] public section

namespace CoxeterMatrix.E₆

open Hurwitz.OrbitCertificate

/-- The certificate for Lewis's conjecture in type E₆. -/
def data : Hurwitz.OrbitCertificate.Data where
  n := 36
  d := 72
  wd := 7
  N := 51840
  rp := rpN
  cj := cjN
  fuel := 10
  mfuel := 1024
  base := [0, 1, 4, 2]
  simple := simpleIdx
  subs := subs
  reps := reps
  table := table

theorem checkSubs_eq : data.checkSubs = true := by decide +kernel

theorem letter_six {j : ℕ} (hj : j < 6) : letter 6 j = ⟨j, hj⟩ := by
  ext
  simp [letter, Nat.mod_eq_of_lt hj]

variable {W : Type*} [Group W] (cs : CoxeterSystem CoxeterMatrix.E₆ W)

theorem closure_simple :
    Subgroup.closure (refl cs '' {k | k ∈ simpleIdx}) = ⊤ := by
  have : refl cs '' {k | k ∈ simpleIdx} = Set.range cs.simple := by
    ext x
    constructor
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hk
      have hj6 : j < 6 := by simpa [simpleIdx] using hj
      refine ⟨⟨j, hj6⟩, ?_⟩
      have := refl_simple cs hj6
      rw [Hurwitz.Certificate.Tables.getD_eq hj, letter_six hj6] at this
      exact this.symm
    · rintro ⟨j, rfl⟩
      refine ⟨simpleIdx.getD j 0, ?_, ?_⟩
      · exact NestedCosetModel.getD_mem (by simp [simpleIdx]) _
      · rw [refl_simple cs j.isLt, letter_of_lt]
  rw [this, cs.subgroupClosure_range_simple]

theorem isModel : data.IsModel (refl cs) (perm cs) where
  n_pos := by decide
  ρ_mod := refl_mod cs
  ρ_sq := refl_mul_self cs
  ρ_inj k hk k' hk' h := refl_inj cs hk hk' h
  cj_lt a ha b hb := (refl_cj cs ha hb).1
  ρ_cj a ha b hb := (refl_cj cs ha hb).2
  rp_eq k hk i hi := by
    have hi' : i < 72 := hi
    rw [show data.rp = rpN from rfl, rpN_eq cs hk hi']
    simp only [pv, hi', dite_true]
    rfl
  base_lt := by decide
  finite := finite cs
  card_le := card_le cs
  simple_lt := by decide
  closure_simple := closure_simple cs

end CoxeterMatrix.E₆
