/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.GroupTheory.Coxeter.H4.Basic
public import MathlibStaging.GroupTheory.Coxeter.H4.HurwitzData
public import MathlibStaging.GroupTheory.Coxeter.H4.TableData

/-!
# The certificate for Lewis's conjecture in type H₄

This file assembles the data of `MathlibStaging.GroupTheory.Coxeter.H4.HurwitzData` and
`MathlibStaging.GroupTheory.Coxeter.H4.TableData` into a certificate `CoxeterMatrix.H₄.data`
for the checker `Hurwitz.OrbitCertificate.Data`, and proves that its tables describe every
Coxeter system of type H₄ (`CoxeterMatrix.H₄.isModel`), with the reflections `refl cs` and the
permutation representation on the roots. It also checks the subgroups (`checkSubs_eq`). The
checks of the representatives and of the table are in `MathlibStaging.GroupTheory.Coxeter.H4.Reps`
and `MathlibStaging.GroupTheory.Coxeter.H4.Rows`.
-/

@[expose] public section

namespace CoxeterMatrix.H₄

open Hurwitz.OrbitCertificate

/-- The certificate for Lewis's conjecture in type H₄. -/
def data : Hurwitz.OrbitCertificate.Data where
  n := 60
  d := 120
  wd := 7
  N := 14400
  rp := rpN
  cj := cjN
  fuel := 22
  base := [0, 2, 8]
  simple := simpleIdx
  subs := subs
  reps := reps
  table := table

theorem checkSubs_eq : data.checkSubs = true := by decide +kernel

theorem letter_four {j : ℕ} (hj : j < 4) : letter 4 j = ⟨j, hj⟩ := by
  ext
  simp [letter, Nat.mod_eq_of_lt hj]

variable {W : Type*} [Group W] (cs : CoxeterSystem CoxeterMatrix.H₄ W)

theorem closure_simple :
    Subgroup.closure (refl cs '' {k | k ∈ simpleIdx}) = ⊤ := by
  have : refl cs '' {k | k ∈ simpleIdx} = Set.range cs.simple := by
    ext x
    constructor
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hk
      have hj4 : j < 4 := by simpa [simpleIdx] using hj
      refine ⟨⟨j, hj4⟩, ?_⟩
      have := refl_simple cs hj4
      rw [Hurwitz.Certificate.Tables.getD_eq hj, letter_four hj4] at this
      exact this.symm
    · rintro ⟨j, rfl⟩
      refine ⟨simpleIdx.getD j 0, ?_, ?_⟩
      · exact CosetModel.getD_mem (by simp [simpleIdx]) _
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
    have hi' : i < 120 := hi
    rw [show data.rp = rpN from rfl, rpN_eq cs hk hi']
    simp only [pv, hi', dite_true]
    rfl
  base_lt := by decide
  finite := finite cs
  card_le := card_le cs
  simple_lt := by decide
  closure_simple := closure_simple cs

end CoxeterMatrix.H₄
