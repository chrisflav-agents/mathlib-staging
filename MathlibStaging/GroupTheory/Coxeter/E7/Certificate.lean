/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.GroupTheory.Coxeter.E7.Basic
public import MathlibStaging.GroupTheory.Coxeter.E7.HurwitzData
public import MathlibStaging.GroupTheory.Coxeter.E7.RootData
public import MathlibStaging.GroupTheory.Coxeter.E7.TableData

/-!
# The certificate for Lewis's conjecture in type E₇

This file assembles the data of `MathlibStaging.GroupTheory.Coxeter.E7.HurwitzData`,
`MathlibStaging.GroupTheory.Coxeter.E7.RootData` and
`MathlibStaging.GroupTheory.Coxeter.E7.TableData` into a certificate `CoxeterMatrix.E₇.data`
for the checker by stabilizer chains `Hurwitz.ChainCertificate.Data`, and proves that its tables
describe every Coxeter system of type E₇ (`CoxeterMatrix.E₇.isModel`), with the reflections
`refl cs` and the faithful permutation representation on the 126 roots. The relation `val` of the
roots is the inner product (plus `2`), and the reflection of the root `z` is `z % 63` (the roots
`k` and `k + 63` are opposite). It also checks the subgroups (`checkSubs_eq`) and the global
data (`checkGlobal_eq`). The checks of the representatives and of the table are in
`MathlibStaging.GroupTheory.Coxeter.E7.Reps` and `MathlibStaging.GroupTheory.Coxeter.E7.Rows`.
-/

@[expose] public section

namespace CoxeterMatrix.E₇

open Hurwitz.OrbitCertificate

/-- The inner products with the root `z` (plus `2`), as a row of `valTab`. -/
def valRow (z : ℕ) : ℕ := (valTab >>> (378 * z)) % 2 ^ 378

/-- The inner product of the roots `z` and `y`, plus `2`. -/
def valN (z y : ℕ) : ℕ := (valRow z >>> (3 * y)) % 8

/-- The mask of the roots `z` with `valN z y = v`. -/
def rmN (v y : ℕ) : ℕ := (rmTab >>> (126 * (5 * y + v))) % 2 ^ 126

/-- The tables, subgroups, representatives and braid words of the certificate. -/
def orbData : Hurwitz.OrbitCertificate.Data where
  n := 63
  d := 126
  wd := 7
  N := 2903040
  rp := rpN
  cj := cjN
  fuel := orbitFuel
  mfuel := moveFuel
  base := [0, 1, 2, 4]
  simple := simpleIdx
  subs := subs
  reps := reps
  table := table

/-- The certificate for Lewis's conjecture in type E₇. -/
def data : Hurwitz.ChainCertificate.Data where
  orb := orbData
  nv := 5
  val := valN
  rm := rmN
  rf z := z % 63
  sroots := [0, 1, 2, 3, 4, 5, 6]
  rwords := rwords
  K := 2
  dfuel := 64
  chains := chains

theorem checkSubs_eq : data.orb.checkSubs = true := by decide +kernel

theorem checkGlobal_eq : data.checkGlobal = true := by decide +kernel

theorem letter_seven {j : ℕ} (hj : j < 7) : letter 7 j = ⟨j, hj⟩ := by
  ext
  simp [letter, Nat.mod_eq_of_lt hj]

variable {W : Type*} [Group W] (cs : CoxeterSystem CoxeterMatrix.E₇ W)

theorem closure_simple :
    Subgroup.closure (refl cs '' {k | k ∈ simpleIdx}) = ⊤ := by
  have : refl cs '' {k | k ∈ simpleIdx} = Set.range cs.simple := by
    ext x
    constructor
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hk
      have hj7 : j < 7 := by simpa [simpleIdx] using hj
      refine ⟨⟨j, hj7⟩, ?_⟩
      have := refl_simple cs hj7
      rw [Hurwitz.Certificate.Tables.getD_eq hj, letter_seven hj7] at this
      exact this.symm
    · rintro ⟨j, rfl⟩
      refine ⟨simpleIdx.getD j 0, ?_, ?_⟩
      · exact NestedCosetModel.getD_mem (by simp [simpleIdx]) _
      · rw [refl_simple cs j.isLt, letter_of_lt]
  rw [this, cs.subgroupClosure_range_simple]

theorem isModel : data.orb.IsModel (refl cs) (perm cs) where
  n_pos := by decide
  ρ_mod := refl_mod cs
  ρ_sq := refl_mul_self cs
  ρ_inj k hk k' hk' h := refl_inj cs hk hk' h
  cj_lt a ha b hb := (refl_cj cs ha hb).1
  ρ_cj a ha b hb := (refl_cj cs ha hb).2
  rp_eq k hk i hi := by
    have hi' : i < 126 := hi
    rw [show data.orb.rp = rpN from rfl, rpN_eq cs hk hi']
    simp only [pv, hi', dite_true]
    rfl
  base_lt := by decide
  finite := finite cs
  card_le := card_le cs
  simple_lt := by decide
  closure_simple := closure_simple cs

end CoxeterMatrix.E₇
