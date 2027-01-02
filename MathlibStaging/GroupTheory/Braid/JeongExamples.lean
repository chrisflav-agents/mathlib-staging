/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.GroupTheory.Braid.CATZero
public import MathlibStaging.GroupTheory.Braid.Jeong8

/-!
# Jeong's criterion: examples and axioms

The main results on Jeong's chain criterion, restated, with their axioms pinned: they depend only
on the standard axioms (no `sorryAx`, no `Lean.ofReduceBool`).
-/

open Braid Braid.Jeong Braid.NCP

/-- `𝒩𝒞𝒫₇` has `427 = catalan 7 - 2` elements. -/
example : (ncInner 7).length = 427 := by
  rw [beq_iff_eq.1 Check.Data7.ncInner_eq]
  decide +kernel

/-- The noncrossing partitions of up to six points are counted by the Catalan numbers. -/
example : (nc 6).length = 132 := by decide +kernel

/-- Jeong's criterion holds for `n = 7`. -/
example : Criterion 7 := criterion_seven

/-- Jeong's criterion fails for `n = 8`. -/
example : ¬ Criterion 8 := not_criterion_eight

/-- Given the cited geometric statements, `B₇` is CAT(0). -/
example (R : CATZeroRoute) : R.CATZero 7 := R.catZero_seven

/-- info: 'Braid.Jeong.criterion_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms criterion_seven

/-- info: 'Braid.Jeong.not_criterion_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_criterion_eight

/-- info: 'Braid.CATZeroRoute.catZero_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CATZeroRoute.catZero_seven
