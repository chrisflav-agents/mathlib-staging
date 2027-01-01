/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.GroupTheory.Coxeter.F4.Certificate
public import Mathlib.Tactic.IntervalCases

/-!
# The representatives of the certificate for Lewis's conjecture in type F₄

The check `Hurwitz.ConjCertificate.Data.checkReps` of the 325 representatives of
`CoxeterMatrix.F₄.data`, by the kernel, in 25 chunks of 13 (each chunk takes about ten seconds).
-/

@[expose] public section

-- The kernel checks below use several GB of memory each; check them one at a time.
set_option Elab.async false

namespace CoxeterMatrix.F₄

theorem reps_length : data.reps.length = 25 * 13 := by decide +kernel

set_option maxRecDepth 100000 in
theorem checkReps_0 : data.checkReps 0 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem checkReps_1 : data.checkReps 13 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem checkReps_2 : data.checkReps 26 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem checkReps_3 : data.checkReps 39 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem checkReps_4 : data.checkReps 52 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem checkReps_5 : data.checkReps 65 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem checkReps_6 : data.checkReps 78 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem checkReps_7 : data.checkReps 91 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem checkReps_8 : data.checkReps 104 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem checkReps_9 : data.checkReps 117 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem checkReps_10 : data.checkReps 130 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem checkReps_11 : data.checkReps 143 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem checkReps_12 : data.checkReps 156 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem checkReps_13 : data.checkReps 169 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem checkReps_14 : data.checkReps 182 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem checkReps_15 : data.checkReps 195 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem checkReps_16 : data.checkReps 208 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem checkReps_17 : data.checkReps 221 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem checkReps_18 : data.checkReps 234 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem checkReps_19 : data.checkReps 247 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem checkReps_20 : data.checkReps 260 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem checkReps_21 : data.checkReps 273 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem checkReps_22 : data.checkReps 286 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem checkReps_23 : data.checkReps 299 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem checkReps_24 : data.checkReps 312 13 = true := by decide +kernel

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
  · exact checkReps_13
  · exact checkReps_14
  · exact checkReps_15
  · exact checkReps_16
  · exact checkReps_17
  · exact checkReps_18
  · exact checkReps_19
  · exact checkReps_20
  · exact checkReps_21
  · exact checkReps_22
  · exact checkReps_23
  · exact checkReps_24

end CoxeterMatrix.F₄
