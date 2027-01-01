/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.GroupTheory.HyperbolicRF.FreeGroup
public import MathlibStaging.GroupTheory.HyperbolicRF.CayleyGraph
public import MathlibStaging.GroupTheory.HyperbolicRF.Counterexample

/-!
# Axiom checks for the hyperbolic residual finiteness development

The main results use only the standard axioms. The cited theorems (Olshanskii's quotient
theorems, hyperbolicity of `G ∗ ℤ`, Mal'cev's theorem) are hypotheses of the statements, not
axioms.
-/

/--
info: 'Group.hyperbolicRF_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Group.hyperbolicRF_iff

/--
info: 'Group.not_isVirtuallyCyclic_finiteResidual_coprod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Group.not_isVirtuallyCyclic_finiteResidual_coprod

/--
info: 'Group.nonelementaryHasProperFiniteIndex_iff_quotients' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Group.nonelementaryHasProperFiniteIndex_iff_quotients

/--
info: 'Group.nonelementaryHasProperFiniteIndex_of_linear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Group.nonelementaryHasProperFiniteIndex_of_linear

/--
info: 'FreeGroup.isHyperbolic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FreeGroup.isHyperbolic

/--
info: 'Int.isHyperbolic_multiplicative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Int.isHyperbolic_multiplicative

/--
info: 'IsVirtuallyCyclic.residuallyFinite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IsVirtuallyCyclic.residuallyFinite

/--
info: 'Group.Cayley.isHyperbolic_of_wordHyperbolic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Group.Cayley.isHyperbolic_of_wordHyperbolic

/--
info: 'Group.Cayley.not_hyperbolicRF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Group.Cayley.not_hyperbolicRF

/--
info: 'Group.Cayley.exists_no_properFiniteIndex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Group.Cayley.exists_no_properFiniteIndex

/--
info: 'Group.not_hyperbolicRF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Group.not_hyperbolicRF

/--
info: 'OAI.Release075.main' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms OAI.Release075.main
