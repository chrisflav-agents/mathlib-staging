/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.GroupTheory.Coxeter.H4.Lewis

/-!
# Examples: Lewis's conjecture for H₄

Usage examples (tests) for `MathlibStaging.GroupTheory.Coxeter.H4.Lewis`.
-/

open Hurwitz

variable {W : Type*} [Group W] (cs : CoxeterSystem CoxeterMatrix.H₄ W)

/-- Lewis's conjecture for the Coxeter group `CoxeterMatrix.H₄.Group` given by the Coxeter
presentation. -/
example {l l' : List CoxeterMatrix.H₄.Group}
    (hl : ∀ t ∈ l, CoxeterMatrix.H₄.toCoxeterSystem.IsReflection t)
    (hl' : ∀ t ∈ l', CoxeterMatrix.H₄.toCoxeterSystem.IsReflection t) :
    Hurwitz.HurwitzEquiv l l' ↔ l.prod = l'.prod ∧ closure l = closure l' ∧
      classes (closure l) l = classes (closure l) l' :=
  CoxeterMatrix.H₄.hurwitzEquiv_iff _ hl hl'

/-- Two reflection factorizations of the same element, generating the same subgroup `H`, with the
same multiset of `H`-classes, can be transformed into each other by Hurwitz moves. -/
example {l l' : List W} (hl : ∀ t ∈ l, cs.IsReflection t) (hl' : ∀ t ∈ l', cs.IsReflection t)
    (hprod : l.prod = l'.prod) (hcl : closure l = closure l')
    (hclasses : classes (closure l) l = classes (closure l) l') : Hurwitz.HurwitzEquiv l l' :=
  (CoxeterMatrix.H₄.lewisConjecture cs l l' hl hl').2 ⟨hprod, hcl, hclasses⟩

/-- A Coxeter group of type H₄ has at most 14400 elements. -/
example : Nat.card W ≤ 14400 := CoxeterMatrix.H₄.card_le cs

/-- A Coxeter group of type H₄ acts faithfully on the 120 roots. -/
example : Function.Injective (CoxeterMatrix.H₄.perm cs) := CoxeterMatrix.H₄.perm_injective cs

/-- A Coxeter group of type H₄ has 60 reflections. -/
example (t : W) : cs.IsReflection t ↔ t ∈ Set.range (CoxeterMatrix.H₄.refl cs) :=
  CoxeterMatrix.H₄.isReflection_iff cs t

/--
info: 'CoxeterMatrix.H₄.lewisConjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoxeterMatrix.H₄.lewisConjecture
