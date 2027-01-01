/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.GroupTheory.Coxeter.E6.Lewis

/-!
# Examples: Lewis's conjecture for E₆

Usage examples (tests) for `MathlibStaging.GroupTheory.Coxeter.E6.Lewis`.
-/

open Hurwitz

variable {W : Type*} [Group W] (cs : CoxeterSystem CoxeterMatrix.E₆ W)

/-- Lewis's conjecture for the Coxeter group `CoxeterMatrix.E₆.Group` given by the Coxeter
presentation. -/
example {l l' : List CoxeterMatrix.E₆.Group}
    (hl : ∀ t ∈ l, CoxeterMatrix.E₆.toCoxeterSystem.IsReflection t)
    (hl' : ∀ t ∈ l', CoxeterMatrix.E₆.toCoxeterSystem.IsReflection t) :
    Hurwitz.HurwitzEquiv l l' ↔ l.prod = l'.prod ∧ closure l = closure l' ∧
      classes (closure l) l = classes (closure l) l' :=
  CoxeterMatrix.E₆.hurwitzEquiv_iff _ hl hl'

/-- Two reflection factorizations of the same element, generating the same subgroup `H`, with the
same multiset of `H`-classes, can be transformed into each other by Hurwitz moves. -/
example {l l' : List W} (hl : ∀ t ∈ l, cs.IsReflection t) (hl' : ∀ t ∈ l', cs.IsReflection t)
    (hprod : l.prod = l'.prod) (hcl : closure l = closure l')
    (hclasses : classes (closure l) l = classes (closure l) l') : Hurwitz.HurwitzEquiv l l' :=
  (CoxeterMatrix.E₆.lewisConjecture cs l l' hl hl').2 ⟨hprod, hcl, hclasses⟩

/-- A Coxeter group of type E₆ has at most 51840 elements. -/
example : Nat.card W ≤ 51840 := CoxeterMatrix.E₆.card_le cs

/-- A Coxeter group of type E₆ acts faithfully on the 72 roots. -/
example : Function.Injective (CoxeterMatrix.E₆.perm cs) := CoxeterMatrix.E₆.perm_injective cs

/-- A Coxeter group of type E₆ has 36 reflections. -/
example (t : W) : cs.IsReflection t ↔ t ∈ Set.range (CoxeterMatrix.E₆.refl cs) :=
  CoxeterMatrix.E₆.isReflection_iff cs t

/--
info: 'CoxeterMatrix.E₆.lewisConjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoxeterMatrix.E₆.lewisConjecture
