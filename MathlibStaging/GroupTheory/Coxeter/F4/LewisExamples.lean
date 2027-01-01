/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.GroupTheory.Coxeter.F4.Lewis

/-!
# Examples: Lewis's conjecture for F₄

Usage examples (tests) for `MathlibStaging.GroupTheory.Coxeter.F4.Lewis`.
-/

open Hurwitz

variable {W : Type*} [Group W] (cs : CoxeterSystem CoxeterMatrix.F₄ W)

/-- Lewis's conjecture for the Coxeter group `CoxeterMatrix.F₄.Group` given by the Coxeter
presentation. -/
example {l l' : List CoxeterMatrix.F₄.Group}
    (hl : ∀ t ∈ l, CoxeterMatrix.F₄.toCoxeterSystem.IsReflection t)
    (hl' : ∀ t ∈ l', CoxeterMatrix.F₄.toCoxeterSystem.IsReflection t) :
    Hurwitz.HurwitzEquiv l l' ↔ l.prod = l'.prod ∧ closure l = closure l' ∧
      classes (closure l) l = classes (closure l) l' :=
  CoxeterMatrix.F₄.hurwitzEquiv_iff _ hl hl'

/-- Two reflection factorizations of the same element, generating the same subgroup `H`, with the
same multiset of `H`-classes, can be transformed into each other by Hurwitz moves. -/
example {l l' : List W} (hl : ∀ t ∈ l, cs.IsReflection t) (hl' : ∀ t ∈ l', cs.IsReflection t)
    (hprod : l.prod = l'.prod) (hcl : closure l = closure l')
    (hclasses : classes (closure l) l = classes (closure l) l') : Hurwitz.HurwitzEquiv l l' :=
  (CoxeterMatrix.F₄.lewisConjecture cs l l' hl hl').2 ⟨hprod, hcl, hclasses⟩

/-- A Coxeter group of type F₄ has exactly 1152 elements. -/
example : ∀ x : W, ∃ e < 1152, CoxeterMatrix.F₄.elem cs e = x :=
  CoxeterMatrix.F₄.exists_elem_eq cs

/-- A Coxeter group of type F₄ has 24 reflections. -/
example (t : W) : cs.IsReflection t ↔ t ∈ Set.range (CoxeterMatrix.F₄.refl cs) :=
  CoxeterMatrix.F₄.isReflection_iff cs t

/--
info: 'CoxeterMatrix.F₄.lewisConjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoxeterMatrix.F₄.lewisConjecture
