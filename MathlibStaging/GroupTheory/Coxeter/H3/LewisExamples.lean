/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.GroupTheory.Coxeter.H3.Lewis

/-!
# Examples: Lewis's conjecture for H₃

Usage examples (tests) for `MathlibStaging.GroupTheory.Coxeter.H3.Lewis`.
-/

open Hurwitz

variable {W : Type*} [Group W] (cs : CoxeterSystem CoxeterMatrix.H₃ W)

/-- Lewis's conjecture for the Coxeter group `CoxeterMatrix.H₃.Group` given by the Coxeter
presentation. -/
example {l l' : List CoxeterMatrix.H₃.Group}
    (hl : ∀ t ∈ l, CoxeterMatrix.H₃.toCoxeterSystem.IsReflection t)
    (hl' : ∀ t ∈ l', CoxeterMatrix.H₃.toCoxeterSystem.IsReflection t) :
    Hurwitz.HurwitzEquiv l l' ↔ l.prod = l'.prod ∧ closure l = closure l' ∧
      classes (closure l) l = classes (closure l) l' :=
  CoxeterMatrix.H₃.hurwitzEquiv_iff _ hl hl'

/-- Two reflection factorizations of the same element, generating the same subgroup `H`, with the
same multiset of `H`-classes, can be transformed into each other by Hurwitz moves. -/
example {l l' : List W} (hl : ∀ t ∈ l, cs.IsReflection t) (hl' : ∀ t ∈ l', cs.IsReflection t)
    (hprod : l.prod = l'.prod) (hcl : closure l = closure l')
    (hclasses : classes (closure l) l = classes (closure l) l') : Hurwitz.HurwitzEquiv l l' :=
  (CoxeterMatrix.H₃.lewisConjecture cs l l' hl hl').2 ⟨hprod, hcl, hclasses⟩

/-- Hurwitz equivalent factorizations have the same length. -/
example {l l' : List W} (h : Hurwitz.HurwitzEquiv l l') : l.length = l'.length := by
  have := congrArg Multiset.card (h.classes_eq (H := closure l) le_rfl)
  simpa [classes] using this

/-- A Coxeter group of type H₃ has exactly 120 elements. -/
example : ∀ x : W, ∃ e < 120, CoxeterMatrix.H₃.elem cs e = x :=
  CoxeterMatrix.H₃.exists_elem_eq cs

/-- info: 'CoxeterMatrix.H₃.lewisConjecture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CoxeterMatrix.H₃.lewisConjecture
