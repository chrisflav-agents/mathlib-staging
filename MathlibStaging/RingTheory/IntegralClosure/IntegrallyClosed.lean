/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
-/

@[expose] public section

/-- A ring that is a field is integrally closed. -/
lemma IsField.isIntegrallyClosed {R : Type*} [CommRing R] (h : IsField R) :
    IsIntegrallyClosed R :=
  let := h.toField
  Field.instIsIntegrallyClosed R
