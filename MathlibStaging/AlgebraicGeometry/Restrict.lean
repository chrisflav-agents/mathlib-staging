/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.AlgebraicGeometry.Restrict

/-!
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

lemma isIso_morphismRestrict_congr {X Y : Scheme.{u}} {f g : X ⟶ Y}
    (e : f = g) (U : Y.Opens) : IsIso (f ∣_ U) ↔ IsIso (g ∣_ U) := by
  subst e; rfl

end AlgebraicGeometry
