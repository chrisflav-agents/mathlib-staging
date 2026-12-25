/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.AlgebraicGeometry.Properties

/-!
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

/-- The stalks of a presheaf of reduced rings are reduced. -/
lemma TopCat.Presheaf.isReduced_stalk {T : TopCat.{u}} (F : TopCat.Presheaf CommRingCat.{u} T)
    [∀ U, _root_.IsReduced (F.obj U)] (x : T) : _root_.IsReduced (F.stalk x) := by
  constructor
  rintro g ⟨n, e⟩
  obtain ⟨U, hxU, s, (rfl : (F.germ U x hxU) s = g)⟩ := F.exists_germ_eq g
  rw [← map_pow, ← map_zero (F.germ _ x hxU).hom] at e
  obtain ⟨V, hxV, iU, iV, (e' : (F.map iU.op) (s ^ n) = (F.map iV.op) 0)⟩ :=
    F.germ_eq x hxU hxU _ 0 e
  rw [map_pow, map_zero] at e'
  replace e' := (IsNilpotent.mk _ _ e').eq_zero (R := F.obj (Opposite.op V))
  rw [← F.germ_res iU x hxV, CommRingCat.comp_apply, e', map_zero]
