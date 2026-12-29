/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace FiniteGaloisIntermediateField

variable (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω]

/-- The diagram of finite Galois subextensions `L` of `Ω/K`, as commutative rings. -/
@[simps] noncomputable
def ringDiagram : FiniteGaloisIntermediateField K Ω ⥤ CommRingCat.{u} where
  obj L := .of L
  map {L L'} h := CommRingCat.ofHom (IntermediateField.inclusion (leOfHom h)).toRingHom

/-- The cocone of the inclusions `L ⟶ Ω` of the finite Galois subextensions. -/
@[simps] noncomputable
def ringCocone : Cocone (ringDiagram K Ω) where
  pt := .of Ω
  ι.app L := CommRingCat.ofHom (algebraMap L Ω)

variable [IsGalois K Ω]

/-- A Galois extension `Ω/K` is the filtered colimit of its finite Galois subextensions. -/
noncomputable
def isColimitRingCocone : IsColimit (ringCocone K Ω) :=
  isColimitOfReflects (forget CommRingCat) <| Types.FilteredColimit.isColimitOf' _ _
    (fun (x : Ω) ↦ ⟨adjoin K {x}, ⟨x, subset_adjoin K {x} rfl⟩, rfl⟩)
    (fun L _ _ e ↦ ⟨L, 𝟙 L, Subtype.ext e⟩)

end FiniteGaloisIntermediateField
