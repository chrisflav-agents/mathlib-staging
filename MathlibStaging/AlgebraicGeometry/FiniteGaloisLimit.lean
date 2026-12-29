/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.AffineTransitionLimit
public import MathlibStaging.FieldTheory.Galois.Profinite

/-!
# A Galois extension as the limit of its finite Galois subextensions

Let `Ω/K` be a Galois extension (for example an algebraic closure of a perfect field `K`). Then `Ω`
is the filtered colimit of its finite Galois subextensions `L`
(`FiniteGaloisIntermediateField.isColimitRingCocone`, in the mirror
`MathlibStaging.FieldTheory.Galois.Profinite`), and `Spec Ω` is the cofiltered limit of the
`Spec L`, with affine transition maps (`FiniteGaloisIntermediateField.isLimitSpecCone`).

The results of `MathlibStaging.AlgebraicGeometry.AffineTransitionLimit` (EGA IV, 8.8.2) therefore
apply to `Spec Ω = lim Spec L`: morphisms and isomorphisms between base changes of schemes of finite
presentation over some `L` are base changes of morphisms over a larger finite Galois `L'`, and
affine schemes of finite presentation over `Ω` are base changes of affine schemes over some `L`. See
`MathlibStaging.AlgebraicGeometry.FiniteGaloisLimitExamples`.

## Main definitions

* `FiniteGaloisIntermediateField.specDiagram`, `FiniteGaloisIntermediateField.specCone`: the
  diagram of the `Spec L` for the finite Galois subextensions `L ⊆ Ω` and its cone with point
  `Spec Ω`.
-/

@[expose] public section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace FiniteGaloisIntermediateField

variable (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω]

/-- The diagram of the `Spec L` for the finite Galois subextensions `L` of `Ω/K`. -/
@[simps] noncomputable
abbrev specDiagram : (FiniteGaloisIntermediateField K Ω)ᵒᵖ ⥤ Scheme.{u} where
  obj L := Spec (.of L.unop)
  map h := Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (leOfHom h.unop)).toRingHom)
  map_id L := by
    rw [← Spec.map_id]
    rfl
  map_comp h h' := by
    rw [← Spec.map_comp]
    rfl

instance (L : (FiniteGaloisIntermediateField K Ω)ᵒᵖ) : IsAffine ((specDiagram K Ω).obj L) :=
  inferInstanceAs (IsAffine (Spec _))

instance {L L' : (FiniteGaloisIntermediateField K Ω)ᵒᵖ} (h : L ⟶ L') :
    IsAffineHom ((specDiagram K Ω).map h) :=
  inferInstanceAs (IsAffineHom (Spec.map _))

/-- The cone of the projections `Spec Ω ⟶ Spec L`. -/
@[simps] noncomputable
abbrev specCone : Cone (specDiagram K Ω) where
  pt := Spec (.of Ω)
  π.app L := Spec.map (CommRingCat.ofHom (algebraMap L.unop Ω))
  π.naturality L L' h := by
    have : Spec.map (CommRingCat.ofHom (algebraMap L'.unop Ω)) =
        Spec.map (CommRingCat.ofHom (algebraMap L.unop Ω)) ≫
          Spec.map (CommRingCat.ofHom
            (IntermediateField.inclusion (leOfHom h.unop)).toRingHom) := by
      rw [← Spec.map_comp]
      rfl
    exact (Category.id_comp _).trans this

variable [IsGalois K Ω]

/-- For a Galois extension `Ω/K`, `Spec Ω` is the cofiltered limit of the `Spec L` for the finite
Galois subextensions `L`. -/
noncomputable
def isLimitSpecCone : IsLimit (specCone K Ω) :=
  IsLimit.equivOfNatIsoOfIso (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl) _ _
    (Cone.ext (Iso.refl _) fun _ ↦ rfl)
    (isLimitOfPreserves Scheme.Spec (isColimitRingCocone K Ω).op)

end FiniteGaloisIntermediateField
