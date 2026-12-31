/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.FieldTheory.Galois.GaloisClosure
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# A field extension as the limit of its subextensions

Let `Ω/K` be a field extension and `L i` a directed family of intermediate fields whose union is
`Ω`. Then `Ω` is the filtered colimit of the `L i` (`IntermediateField.isColimitRingCocone`), and
`Spec Ω` is the cofiltered limit of the `Spec (L i)`, with affine transition maps
(`IntermediateField.isLimitSpecCone`). Two cases are used:
* for a Galois extension `Ω/K` (for example an algebraic closure of a perfect field `K`), the
  finite Galois subextensions (`FiniteGaloisIntermediateField.isLimitSpecCone`);
* for an algebraic extension `Ω/K` (for example an algebraic closure of any field), the finite
  subextensions (`FiniteIntermediateField.isLimitSpecCone`).

The results of `MathlibStaging.AlgebraicGeometry.AffineTransitionLimit` (EGA IV, 8.8.2) therefore
apply to `Spec Ω = lim Spec (L i)`: morphisms and isomorphisms between base changes of schemes of
finite presentation over some `L i` are base changes of morphisms over a larger `L j`, and affine
schemes of finite presentation over `Ω` are base changes of affine schemes over some `L i`. See
`MathlibStaging.AlgebraicGeometry.FiniteGaloisLimitExamples`.

## Main definitions

* `IntermediateField.specDiagram`, `IntermediateField.specCone`: the diagram of the `Spec (L i)`
  for a monotone family `L` of intermediate fields of `Ω/K` and its cone with point `Spec Ω`.
* `FiniteGaloisIntermediateField.specDiagram`, `FiniteGaloisIntermediateField.specCone`: the same
  for the finite Galois subextensions.
* `FiniteIntermediateField`: the finite subextensions of `Ω/K`, a directed set.
-/

@[expose] public section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace IntermediateField

variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] {ι : Type u} [Preorder ι]
  (L : ι →o IntermediateField K Ω)

/-- The diagram of the subfields `L i` of `Ω`, as commutative rings. -/
@[simps] noncomputable
def ringDiagram : ι ⥤ CommRingCat.{u} where
  obj i := .of (L i)
  map h := CommRingCat.ofHom (IntermediateField.inclusion (L.monotone (leOfHom h))).toRingHom

/-- The cocone of the inclusions `L i ⟶ Ω`. -/
@[simps] noncomputable
def ringCocone : Cocone (ringDiagram L) where
  pt := .of Ω
  ι.app i := CommRingCat.ofHom (algebraMap (L i) Ω)

/-- A directed family of subfields of `Ω` whose union is `Ω` has `Ω` as filtered colimit. -/
noncomputable
def isColimitRingCocone [IsDirected ι (· ≤ ·)] [Nonempty ι] (hL : ∀ x : Ω, ∃ i, x ∈ L i) :
    IsColimit (ringCocone L) :=
  isColimitOfReflects (forget CommRingCat) <| Types.FilteredColimit.isColimitOf' _ _
    (fun (x : Ω) ↦ ⟨(hL x).choose, ⟨x, (hL x).choose_spec⟩, rfl⟩)
    (fun i _ _ e ↦ ⟨i, 𝟙 i, Subtype.ext e⟩)

/-- The diagram of the `Spec (L i)` for a monotone family of intermediate fields of `Ω/K`. -/
@[simps] noncomputable
abbrev specDiagram : ιᵒᵖ ⥤ Scheme.{u} where
  obj i := Spec (.of (L i.unop))
  map h := Spec.map (CommRingCat.ofHom
    (IntermediateField.inclusion (L.monotone (leOfHom h.unop))).toRingHom)
  map_id L := by
    rw [← Spec.map_id]
    rfl
  map_comp h h' := by
    rw [← Spec.map_comp]
    rfl

instance (i : ιᵒᵖ) : IsAffine ((specDiagram L).obj i) :=
  inferInstanceAs (IsAffine (Spec _))

instance {i j : ιᵒᵖ} (h : i ⟶ j) : IsAffineHom ((specDiagram L).map h) :=
  inferInstanceAs (IsAffineHom (Spec.map _))

/-- The cone of the projections `Spec Ω ⟶ Spec (L i)`. -/
@[simps] noncomputable
abbrev specCone : Cone (specDiagram L) where
  pt := Spec (.of Ω)
  π.app i := Spec.map (CommRingCat.ofHom (algebraMap (L i.unop) Ω))
  π.naturality i j h := by
    have : Spec.map (CommRingCat.ofHom (algebraMap (L j.unop) Ω)) =
        Spec.map (CommRingCat.ofHom (algebraMap (L i.unop) Ω)) ≫
          Spec.map (CommRingCat.ofHom
            (IntermediateField.inclusion (L.monotone (leOfHom h.unop))).toRingHom) := by
      rw [← Spec.map_comp]
      rfl
    exact (Category.id_comp _).trans this

/-- For a directed family of intermediate fields `L i` of `Ω/K` whose union is `Ω`, `Spec Ω` is
the cofiltered limit of the `Spec (L i)`. -/
noncomputable
def isLimitSpecCone [IsDirected ι (· ≤ ·)] [Nonempty ι] (hL : ∀ x : Ω, ∃ i, x ∈ L i) :
    IsLimit (specCone L) :=
  IsLimit.equivOfNatIsoOfIso (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl) _ _
    (Cone.ext (Iso.refl _) fun _ ↦ rfl)
    (isLimitOfPreserves Scheme.Spec (isColimitRingCocone L hL).op)

end IntermediateField

namespace FiniteGaloisIntermediateField

variable (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω]

/-- The inclusion of the finite Galois subextensions into all intermediate fields. -/
abbrev toIntermediateFieldHom : FiniteGaloisIntermediateField K Ω →o IntermediateField K Ω :=
  ⟨(↑), fun _ _ h ↦ h⟩

/-- The diagram of the `Spec L` for the finite Galois subextensions `L` of `Ω/K`. -/
noncomputable abbrev specDiagram : (FiniteGaloisIntermediateField K Ω)ᵒᵖ ⥤ Scheme.{u} :=
  IntermediateField.specDiagram (toIntermediateFieldHom K Ω)

/-- The cone of the projections `Spec Ω ⟶ Spec L`. -/
noncomputable abbrev specCone : Cone (specDiagram K Ω) :=
  IntermediateField.specCone (toIntermediateFieldHom K Ω)

variable [IsGalois K Ω]

/-- For a Galois extension `Ω/K`, `Spec Ω` is the cofiltered limit of the `Spec L` for the finite
Galois subextensions `L`. -/
noncomputable
def isLimitSpecCone : IsLimit (specCone K Ω) :=
  IntermediateField.isLimitSpecCone _ fun x ↦
    ⟨adjoin K {x}, subset_adjoin K {x} rfl⟩

end FiniteGaloisIntermediateField

/-- The finite subextensions of a field extension `Ω/K`, ordered by inclusion. -/
abbrev FiniteIntermediateField (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω] : Type u :=
  {E : IntermediateField K Ω // FiniteDimensional K E}

namespace FiniteIntermediateField

variable (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω]

instance (E : FiniteIntermediateField K Ω) : FiniteDimensional K E.val := E.property

instance : IsDirected (FiniteIntermediateField K Ω) (· ≤ ·) :=
  ⟨fun E F ↦
    ⟨⟨E.val ⊔ F.val, inferInstance⟩, le_sup_left (a := E.val), le_sup_right (a := E.val)⟩⟩

instance : Nonempty (FiniteIntermediateField K Ω) := ⟨⟨⊥, inferInstance⟩⟩

/-- The inclusion of the finite subextensions into all intermediate fields. -/
abbrev toIntermediateFieldHom : FiniteIntermediateField K Ω →o IntermediateField K Ω :=
  ⟨Subtype.val, fun _ _ h ↦ h⟩

/-- The diagram of the `Spec L` for the finite subextensions `L` of `Ω/K`. -/
noncomputable abbrev specDiagram : (FiniteIntermediateField K Ω)ᵒᵖ ⥤ Scheme.{u} :=
  IntermediateField.specDiagram (toIntermediateFieldHom K Ω)

/-- The cone of the projections `Spec Ω ⟶ Spec L`. -/
noncomputable abbrev specCone : Cone (specDiagram K Ω) :=
  IntermediateField.specCone (toIntermediateFieldHom K Ω)

/-- For an algebraic extension `Ω/K`, `Spec Ω` is the cofiltered limit of the `Spec L` for the
finite subextensions `L`. -/
noncomputable
def isLimitSpecCone [Algebra.IsAlgebraic K Ω] : IsLimit (specCone K Ω) :=
  IntermediateField.isLimitSpecCone _ fun x ↦
    ⟨⟨IntermediateField.adjoin K {x},
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)⟩,
      IntermediateField.mem_adjoin_simple_self K x⟩

end FiniteIntermediateField
