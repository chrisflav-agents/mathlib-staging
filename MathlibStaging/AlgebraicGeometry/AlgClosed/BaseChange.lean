/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import MathlibStaging.AlgebraicGeometry.AlgClosed.Isogeny
public import MathlibStaging.AlgebraicGeometry.Group.BaseChange
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Abelian varieties over arbitrary fields, by base change

Several results on abelian varieties over an algebraically closed field `K̄` extend to an arbitrary
field `K` by base change along `Spec K̄ ⟶ Spec K` for an algebraic closure `K̄` of `K`. Nothing is
descended: the objects and morphisms are defined over `K`, and base change is only used to check
properties.
* Equalities of morphisms can be checked after base change, since base change along the
  fpqc covering `Spec K̄ ⟶ Spec K` is faithful (`AlgebraicGeometry.Over.faithful_pullback`).
* Being an isomorphism can be checked after base change (fpqc descent of isomorphisms,
  `AlgebraicGeometry.descendsAlong_isomorphisms_surjective_inf_flat_inf_quasicompact`).

## Main results

* `AlgebraicGeometry.IsAbelianVariety.isMonHom_of_one_comp_of_field`: a morphism from an abelian
  variety to a separated group scheme locally of finite type mapping `1` to `1` is a homomorphism.
* `AlgebraicGeometry.IsAbelianVariety.isTranslatedHom_of_field`: every such morphism is a
  translated homomorphism.
* `AlgebraicGeometry.IsAbelianVariety.isIso_of_degree_eq_one_of_field`: a surjective homomorphism
  of abelian varieties of degree one is an isomorphism.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace AlgebraicGeometry

universe u

variable {K : Type u} [Field K]

/-- The morphism `Spec K̄ ⟶ Spec K` for the algebraic closure `K̄` of `K`. -/
noncomputable abbrev Spec.algebraicClosureHom (K : Type u) [Field K] :
    Spec (.of (AlgebraicClosure K)) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))

namespace IsAbelianVariety

open scoped CategoryTheory.Obj

variable {A B : Over (Spec (.of K))} [GrpObj A] [GrpObj B]

/-- A morphism `h` of group schemes over `K` is a homomorphism if its base change along a
quasi-compact, surjective and flat `Spec L ⟶ Spec K` is one. -/
lemma isMonHom_of_isMonHom_pullback_map {L : Type u} [Field L] (f : Spec (.of L) ⟶ Spec (.of K))
    (h : A ⟶ B) [IsMonHom ((Over.pullback f).map h)] : IsMonHom h := by
  refine ⟨(Over.pullback f).map_injective ?_, (Over.pullback f).map_injective ?_⟩
  · rw [← cancel_epi (Functor.LaxMonoidal.ε (Over.pullback f)), Functor.map_comp,
      ← Category.assoc, ← Functor.obj.η_def, IsMonHom.one_hom,
      Functor.obj.η_def]
  · rw [← cancel_epi (Functor.LaxMonoidal.μ (Over.pullback f) A A), Functor.map_comp,
      ← Category.assoc, ← Functor.obj.μ_def, IsMonHom.mul_hom, Functor.map_comp,
      ← Functor.LaxMonoidal.μ_natural_assoc, Functor.obj.μ_def]

section isTranslatedHom

variable [IsAbelianVariety A] [IsSeparated B.hom] [LocallyOfFiniteType B.hom]

/-- **Morphisms of abelian varieties mapping `1` to `1` are homomorphisms**, over any field: the
statement holds after base change to an algebraic closure of `K`
(`AlgebraicGeometry.IsAbelianVariety.isMonHom_of_one_comp`), and base change to it is faithful. -/
theorem isMonHom_of_one_comp_of_field (h : A ⟶ B) (h₀ : η[A] ≫ h = η[B]) : IsMonHom h := by
  let f := Spec.algebraicClosureHom K
  have : IsSeparated ((Over.pullback f).obj B).hom := by dsimp; infer_instance
  have : LocallyOfFiniteType ((Over.pullback f).obj B).hom := by dsimp; infer_instance
  have : IsMonHom ((Over.pullback f).map h) := by
    refine isMonHom_of_one_comp _ ?_
    rw [Functor.obj.η_def, Category.assoc, ← Functor.map_comp, h₀,
      Functor.obj.η_def]
  exact isMonHom_of_isMonHom_pullback_map f h


/-- For a morphism `h` from an abelian variety to a separated group scheme locally of finite type
over any field, `h · h(1)⁻¹` is a homomorphism. -/
instance isMonHom_mul_inv_toUnit_comp_of_field (h : A ⟶ B) :
    IsMonHom (h * (toUnit A ≫ η[A] ≫ h)⁻¹) := by
  refine isMonHom_of_one_comp_of_field _ ?_
  rw [comp_mul, GrpObj.comp_inv, ← Category.assoc η[A], toUnit_unique (η[A] ≫ toUnit A) (𝟙 _),
    Category.id_comp, _root_.mul_inv_cancel, one_eq_one]

/-- **Morphisms of abelian varieties are translated homomorphisms**, over any field: every
morphism `h : A ⟶ B` from an abelian variety to a separated group scheme locally of finite type is
`h = (h · h(1)⁻¹) · h(1)`. -/
theorem isTranslatedHom_of_field (h : A ⟶ B) : IsTranslatedHom h :=
  ⟨_, inferInstance, η[A] ≫ h, (_root_.inv_mul_cancel_right _ _).symm⟩

end isTranslatedHom

section isogeny

variable {A C : Over (Spec (.of K))} [GrpObj A] [GrpObj C] [IsAbelianVariety A] [IsAbelianVariety C]

/-- **Homomorphisms of degree one**, over any field. A surjective homomorphism `q` of abelian
varieties of degree one is an isomorphism: it is an isomorphism over a nonempty open `U` of the
target, hence so is its base change to an algebraic closure over the preimage of `U`. Over the
algebraic closure this makes the base change an isomorphism
(`AlgebraicGeometry.IsAbelianVariety.isIso_of_isIso_morphismRestrict`), and isomorphisms descend
along `Spec K̄ ⟶ Spec K`. -/
theorem isIso_of_degree_eq_one_of_field (q : C ⟶ A) [IsMonHom q] [IsDominant q.left]
    (h : q.left.degree = 1) : IsIso q := by
  obtain ⟨U, hU, hiso⟩ := q.left.exists_isIso_morphismRestrict_of_bijective C.hom A.hom (Over.w q)
    ((Scheme.Hom.degree_eq_one_iff _).mp h)
  let f := Spec.algebraicClosureHom K
  have H := Over.isPullback_pullback_map_left f q
  have : Surjective q.left :=
    surjective_of_isDominant_of_isClosed_range q.left q.left.isClosedMap.isClosed_range
  have : Surjective ((Over.pullback f).map q).left :=
    MorphismProperty.of_isPullback (P := @Surjective) H this
  obtain ⟨y, hy⟩ := (pullback.fst A.hom f).surjective (genericPoint A.left)
  have : IsIso ((Over.pullback f).map q) :=
    isIso_of_isIso_morphismRestrict _ _ ⟨y, show pullback.fst A.hom f y ∈ U from hy ▸ hU⟩
      (isIso_morphismRestrict_of_isPullback H U)
  have : IsIso ((Over.pullback f).map q).left :=
    inferInstanceAs (IsIso ((Over.forget _).map ((Over.pullback f).map q)))
  have : IsIso q.left := MorphismProperty.of_isPullback_of_descendsAlong
    (P := MorphismProperty.isomorphisms _) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) H.flip
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ this
  have : IsIso ((Over.forget _).map q) := this
  exact isIso_of_reflects_iso q (Over.forget _)

end isogeny

end IsAbelianVariety

end AlgebraicGeometry
