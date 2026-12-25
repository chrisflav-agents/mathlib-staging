/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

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

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The scheme-theoretic image of a quasi-compact morphism from a reduced scheme is reduced. -/
instance Scheme.Hom.isReduced_image [QuasiCompact f] [IsReduced X] : IsReduced f.image := by
  have (U : f.image.Opens) : _root_.IsReduced ((f.toImage.base _* X.presheaf).obj (.op U)) :=
    inferInstanceAs (_root_.IsReduced Γ(X, f.toImage ⁻¹ᵁ U))
  have (x : f.image) : _root_.IsReduced (f.image.presheaf.stalk x) :=
    have : _root_.IsReduced
        ((TopCat.Presheaf.stalkFunctor CommRingCat x).obj (f.toImage.base _* X.presheaf)) :=
      (f.toImage.base _* X.presheaf).isReduced_stalk x
    isReduced_of_injective _ (f.stalkFunctor_toImage_injective x)
  exact isReduced_of_isReduced_stalk _

/-- The underlying set of the scheme-theoretic image of a quasi-compact morphism is the closure of
its range. -/
lemma Scheme.Hom.range_imageι [QuasiCompact f] : Set.range f.imageι = closure (Set.range f) := by
  rw [IdealSheafData.range_subschemeι, Hom.support_ker]

/-- If a quasi-compact morphism has closed range, e.g. if it is universally closed, then the
underlying set of its scheme-theoretic image is its range. -/
lemma Scheme.Hom.range_imageι_of_isClosed [QuasiCompact f] (hf : IsClosed (Set.range f)) :
    Set.range f.imageι = Set.range f := by
  rw [f.range_imageι, hf.closure_eq]

end AlgebraicGeometry
