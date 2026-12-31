/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.WeilRestriction

/-!
# Examples: Weil restriction

Usage examples (tests) for `MathlibStaging.AlgebraicGeometry.WeilRestriction` and
`MathlibStaging.RingTheory.WeilRestriction`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The universal property of the Weil restriction of an algebra. -/
example {K L B A : Type u} [CommRing K] [CommRing L] [Algebra K L] [Module.Free K L]
    [Module.Finite K L] [CommRing B] [Algebra L B] [CommRing A] [Algebra K A] :
    Nonempty ((Algebra.WeilRestriction (Module.Free.chooseBasis K L) (id : B → B) →ₐ[K] A) ≃
      (B →ₐ[L] A ⊗[K] L)) :=
  ⟨Algebra.WeilRestriction.homEquiv _ _ A fun x ↦ ⟨MvPolynomial.X x, MvPolynomial.aeval_X _ _⟩⟩

/-- **The Weil restriction of a scheme** over a finite free `K`-algebra `L` in which finite sets
of points lie in affine opens: morphisms `T_L ⟶ Y` over `Spec L` are uniquely base changes of
morphisms `T ⟶ R_{L/K}(Y)` composed with the counit. -/
example {K L : Type u} [CommRing K] [CommRing L] [Algebra K L] [Module.Free K L]
    [Module.Finite K L] (Y : Over (Spec (.of L)))
    (hY : ∀ S : Set Y.left, S.Finite → ∃ U : Y.left.Opens, IsAffineOpen U ∧ S ⊆ U)
    {T : Over (Spec (.of K))}
    (g : (Over.pullback (WeilRestriction.specMap K L)).obj T ⟶ Y) :
    ∃! t : T ⟶ WeilRestriction.obj (WeilRestriction.representableByGlued K Y hY),
      (Over.pullback (WeilRestriction.specMap K L)).map t ≫ WeilRestriction.counit _ = g :=
  WeilRestriction.existsUnique_comp_counit _ g

/-- The Weil restriction of a separated scheme locally of finite type is separated and locally of
finite type. -/
example {K L : Type u} [CommRing K] [CommRing L] [Algebra K L] [Module.Free K L]
    [Module.Finite K L] (Y : Over (Spec (.of L))) [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom]
    (hY : ∀ S : Set Y.left, S.Finite → ∃ U : Y.left.Opens, IsAffineOpen U ∧ S ⊆ U) :
    IsSeparated (WeilRestriction.obj (WeilRestriction.representableByGlued K Y hY)).hom ∧
      LocallyOfFiniteType (WeilRestriction.obj (WeilRestriction.representableByGlued K Y hY)).hom :=
  ⟨WeilRestriction.isSeparated_obj hY, WeilRestriction.locallyOfFiniteType_obj hY⟩

/-- Along a purely inseparable field extension, the Weil restriction of a quasi-compact scheme
is quasi-compact. -/
example {K L : Type u} [Field K] [Field L] [Algebra K L] [Module.Finite K L]
    [IsPurelyInseparable K L] (Y : Over (Spec (.of L))) [CompactSpace Y.left]
    (hY : ∀ S : Set Y.left, S.Finite → ∃ U : Y.left.Opens, IsAffineOpen U ∧ S ⊆ U) :
    QuasiCompact (WeilRestriction.obj (WeilRestriction.representableByGlued K Y hY)).hom :=
  WeilRestriction.quasiCompact_obj hY
