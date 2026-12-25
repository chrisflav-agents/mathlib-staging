/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import MathlibStaging.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

variable {X : Scheme.{u}} {R : CommRingCat.{u}}

/-- If `f : X ⟶ Spec R` is universally closed, then the induced map `R ⟶ Γ(X, ⊤)` is integral.
This is `isIntegral_appTop_of_universallyClosed` composed with `Γ(Spec R, ⊤) ≅ R`. -/
theorem isIntegral_ΓSpecIso_inv_comp_appTop (f : X ⟶ Spec R) [UniversallyClosed f] :
    ((Scheme.ΓSpecIso R).inv ≫ f.appTop).hom.IsIntegral := by
  apply RingHom.isIntegral_respectsIso.2 (e := (Scheme.ΓSpecIso _).symm.commRingCatIsoToRingEquiv)
  exact isIntegral_appTop_of_universallyClosed f

/-- A universally closed morphism is surjective onto its scheme-theoretic image. -/
instance {Y : Scheme.{u}} (f : X ⟶ Y) [UniversallyClosed f] : Surjective f.toImage :=
  f.surjective_toImage f.isClosedMap.isClosed_range

end AlgebraicGeometry
