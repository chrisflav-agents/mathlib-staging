/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.Geometry.RingedSpace.Stalks
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import MathlibStaging.Algebra.CharP.Lemmas

/-!
# The absolute Frobenius of a scheme

Let `X` be a scheme in which the prime `p` vanishes. The absolute Frobenius `F_X : X ⟶ X` is the
identity on the underlying space and `f ↦ f ^ p` on sections. It is natural in `X`
(`Scheme.Hom.comp_frobenius`), and for an affine scheme `Spec R` it is `Spec` of the Frobenius of
`R` (`Scheme.frobenius_Spec`). In particular, for a scheme `X` over a field `k` of characteristic
`p`, `F_X` lies over the Frobenius of `Spec k`, which is an isomorphism if `k` is perfect.

## Main definitions

* `AlgebraicGeometry.Scheme.frobenius X p hp`: the absolute Frobenius of `X`, for
  `hp : (p : Γ(X, ⊤)) = 0`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.comp_frobenius`: `f ≫ F_Y = F_X ≫ f`.
* `AlgebraicGeometry.Scheme.frobenius_Spec`: `F_{Spec R} = Spec.map (frobenius R p)`.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

namespace AlgebraicGeometry

universe u

namespace Scheme

variable (X : Scheme.{u}) (p : ℕ) (hp : (p : Γ(X, ⊤)) = 0)

include hp in
lemma natCast_eq_zero_of_natCast_top_eq_zero (U : X.Opens) : (p : Γ(X, U)) = 0 := by
  rw [← map_natCast (X.presheaf.map (homOfLE le_top).op).hom, hp, map_zero]

include hp in
lemma natCast_stalk_eq_zero (x : X) : (p : X.presheaf.stalk x) = 0 := by
  rw [← map_natCast (X.presheaf.germ ⊤ x trivial).hom, hp, map_zero]

variable [Fact p.Prime]

/-- The Frobenius `f ↦ f ^ p` on the structure presheaf of a scheme in which `p` vanishes. -/
noncomputable def frobeniusPresheaf : X.presheaf ⟶ X.presheaf where
  app U := CommRingCat.ofHom (frobeniusOfNatCastEqZero _ p
    (natCast_eq_zero_of_natCast_top_eq_zero X p hp U.unop))
  naturality _ _ i := by
    ext f
    exact (map_pow (X.presheaf.map i).hom f p).symm

/-- **The absolute Frobenius** of a scheme `X` in which the prime `p` vanishes: the identity on the
underlying space, and `f ↦ f ^ p` on sections. -/
noncomputable def frobenius : X ⟶ X where
  base := 𝟙 _
  c := frobeniusPresheaf X p hp
  prop x := by
    let φ := PresheafedSpace.Hom.stalkMap (X := X.toPresheafedSpace) (Y := X.toPresheafedSpace)
      ⟨𝟙 _, frobeniusPresheaf X p hp⟩ x
    have hφ : φ = CommRingCat.ofHom
        (frobeniusOfNatCastEqZero _ p (natCast_stalk_eq_zero X p hp x)) := by
      refine TopCat.Presheaf.stalk_hom_ext _ fun U hx ↦ ?_
      rw [PresheafedSpace.stalkMap_germ]
      ext f
      exact map_pow (X.presheaf.germ U x hx).hom f p
    refine ⟨fun a ha ↦ ?_⟩
    have ha' : IsUnit (φ.hom a) := ha
    rw [hφ] at ha'
    exact (isUnit_pow_iff (Fact.out : p.Prime).ne_zero).mp ha'

@[simp]
lemma frobenius_base : (frobenius X p hp).base = 𝟙 _ :=
  rfl

lemma frobenius_apply (x : X) : frobenius X p hp x = x :=
  rfl

lemma frobenius_preimage (U : X.Opens) : frobenius X p hp ⁻¹ᵁ U = U :=
  rfl

lemma frobenius_app (U : X.Opens) (f : Γ(X, U)) : (frobenius X p hp).app U f = f ^ p :=
  rfl

instance : Surjective (frobenius X p hp) :=
  ⟨fun x ↦ ⟨x, rfl⟩⟩

/-- **Naturality of the absolute Frobenius.** -/
@[reassoc]
lemma Hom.comp_frobenius {X Y : Scheme.{u}} (f : X ⟶ Y) (hX : (p : Γ(X, ⊤)) = 0)
    (hY : (p : Γ(Y, ⊤)) = 0) : f ≫ frobenius Y p hY = frobenius X p hX ≫ f := by
  refine Scheme.Hom.ext rfl fun U ↦ ?_
  rw [eqToHom_op, eqToHom_map]
  ext s
  exact map_pow (f.app U).hom s p

/-- The absolute Frobenius of `Spec R` is `Spec` of the Frobenius of `R`. -/
lemma frobenius_Spec (R : CommRingCat.{u}) [CharP R p] (hp : (p : Γ(Spec R, ⊤)) = 0) :
    frobenius (Spec R) p hp = Spec.map (CommRingCat.ofHom (_root_.frobenius R p)) := by
  refine ext_of_isAffine ?_
  rw [← Iso.cancel_iso_inv_left (Scheme.ΓSpecIso R), ← Scheme.ΓSpecIso_inv_naturality]
  ext f
  exact (map_pow (Scheme.ΓSpecIso R).inv.hom f p).symm

end Scheme

end AlgebraicGeometry
