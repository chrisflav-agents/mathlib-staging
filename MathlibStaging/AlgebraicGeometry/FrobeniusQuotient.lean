/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.Frobenius
public import MathlibStaging.AlgebraicGeometry.HeightOneQuotient
public import MathlibStaging.AlgebraicGeometry.Kaehler
public import MathlibStaging.FieldTheory.PurelyInseparable.Jacobson

/-!
# The Frobenius quotient of an integral scheme over a field

Let `X` be an integral scheme over a field `k` of characteristic `p`, with function field `K`. The
rational functions killed by all `k`-derivations of `K` form a subfield `E ⊇ K ^ p`
(`Over.frobeniusField`), and the height one quotient `X ⟶ X / E` (`Over.frobeniusQuotient`) has
the universal property: a morphism `g : X ⟶ Y` whose pulled back functions are killed by all
derivations factors through `X / E` (`Over.frobeniusQuotientLift`). This is how a morphism with
vanishing differential is factored in Serre's proof of Théorème 3, b-2 (*Groupes algébriques et
corps de classes*, exposé 10).

The absolute Frobenius `F_X` factors through `X / E` (`Over.fromFrobeniusQuotient`), lying over
the Frobenius of `Spec k`. If `k` is perfect and `X` is of finite type, then `E = K ^ p` by
Jacobson's correspondence (`IntermediateField.exists_pow_eq_of_forall_derivation_apply_eq_zero`).
If moreover the sections of `X` over affine opens contain the `p`-th roots in `K` of their
elements (Serre's Remarque 1: `R(V)^p ∩ 𝒪_P = 𝒪_P^p`; true for normal `X`), then
`X / E ⟶ X` is an isomorphism (`Over.isIso_fromFrobeniusQuotient`): the Frobenius quotient is the
Frobenius twist of `X`, and morphisms with vanishing differential factor through `F_X`.

## Main definitions

* `AlgebraicGeometry.Over.frobeniusField`: the rational functions killed by all derivations.
* `AlgebraicGeometry.Over.frobeniusQuotient`: the height one quotient `X / E` over `k`.
* `AlgebraicGeometry.Over.frobeniusQuotientLift`: its universal property.
* `AlgebraicGeometry.Over.fromFrobeniusQuotient`: the factorization of the absolute Frobenius.

## Main results

* `AlgebraicGeometry.Over.fromFrobeniusQuotient_hom`: `X / E ⟶ X` lies over the Frobenius of
  `Spec k`.
* `AlgebraicGeometry.Over.isIso_fromFrobeniusQuotient`: under Serre's condition, `X / E ≅ X`.
-/

@[expose] public section

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

variable {k : Type u} [Field k]

namespace HeightOneQuotient

variable {X : Scheme.{u}} [IsIntegral X] {p : ℕ} [Fact p.Prime] [CharP X.functionField p]
  (E : Subfield X.functionField) (hE : ∀ x : X.functionField, x ^ p ∈ E) (hp : (p : Γ(X, ⊤)) = 0)

/-- **The Frobenius factors through every height one quotient**: the morphism `X / E ⟶ X`
induced by the absolute Frobenius `F_X`, since `E` contains the `p`-th powers. -/
noncomputable def frobeniusLift : heightOneQuotient E hE ⟶ X :=
  lift E hE (X.frobenius p hp) fun _ s ↦ pow_mem_subring E hE s

@[reassoc (attr := simp)]
lemma toHeightOneQuotient_frobeniusLift :
    toHeightOneQuotient E hE ≫ frobeniusLift E hE hp = X.frobenius p hp :=
  toHeightOneQuotient_lift _ _ _ _

/-- **`X / E ⟶ X` is bijective on points**: composed with the bijection `X ⟶ X / E`, it is the
absolute Frobenius, the identity on points. -/
lemma frobeniusLift_bijective : Function.Bijective (frobeniusLift E hE hp) := by
  have h (x : X) : frobeniusLift E hE hp (toHeightOneQuotient E hE x) = x := by
    rw [← Scheme.Hom.comp_apply, toHeightOneQuotient_frobeniusLift, Scheme.frobenius_apply]
  refine ⟨fun a b hab ↦ ?_, fun x ↦ ⟨_, h x⟩⟩
  obtain ⟨a, rfl⟩ := toHeightOneQuotient_surjective E hE a
  obtain ⟨b, rfl⟩ := toHeightOneQuotient_surjective E hE b
  rw [h, h] at hab
  rw [hab]

/-- `X / E ⟶ X` lies over the Frobenius of the base. -/
@[reassoc]
lemma frobeniusLift_comp {S : Scheme.{u}} (hS : (p : Γ(S, ⊤)) = 0) (r : X ⟶ S)
    (r' : heightOneQuotient E hE ⟶ S) (h : toHeightOneQuotient E hE ≫ r' = r) :
    frobeniusLift E hE hp ≫ r = r' ≫ S.frobenius p hS :=
  hom_ext E hE (by
    rw [toHeightOneQuotient_frobeniusLift_assoc, reassoc_of% h,
      Scheme.Hom.comp_frobenius p r hp hS])

end HeightOneQuotient

namespace Over

variable (X : Over (Spec (.of k))) [IsIntegral X.left]

lemma charP_functionField (p : ℕ) [CharP k p] : CharP X.left.functionField p :=
  letI := X.hom.stalkAlgebra (genericPoint X.left)
  charP_of_injective_algebraMap (algebraMap k X.left.functionField).injective p

/-- The rational functions on `X` killed by all `k`-derivations of the function field. If `k` is
perfect and `X` is of finite type, these are the `p`-th powers. -/
noncomputable def frobeniusField : Subfield X.left.functionField :=
  letI := X.hom.stalkAlgebra (genericPoint X.left)
  (IntermediateField.constants
    (Set.univ : Set (Derivation k X.left.functionField X.left.functionField))).toSubfield

variable {X} in
lemma mem_frobeniusField {f : X.left.functionField} :
    f ∈ frobeniusField X ↔ letI := X.hom.stalkAlgebra (genericPoint X.left)
      ∀ D : Derivation k X.left.functionField X.left.functionField, D f = 0 := by
  let := X.hom.stalkAlgebra (genericPoint X.left)
  exact ⟨fun h D ↦ h D trivial, fun h D _ ↦ h D⟩

/-- Serre's condition `R(V)^p ∩ 𝒪_P = 𝒪_P^p` (exposé 10, Remarque 1), on affine opens: a
rational function whose `p`-th power is a section over a nonempty affine open is a section. It
holds for normal schemes, e.g. for normalizations
(`AlgebraicGeometry.Scheme.exists_germToFunctionField_normalization_eq_of_pow`). -/
def IsPowClosed (p : ℕ) : Prop :=
  ∀ ⦃U : X.left.Opens⦄, IsAffineOpen U → ∀ [Nonempty U] ⦃t : X.left.functionField⦄
    ⦃s : Γ(X.left, U)⦄, X.left.germToFunctionField U s = t ^ p →
      ∃ s' : Γ(X.left, U), X.left.germToFunctionField U s' = t

variable (p : ℕ) [Fact p.Prime] [CharP X.left.functionField p]

omit [Fact p.Prime] in
lemma pow_mem_frobeniusField (f : X.left.functionField) : f ^ p ∈ frobeniusField X :=
  letI := X.hom.stalkAlgebra (genericPoint X.left)
  IntermediateField.pow_mem_constants p _ f

omit [Fact p.Prime] [CharP X.left.functionField p] in
lemma appTop_mem_subring_frobeniusField (r : Γ(Spec (.of k), ⊤)) :
    X.hom.appTop r ∈ HeightOneQuotient.subring (frobeniusField X) ⊤ := fun h ↦ by
  let := X.hom.stalkAlgebra (genericPoint X.left)
  obtain ⟨c, rfl⟩ : ∃ c, (Scheme.ΓSpecIso (.of k)).inv c = r :=
    ⟨(Scheme.ΓSpecIso (.of k)).hom r, by simp⟩
  have e : X.left.presheaf.germ ⊤ (genericPoint X.left) h
      (X.hom.appTop ((Scheme.ΓSpecIso (.of k)).inv c)) = algebraMap k _ c := by
    rw [Scheme.Hom.stalkAlgebra_algebraMap]
    rfl
  rw [e]
  exact (IntermediateField.constants _).algebraMap_mem c

/-- **The Frobenius quotient** `X / E` of `X`, for `E` the rational functions killed by all
derivations, as a scheme over `k`. -/
noncomputable def frobeniusQuotient : Over (Spec (.of k)) :=
  Over.mk (HeightOneQuotient.liftSpec (frobeniusField X) (pow_mem_frobeniusField X p) X.hom
    (appTop_mem_subring_frobeniusField X))

/-- The quotient morphism `X ⟶ X / E`. -/
noncomputable def toFrobeniusQuotient : X ⟶ frobeniusQuotient X p :=
  Over.homMk (toHeightOneQuotient (frobeniusField X) (pow_mem_frobeniusField X p))
    (HeightOneQuotient.toHeightOneQuotient_liftSpec _ _ X.hom _)

lemma toFrobeniusQuotient_left : (toFrobeniusQuotient X p).left =
    toHeightOneQuotient (frobeniusField X) (pow_mem_frobeniusField X p) :=
  rfl

instance : IsIntegral (frobeniusQuotient X p).left :=
  HeightOneQuotient.isIntegral (frobeniusField X) (pow_mem_frobeniusField X p)

instance : Epi (toFrobeniusQuotient X p).left :=
  inferInstanceAs (Epi (toHeightOneQuotient (frobeniusField X) (pow_mem_frobeniusField X p)))

instance : Surjective (toFrobeniusQuotient X p).left :=
  HeightOneQuotient.surjective _ _

variable {X p} in
/-- Morphisms out of `X / E` are determined by their composite with `X ⟶ X / E`. -/
lemma frobeniusQuotient_hom_ext {Y : Over (Spec (.of k))} {f₁ f₂ : frobeniusQuotient X p ⟶ Y}
    (h : toFrobeniusQuotient X p ≫ f₁ = toFrobeniusQuotient X p ≫ f₂) : f₁ = f₂ := by
  ext1
  exact HeightOneQuotient.hom_ext _ _ (congr_arg CommaMorphism.left h)

/-- **The universal property of the Frobenius quotient.** A morphism `g : X ⟶ Y` over `k` whose
pulled back functions are killed by all derivations of `k(X)` factors through `X ⟶ X / E`. -/
noncomputable def frobeniusQuotientLift {Y : Over (Spec (.of k))} (g : X ⟶ Y)
    (hg : ∀ (V : Y.left.Opens) (s : Γ(Y.left, V)),
      g.left.app V s ∈ HeightOneQuotient.subring (frobeniusField X) (g.left ⁻¹ᵁ V)) :
    frobeniusQuotient X p ⟶ Y :=
  Over.homMk (HeightOneQuotient.lift _ (pow_mem_frobeniusField X p) g.left hg)
    (HeightOneQuotient.hom_ext _ (pow_mem_frobeniusField X p)
      ((HeightOneQuotient.toHeightOneQuotient_lift_assoc _ _ g.left hg Y.hom).trans
        ((Over.w g).trans (HeightOneQuotient.toHeightOneQuotient_liftSpec _ _ X.hom _).symm)))

@[reassoc (attr := simp)]
lemma toFrobeniusQuotient_frobeniusQuotientLift {Y : Over (Spec (.of k))} (g : X ⟶ Y)
    (hg : ∀ (V : Y.left.Opens) (s : Γ(Y.left, V)),
      g.left.app V s ∈ HeightOneQuotient.subring (frobeniusField X) (g.left ⁻¹ᵁ V)) :
    toFrobeniusQuotient X p ≫ frobeniusQuotientLift X p g hg = g := by
  ext1
  exact HeightOneQuotient.toHeightOneQuotient_lift _ _ g.left hg

section frobenius

variable [CharP k p]

omit [IsIntegral X.left] [Fact p.Prime] [CharP X.left.functionField p] in
lemma natCast_Spec_eq_zero : (p : Γ(Spec (.of k), ⊤)) = 0 := by
  rw [← map_natCast (Scheme.ΓSpecIso (.of k)).inv.hom, CharP.cast_eq_zero, map_zero]

omit [IsIntegral X.left] [Fact p.Prime] [CharP X.left.functionField p] in
lemma natCast_appTop_eq_zero : (p : Γ(X.left, ⊤)) = 0 := by
  rw [← map_natCast X.hom.appTop.hom, natCast_Spec_eq_zero, map_zero]

/-- **The Frobenius factors through the Frobenius quotient**: the morphism `X / E ⟶ X` induced
by the absolute Frobenius `F_X`, since `p`-th powers are killed by all derivations. -/
noncomputable def fromFrobeniusQuotient : (frobeniusQuotient X p).left ⟶ X.left :=
  HeightOneQuotient.frobeniusLift (frobeniusField X) (pow_mem_frobeniusField X p)
    (natCast_appTop_eq_zero X p)

@[reassoc (attr := simp)]
lemma toFrobeniusQuotient_fromFrobeniusQuotient :
    (toFrobeniusQuotient X p).left ≫ fromFrobeniusQuotient X p =
      X.left.frobenius p (natCast_appTop_eq_zero X p) :=
  HeightOneQuotient.toHeightOneQuotient_frobeniusLift _ _ _

/-- `X / E ⟶ X` lies over the Frobenius of `Spec k`. -/
@[reassoc]
lemma fromFrobeniusQuotient_hom :
    fromFrobeniusQuotient X p ≫ X.hom =
      (frobeniusQuotient X p).hom ≫ Spec.map (CommRingCat.ofHom (_root_.frobenius k p)) := by
  rw [← Scheme.frobenius_Spec p _ (natCast_Spec_eq_zero p)]
  exact HeightOneQuotient.frobeniusLift_comp _ _ _ _ _ _
    (HeightOneQuotient.toHeightOneQuotient_liftSpec _ _ X.hom _)

omit [IsIntegral X.left] [CharP X.left.functionField p] in
lemma frobenius_app_injective (U : X.left.Opens) [IsReduced X.left] :
    Function.Injective ((X.left.frobenius p (natCast_appTop_eq_zero X p)).app U) := by
  refine (injective_iff_map_eq_zero
    (frobeniusOfNatCastEqZero _ p (Scheme.natCast_eq_zero_of_natCast_top_eq_zero _ p
      (natCast_appTop_eq_zero X p) U))).mpr fun a ha ↦ ?_
  exact IsReduced.eq_zero a ⟨p, ha⟩

/-- **The Frobenius quotient is the Frobenius twist** under Serre's condition: if `k` is perfect,
`X` is of finite type and the `p`-th roots in `k(X)` of sections over affine opens are sections,
then `X / E ⟶ X` is an isomorphism. -/
theorem isIso_fromFrobeniusQuotient [PerfectField k] [LocallyOfFiniteType X.hom]
    (hX : IsPowClosed X p) : IsIso (fromFrobeniusQuotient X p) := by
  let := X.hom.stalkAlgebra (genericPoint X.left)
  have := X.hom.essFiniteType_stalkAlgebra (genericPoint X.left)
  refine HeightOneQuotient.isIso_lift _ _ _ _ (fun U : X.left.affineOpens ↦ U.val)
    (iSup_affineOpens_eq_top X.left) (fun U ↦ U.property) (fun U ↦ U.property)
    (fun U ↦ frobenius_app_injective X p U.val) fun U f hf ↦ ?_
  by_cases hη : genericPoint X.left ∈ U.val
  · have : Nonempty U.val := ⟨⟨_, hη⟩⟩
    obtain ⟨t, ht⟩ := IntermediateField.exists_pow_eq_of_forall_derivation_apply_eq_zero p
      (k := k) (mem_frobeniusField.mp (hf hη))
    obtain ⟨s', hs'⟩ := hX U.property (s := f) ht.symm
    refine ⟨s', germ_injective_of_isIntegral X.left _ hη ?_⟩
    rw [Scheme.frobenius_app, map_pow]
    exact (congr_arg (· ^ p) hs').trans ht
  · obtain ⟨V, hV⟩ := U
    obtain rfl : V = ⊥ := by
      refine eq_bot_iff.mpr fun x hx ↦ hη ?_
      exact ((genericPoint_spec X.left).mem_open_set_iff V.isOpen).mpr ⟨x, trivial, hx⟩
    exact ⟨0, @Subsingleton.elim _ (inferInstanceAs (Subsingleton Γ(X.left, ⊥))) _ _⟩

end frobenius

end Over

end AlgebraicGeometry
