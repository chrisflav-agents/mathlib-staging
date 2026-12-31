/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.AlgClosed.MaximalIsogeny
public import MathlibStaging.AlgebraicGeometry.AlgClosed.AbelianVariety
public import MathlibStaging.AlgebraicGeometry.Group.HeightOneQuotientGroup
public import MathlibStaging.AlgebraicGeometry.FrobeniusQuotient

/-!
# Serre's criterion: isogeny-maximal morphisms pull back invariant differentials injectively

Let `k` be an algebraically closed field of characteristic `p`, `X` a geometrically integral
scheme of finite type over `k` and `γ : X ⟶ C` an isogeny-maximal generating morphism to an
abelian variety. If `X` satisfies Serre's condition `R(V)^p ∩ 𝒪_P = 𝒪_P^p` (e.g. `X` normal), then
`γ^*` is injective on invariant differentials (Serre, *Groupes algébriques et corps de classes*,
exposé 10, Théorème 3, b-2, with Remarque 1).

The proof follows Serre. Let `n* ⊆ s_C` be the kernel of `γ^*` and `n = (n*)^⊥ ⊆ t_C`, a restricted
Lie subalgebra (`InvariantDerivation.pMap_mem_pullbackOrthogonal`). Let `B = C / n` be the height
one quotient, an abelian variety, and `C' = C / t_C`, so that `C ⟶ C'` factors as
`C ⟶ B ⟶ C'` (`q`). The composite `X ⟶ C ⟶ B` pulls back all invariant differentials of `B` to
`0`, so it factors through the Frobenius quotient `X ⟶ X / k(X)^p` (A4d). Under Serre's condition,
`X / k(X)^p ⟶ X` (induced by the absolute Frobenius) is an isomorphism over the Frobenius of
`Spec k`, and so is the morphism `C' ⟶ C` induced by the Frobenius of `C` after twisting. Twisting
`B` by the Frobenius of `k` (which leaves the scheme unchanged and composes the structure
morphism with `Spec` of the Frobenius) turns `q` followed by `C' ⟶ C` into a homomorphism
`B^{(1/p)} ⟶ C` through which `γ` factors. Isogeny-maximality makes it an isomorphism, so `q` has
degree one, and comparing degrees `p ^ dim C = deg (C ⟶ C') = deg q · deg (C ⟶ B) = p ^ dim n`
gives `n = t_C`, i.e. `n* = 0`.

## Main results

* `AlgebraicGeometry.InvariantDifferential.pullbackAt_genericPoint_mem_invariant`: invariant
  differentials pull back to invariant differentials along homomorphisms.
* `AlgebraicGeometry.InvariantDerivation.pullbackAt_comp_toHeightOneQuotient_eq_zero`: the
  composite `X ⟶ C ⟶ C / n` kills all invariant differentials.
* `AlgebraicGeometry.InvariantDerivation.app_mem_subring_frobeniusField`: **a morphism killing
  all invariant differentials has functions killed by all derivations**, so it factors through
  the Frobenius quotient (A4d).
* `AlgebraicGeometry.InvariantDerivation.fromTwist`: the morphism `(C / n)^{(1/p)} ⟶ C` induced
  by the Frobenius of `C`, bijective on points (`fromTwist_bijective`) and a homomorphism
  (`isMonHom_fromTwist`).
* `AlgebraicGeometry.InvariantDifferential.injective_pullbackAt_of_isIsogenyMaximal`: **Serre's
  criterion**.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GrpObj Module

namespace AlgebraicGeometry

universe u

variable {k : Type u} [Field k]

attribute [local instance] Over.stalkAlgebra

/-! ### Twisting along an automorphism of the base -/

section twist

variable (e : Spec (.of k) ⟶ Spec (.of k)) [IsIso e]

/-- The twist of an abelian variety by an automorphism `e` of `Spec k`: the same scheme, with
structure morphism composed with `e`, is an abelian variety for the transported group law. -/
lemma isAbelianVariety_map (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A] :
    letI := Functor.Monoidal.ofChosenFiniteProducts (Over.map e)
    letI : GrpObj ((Over.map e).obj A) := Functor.grpObjObj
    IsAbelianVariety ((Over.map e).obj A) :=
  letI := Functor.Monoidal.ofChosenFiniteProducts (Over.map e)
  letI : GrpObj ((Over.map e).obj A) := Functor.grpObjObj
  { isProper := inferInstanceAs (IsProper (A.hom ≫ e))
    geometricallyIntegral := inferInstanceAs (GeometricallyIntegral (A.hom ≫ e)) }

end twist

namespace InvariantDifferential

variable [IsAlgClosed k]

/-- **Invariant differentials pull back to invariant differentials along homomorphisms.** -/
lemma pullbackAt_genericPoint_mem_invariant {A G : Over (Spec (.of k))} [GrpObj A]
    [IsAbelianVariety A] [GrpObj G] [IsAbelianVariety G] (φ : A ⟶ G) [IsMonHom φ]
    (ω : invariant G) : pullbackAt φ (genericPoint A.left) ω ∈ invariant A := fun g ↦ by
  rw [kaehlerStalkMap_pullbackAt, translationIso_hom_comp, pullbackAt_comp_translation]

end InvariantDifferential

namespace InvariantDerivation

open InvariantDifferential

variable [IsAlgClosed k] {C : Over (Spec (.of k))} [GrpObj C] [IsAbelianVariety C]
  {X : Over (Spec (.of k))} [IsIntegral X.left] (γ : X ⟶ C)

/-- An invariant differential orthogonal to `n = (ker γ^*)^⊥` lies in `ker γ^*`. -/
lemma pullbackAt_eq_zero_of_forall_pairing_eq_zero {ω : InvariantDifferential.invariant C}
    (h : ∀ D ∈ pullbackOrthogonal γ, pairing C D ω = 0) :
    pullbackAt γ (genericPoint X.left) ω = 0 := by
  have hω : ω ∈ Submodule.dualCoannihilator
      (LinearMap.ker (pullbackAt γ (genericPoint X.left))).dualAnnihilator := by
    refine (Submodule.mem_dualCoannihilator _).mpr fun l hl ↦ ?_
    obtain ⟨D, rfl⟩ := pairing_surjective l
    exact h D ((mem_pullbackOrthogonal_iff γ D).mpr fun ω' hω' ↦
      (Submodule.mem_dualAnnihilator _).mp hl ω' hω')
  rw [Subspace.dualAnnihilator_dualCoannihilator_eq] at hω
  exact hω

variable (p : ℕ) [Fact p.Prime] [CharP k p]

/-- **The composite `X ⟶ C ⟶ C / n` kills all invariant differentials**, for
`n = (ker γ^*)^⊥`: the pullbacks of invariant differentials of `C / n` to `C` are orthogonal to
`n`, hence lie in `ker γ^*`. -/
theorem pullbackAt_comp_toHeightOneQuotient_eq_zero
    (ω : InvariantDifferential.invariant
      (heightOneQuotient C (pullbackOrthogonal γ).toSubmodule p)) :
    pullbackAt (γ ≫ toHeightOneQuotient (pullbackOrthogonal γ).toSubmodule p)
      (genericPoint X.left) ω = 0 := by
  let n := (pullbackOrthogonal γ).toSubmodule
  let θ : InvariantDifferential.invariant C :=
    ⟨pullbackAt (toHeightOneQuotient n p) (genericPoint C.left) ω,
      pullbackAt_genericPoint_mem_invariant _ ω⟩
  have hθ : pullbackAt γ (genericPoint X.left) θ = 0 :=
    pullbackAt_eq_zero_of_forall_pairing_eq_zero γ fun D hD ↦ (algebraMap k _).injective (by
      rw [algebraMap_pairing, map_zero]
      exact pairing_pullbackAt_toHeightOneQuotient_eq_zero n p hD ω)
  have hv : pullbackAt (toHeightOneQuotient n p) (γ.left (genericPoint X.left)) ω =
      valueAt (γ.left (genericPoint X.left)) θ :=
    Over.toGenericKaehler_injective C _ (by
      rw [toGenericKaehler_pullbackAt, toGenericKaehler_valueAt])
  rw [pullbackAt_comp, hv]
  exact hθ

end InvariantDerivation

namespace InvariantDerivation

open InvariantDifferential

variable [IsAlgClosed k] {G : Over (Spec (.of k))} [GrpObj G] [IsAbelianVariety G]
  {X : Over (Spec (.of k))} [IsIntegral X.left]

/-- **Morphisms with vanishing differential (A4d).** If `φ : X ⟶ G` kills all invariant
differentials of the abelian variety `G` at the generic point of `X`, then the functions pulled
back along `φ` are killed by all derivations of `k(X)`, so `φ` factors through the Frobenius
quotient of `X`. Since the invariant derivations are regular, `Δ ∘ φ^* = ∑ᵢ ⟨Δ, φ^* ωᵢ⟩ φ^* ∘ Dᵢ`
on the stalk of `G` at the image of the generic point, which vanishes. -/
theorem app_mem_subring_frobeniusField (φ : X ⟶ G)
    (hφ : ∀ ω : InvariantDifferential.invariant G, pullbackAt φ (genericPoint X.left) ω = 0)
    (V : G.left.Opens) (s : Γ(G.left, V)) :
    φ.left.app V s ∈ HeightOneQuotient.subring (Over.frobeniusField X) (φ.left ⁻¹ᵁ V) := by
  intro hη
  refine Over.mem_frobeniusField.mpr fun Δ ↦ ?_
  have e : X.left.presheaf.germ _ _ hη (φ.left.app V s) =
      (φ.left.stalkMapOfSpecializes (specializes_refl _)).hom (G.left.presheaf.germ V _ hη s) :=
    (ConcreteCategory.congr_hom
      (φ.left.germ_stalkMapOfSpecializes (specializes_refl _) V hη) s).symm
  rw [e, apply_stalkMapOfSpecializes φ _ Δ]
  simp [hφ]

end InvariantDerivation

namespace InvariantDerivation

variable [IsAlgClosed k] {C : Over (Spec (.of k))} [GrpObj C] [IsAbelianVariety C] (p : ℕ)
  [Fact p.Prime] [CharP k p]

/-- The factorization `C / n ⟶ C / t_C` of `C ⟶ C / t_C`, which exists since `k(C)^{t_C}` is
contained in `k(C)^n`. -/
noncomputable def toHeightOneQuotientTop (n : Submodule k (invariant C)) :
    heightOneQuotient C n p ⟶ heightOneQuotient C ⊤ p :=
  have : CharP C.left.functionField p := Over.charP_functionField C p
  lift n p (toHeightOneQuotient ⊤ p) fun V s h ↦ mem_constantsField.mpr fun D _ ↦
    mem_constantsField.mp (HeightOneQuotient.app_mem_subring _ (pow_mem_constantsField p ⊤) V s h)
      D Submodule.mem_top

omit [IsAlgClosed k] in
@[reassoc (attr := simp)]
lemma toHeightOneQuotient_toHeightOneQuotientTop (n : Submodule k (invariant C)) :
    toHeightOneQuotient n p ≫ toHeightOneQuotientTop p n = toHeightOneQuotient ⊤ p :=
  toHeightOneQuotient_lift _ _ _ _

/-- **The degree count.** If `C ⟶ C / t_C` factors through `C ⟶ C / n` by a morphism of degree
one, then `n = t_C`: the degrees are `p ^ dim C = 1 · p ^ dim n`. -/
lemma eq_top_of_degree_eq_one {n : Submodule k (invariant C)} (hn : ∀ D ∈ n, pMap C p D ∈ n)
    (q : heightOneQuotient C n p ⟶ heightOneQuotient C ⊤ p)
    (hπq : toHeightOneQuotient n p ≫ q = toHeightOneQuotient ⊤ p) [IsDominant q.left]
    (hq : q.left.degree = 1) : n = ⊤ := by
  have hd := Scheme.Hom.degree_comp (toHeightOneQuotient n p).left q.left
  rw [hq, _root_.one_mul,
    Scheme.Hom.degree_congr (g := (toHeightOneQuotient ⊤ p).left) (by rw [← Over.comp_left, hπq]),
    degree_toHeightOneQuotient ⊤ p (fun _ _ ↦ Submodule.mem_top),
    degree_toHeightOneQuotient n p hn] at hd
  exact Submodule.eq_top_of_finrank_eq
    ((Nat.pow_right_injective (Fact.out : p.Prime).two_le hd).symm.trans (finrank_top _ _))

omit [IsAlgClosed k] in
/-- `C / n ⟶ C / t_C` is bijective on points, since `C ⟶ C / n` and `C ⟶ C / t_C` are. -/
lemma bijective_toHeightOneQuotientTop (n : Submodule k (invariant C)) :
    Function.Bijective (toHeightOneQuotientTop p n).left := by
  have h (x : C.left) : (toHeightOneQuotientTop p n).left ((toHeightOneQuotient n p).left x) =
      (toHeightOneQuotient ⊤ p).left x := by
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, toHeightOneQuotient_toHeightOneQuotientTop]
  have hπ := (isHomeomorph_toHeightOneQuotient (A := C) n p).bijective
  have hπ' := (isHomeomorph_toHeightOneQuotient (A := C) ⊤ p).bijective
  refine ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := hπ.2 a
    obtain ⟨b, rfl⟩ := hπ.2 b
    rw [h, h] at hab
    rw [hπ'.1 hab]
  · obtain ⟨x, rfl⟩ := hπ'.2 y
    exact ⟨_, h x⟩

omit [IsAlgClosed k] in
instance (n : Submodule k (invariant C)) : Surjective (toHeightOneQuotientTop p n).left :=
  ⟨(bijective_toHeightOneQuotientTop p n).2⟩

variable (k) in
/-- The Frobenius `Spec k ⟶ Spec k`, the spectrum of `x ↦ x ^ p`. It is an isomorphism, since
`k` is perfect. -/
noncomputable abbrev specFrobenius : Spec (.of k) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (_root_.frobenius k p))

instance : IsIso (specFrobenius k p) := by
  have : IsIso (CommRingCat.ofHom (_root_.frobenius k p)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (bijective_frobenius k p)
  infer_instance

omit [IsAlgClosed k] in
lemma specFrobenius_eq : specFrobenius k p =
    (Spec (.of k)).frobenius p (Over.natCast_Spec_eq_zero (k := k) p) :=
  (Scheme.frobenius_Spec p (CommRingCat.of k) _).symm

/-- The morphism `C / t_C ⟶ C` induced by the absolute Frobenius of `C`. -/
noncomputable def frobeniusTop : (heightOneQuotient C ⊤ p).left ⟶ C.left :=
  have : CharP C.left.functionField p := Over.charP_functionField C p
  HeightOneQuotient.frobeniusLift (constantsField C ⊤).toSubfield (pow_mem_constantsField p ⊤)
    (Over.natCast_appTop_eq_zero C p)

omit [IsAlgClosed k] in
@[reassoc]
lemma toHeightOneQuotient_frobeniusTop : (toHeightOneQuotient ⊤ p).left ≫ frobeniusTop p =
    C.left.frobenius p (Over.natCast_appTop_eq_zero C p) :=
  have : CharP C.left.functionField p := Over.charP_functionField C p
  HeightOneQuotient.toHeightOneQuotient_frobeniusLift _ _ _

omit [IsAlgClosed k] in
/-- `C / t_C ⟶ C` lies over the Frobenius of `Spec k`. -/
lemma frobeniusTop_comp :
    frobeniusTop p ≫ C.hom = (heightOneQuotient C ⊤ p).hom ≫ specFrobenius k p := by
  have : CharP C.left.functionField p := Over.charP_functionField C p
  rw [specFrobenius_eq]
  exact HeightOneQuotient.frobeniusLift_comp _ _ _ _ _ _
    (InvariantDerivation.toHeightOneQuotient_hom ⊤ p)

omit [IsAlgClosed k] in
lemma frobeniusTop_bijective : Function.Bijective (frobeniusTop (C := C) p) :=
  have : CharP C.left.functionField p := Over.charP_functionField C p
  HeightOneQuotient.frobeniusLift_bijective _ _ _

omit [IsAlgClosed k] in
instance : Surjective (frobeniusTop (C := C) p) :=
  ⟨(frobeniusTop_bijective p).2⟩

/-- **The twisted Frobenius** `(C / n)^{(1/p)} ⟶ C`: the composite `C / n ⟶ C / t_C ⟶ C`, a
morphism over `k` after twisting `C / n` by the Frobenius of `Spec k` (`Over.map`, the same
scheme with structure morphism composed with the Frobenius). -/
noncomputable def fromTwist (n : Submodule k (invariant C)) :
    (Over.map (specFrobenius k p)).obj (heightOneQuotient C n p) ⟶ C :=
  Over.homMk ((toHeightOneQuotientTop p n).left ≫ frobeniusTop p) (by
    rw [Category.assoc, frobeniusTop_comp, ← Category.assoc, Over.w (toHeightOneQuotientTop p n)]
    rfl)

omit [IsAlgClosed k] in
lemma fromTwist_left (n : Submodule k (invariant C)) :
    (fromTwist p n).left = (toHeightOneQuotientTop p n).left ≫ frobeniusTop p :=
  rfl

omit [IsAlgClosed k] in
lemma fromTwist_bijective (n : Submodule k (invariant C)) :
    Function.Bijective (fromTwist p n).left := by
  have h : ⇑(fromTwist p n).left =
      ⇑(frobeniusTop (C := C) p) ∘ ⇑(toHeightOneQuotientTop p n).left :=
    funext fun x ↦ Scheme.Hom.comp_apply _ _ x
  rw [h]
  exact (frobeniusTop_bijective p).comp (bijective_toHeightOneQuotientTop p n)

instance (n : Submodule k (invariant C)) : Surjective (fromTwist p n).left :=
  ⟨(fromTwist_bijective p n).2⟩

/-- **The twisted Frobenius is a homomorphism**, for the group law of `C / n` transported to its
twist: by rigidity, since it maps the unit to the unit. -/
lemma isMonHom_fromTwist (n : Submodule k (invariant C)) :
    letI := Functor.Monoidal.ofChosenFiniteProducts (Over.map (specFrobenius k p))
    letI : GrpObj ((Over.map (specFrobenius k p)).obj (heightOneQuotient C n p)) :=
      Functor.grpObjObj
    IsMonHom (fromTwist p n) := by
  let := Functor.Monoidal.ofChosenFiniteProducts (Over.map (specFrobenius k p))
  let : GrpObj ((Over.map (specFrobenius k p)).obj (heightOneQuotient C n p)) :=
    Functor.grpObjObj
  have : IsAbelianVariety ((Over.map (specFrobenius k p)).obj (heightOneQuotient C n p)) :=
    isAbelianVariety_map _ _
  have hε : (Functor.LaxMonoidal.ε (Over.map (specFrobenius k p))).left ≫
      (Spec (.of k)).frobenius p (Over.natCast_Spec_eq_zero p) = 𝟙 _ := by
    rw [← specFrobenius_eq]
    simpa using Over.w (Functor.LaxMonoidal.ε (Over.map (specFrobenius k p)))
  refine IsAbelianVariety.isMonHom_of_one_comp _ ?_
  ext1
  simp only [fromTwist, Functor.obj.η_def, Over.comp_left, Over.map_map_left, Over.homMk_left,
    InvariantDerivation.one_def, quotientOne, Category.assoc]
  rw [← Over.comp_left_assoc (toHeightOneQuotient n p) (toHeightOneQuotientTop p n),
    toHeightOneQuotient_toHeightOneQuotientTop, toHeightOneQuotient_frobeniusTop,
    Scheme.Hom.comp_frobenius p η[C].left (Over.natCast_Spec_eq_zero p)
      (Over.natCast_appTop_eq_zero C p), ← Category.assoc]
  exact (congr_arg (· ≫ η[C].left) hε).trans (Category.id_comp _)

end InvariantDerivation

namespace InvariantDifferential

open InvariantDerivation

/-- **Serre's criterion** (*Groupes algébriques et corps de classes*, exposé 10, Théorème 3, b-2,
with Remarque 1). Over an algebraically closed field of characteristic `p`, an isogeny-maximal
generating morphism `γ : X ⟶ C` from a geometrically integral scheme of finite type satisfying
Serre's condition `R(V)^p ∩ 𝒪_P = 𝒪_P^p` (`Over.IsPowClosed`, e.g. `X` normal) pulls back
invariant differentials injectively. -/
theorem injective_pullbackAt_of_isIsogenyMaximal [IsAlgClosed k] (p : ℕ) [Fact p.Prime]
    [CharP k p] {X : Over (Spec (.of k))} [GeometricallyIntegral X.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] {C : Over (Spec (.of k))} [GrpObj C]
    [IsAbelianVariety C] {γ : X ⟶ C} (hγ : Over.IsIsogenyMaximal γ) (hX : Over.IsPowClosed X p) :
    Function.Injective (pullbackAt γ (genericPoint X.left)) := by
  have : CharP X.left.functionField p := Over.charP_functionField X p
  have : CharP C.left.functionField p := Over.charP_functionField C p
  -- the restricted Lie subalgebra `n = (ker γ^*)^⊥` and the quotients `C / n`, `C / t_C`
  let n := (pullbackOrthogonal γ).toSubmodule
  have hn : ∀ D ∈ n, pMap C p D ∈ n := fun D hD ↦ pMap_mem_pullbackOrthogonal γ p hD
  let π := InvariantDerivation.toHeightOneQuotient n p
  -- the composite `X ⟶ C ⟶ C / n` factors through the Frobenius quotient `X / k(X)^p`
  have hg := app_mem_subring_frobeniusField (γ ≫ π)
    (pullbackAt_comp_toHeightOneQuotient_eq_zero γ p)
  let β := Over.frobeniusQuotientLift X p (γ ≫ π) hg
  have hβ : Over.toFrobeniusQuotient X p ≫ β = γ ≫ π :=
    Over.toFrobeniusQuotient_frobeniusQuotientLift X p _ hg
  have : IsIso (Over.fromFrobeniusQuotient X p) := Over.isIso_fromFrobeniusQuotient X p hX
  -- the twist `B^{(1/p)}` of `B = C / n` and the homomorphism `q'' : B^{(1/p)} ⟶ C`
  let := Functor.Monoidal.ofChosenFiniteProducts (Over.map (specFrobenius k p))
  let : GrpObj ((Over.map (specFrobenius k p)).obj (InvariantDerivation.heightOneQuotient C n p)) :=
    Functor.grpObjObj
  have : IsAbelianVariety
      ((Over.map (specFrobenius k p)).obj (InvariantDerivation.heightOneQuotient C n p)) :=
    isAbelianVariety_map _ _
  let q'' := fromTwist p n
  have : IsMonHom q'' := isMonHom_fromTwist p n
  let β'' : X ⟶ (Over.map (specFrobenius k p)).obj (InvariantDerivation.heightOneQuotient C n p) :=
    Over.homMk (inv (Over.fromFrobeniusQuotient X p) ≫ β.left) (by
      rw [Over.map_obj_hom, Category.assoc, ← Category.assoc β.left, Over.w β,
        ← Over.fromFrobeniusQuotient_hom, IsIso.inv_hom_id_assoc])
  have hβq : β'' ≫ q'' = γ := by
    ext1
    simp only [β'', q'', Over.comp_left, Over.homMk_left, fromTwist_left]
    rw [Category.assoc, IsIso.inv_comp_eq,
      ← cancel_epi (Over.toFrobeniusQuotient X p).left,
      Over.toFrobeniusQuotient_fromFrobeniusQuotient_assoc, ← Over.comp_left_assoc, hβ,
      Over.comp_left_assoc, ← Over.comp_left_assoc π, toHeightOneQuotient_toHeightOneQuotientTop,
      toHeightOneQuotient_frobeniusTop, Scheme.Hom.comp_frobenius p γ.left
        (Over.natCast_appTop_eq_zero X p) (Over.natCast_appTop_eq_zero C p)]
  -- `γ` factors through the homomorphism `q''`, so `q''` is an isomorphism
  have hgen : Over.IsGenerating β'' := by
    have h := hγ.isGenerating
    rw [← hβq, Over.IsGenerating, Over.range_generatedι_comp_hom] at h
    refine Set.eq_univ_iff_forall.mpr fun z ↦ ?_
    obtain ⟨y, hy, hyz⟩ := (h ▸ Set.mem_univ (q''.left z) : q''.left z ∈ q''.left '' _)
    exact (fromTwist_bijective p n).1 hyz ▸ hy
  have hdim : topologicalKrullDim ((Over.map (specFrobenius k p)).obj
      (InvariantDerivation.heightOneQuotient C n p)).left ≤ topologicalKrullDim C.left :=
    (isHomeomorph_toHeightOneQuotient n p).topologicalKrullDim_eq.ge
  have : IsIso q'' := hγ.2 _ β'' q'' hgen hβq hdim
  -- so `C / n ⟶ C / t_C` has degree one, and `p ^ dim n = p ^ dim C`
  have : IsIso ((toHeightOneQuotientTop p n).left ≫ frobeniusTop p) :=
    (Over.forget _).map_isIso q''
  have hd₁ := Scheme.Hom.degree_eq_one_of_isOpenImmersion
    ((toHeightOneQuotientTop p n).left ≫ frobeniusTop p)
  rw [Scheme.Hom.degree_comp] at hd₁
  exact (pullbackOrthogonal_eq_top_iff γ).mp ((LieSubalgebra.toSubmodule_eq_top _).mp
    (eq_top_of_degree_eq_one p hn _ (toHeightOneQuotient_toHeightOneQuotientTop p n)
      (Nat.dvd_one.mp ⟨(frobeniusTop p).degree, by rw [mul_comm]; exact hd₁.symm⟩)))

end InvariantDifferential

end AlgebraicGeometry
