/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.Group.InvariantDerivation

/-!
# Invariant derivations are regular

Let `G` be an abelian variety over an algebraically closed field `k`, with function field `K`.
An invariant derivation `D` of `K` maps the functions regular at any point `x` of `G` to functions
regular at `x`: it restricts to a derivation `D_x` of the stalk `𝒪_{G,x}`. The set of points at
which `D` is regular contains a nonempty open (the derivatives of the generators of the sections
over an affine open are regular on a neighbourhood of the generic point), it is stable under
translations since `D` is invariant, and it is stable under generization since stalks at
generizations are localizations. As the translations act transitively on the closed points, it
contains every closed point, hence every point.

Consequently, for the basis `ωᵢ` of invariant differentials and the dual basis `Dᵢ` of invariant
derivations, every differential `ξ` of `𝒪_{G,x}` is `∑ᵢ ⟨Dᵢ_x, ξ⟩ ωᵢ`: the values of the
invariant differentials at `x` form a basis of `Ω[𝒪_{G,x}⁄k]`, not only of the differentials of
`K`. This is what allows pulling back along morphisms that are not dominant.

## Main results

* `AlgebraicGeometry.InvariantDerivation.isRegularAt`: invariant derivations are regular at every
  point.
* `AlgebraicGeometry.InvariantDerivation.restrictStalk`: the restriction `D_x` of an invariant
  derivation to the stalk at `x`.
* `AlgebraicGeometry.InvariantDerivation.sum_kaehlerStalkPairing_restrictStalk_smul_valueAt`:
  `ξ = ∑ᵢ ⟨Dᵢ_x, ξ⟩ ωᵢ(x)` for every differential `ξ` of `𝒪_{G,x}`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GrpObj

namespace AlgebraicGeometry

universe u

variable {k : Type u} [Field k]

attribute [local instance] Over.stalkAlgebra

namespace Over

variable (A : Over (Spec (.of k))) [IsIntegral A.left]

/-- The restriction of functions regular at `x` to the function field. -/
noncomputable abbrev toGenericStalk (x : A.left) :
    A.left.presheaf.stalk x →+* A.left.presheaf.stalk (genericPoint A.left) :=
  ((𝟙 A : A ⟶ A).left.stalkMapOfSpecializes (genericPoint_specializes_id_left A x)).hom

lemma toGenericStalk_germ {U : A.left.Opens} {x : A.left} (hx : x ∈ U) (s : Γ(A.left, U)) :
    toGenericStalk A x (A.left.presheaf.germ U x hx s) = A.left.presheaf.germ U _
      ((genericPoint_specializes x).mem_open U.isOpen hx) s :=
  Scheme.Hom.stalkMapOfSpecializes_germ_of_eq_id _ rfl _ _ _ _ _

lemma toGenericStalk_eq_stalkSpecializes (x : A.left) :
    toGenericStalk A x = (A.left.presheaf.stalkSpecializes (genericPoint_specializes x)).hom := by
  refine RingHom.ext fun f ↦ ?_
  obtain ⟨U, hU, s, rfl⟩ := A.left.presheaf.exists_germ_eq f
  rw [toGenericStalk_germ, TopCat.Presheaf.germ_stalkSpecializes_apply]

lemma toGenericStalk_injective (x : A.left) : Function.Injective (toGenericStalk A x) := by
  rw [toGenericStalk_eq_stalkSpecializes]
  exact IsFractionRing.injective (A.left.presheaf.stalk x) A.left.functionField

lemma toGenericStalk_algebraMap (x : A.left) (c : k) :
    toGenericStalk A x (algebraMap k _ c) = algebraMap k _ c :=
  stalkMapOfSpecializes_algebraMap (𝟙 A) _ c

/-- `toGenericStalk` is compatible with specializations. -/
lemma toGenericStalk_stalkSpecializes {x y : A.left} (h : x ⤳ y) (f : A.left.presheaf.stalk y) :
    toGenericStalk A x ((A.left.presheaf.stalkSpecializes h).hom f) = toGenericStalk A y f := by
  rw [toGenericStalk_eq_stalkSpecializes, toGenericStalk_eq_stalkSpecializes,
    ← CommRingCat.comp_apply, TopCat.Presheaf.stalkSpecializes_comp]

/-- A derivation `D` of the function field is *regular at `x`* if it maps functions regular at
`x` to functions regular at `x`. -/
def IsRegularAt (D : Derivation k (A.left.presheaf.stalk (genericPoint A.left))
    (A.left.presheaf.stalk (genericPoint A.left))) (x : A.left) : Prop :=
  ∀ f : A.left.presheaf.stalk x, D (toGenericStalk A x f) ∈ (toGenericStalk A x).range

variable {A} {D : Derivation k (A.left.presheaf.stalk (genericPoint A.left))
    (A.left.presheaf.stalk (genericPoint A.left))}

/-- To check that `D` is regular at a point `x` of an affine open `U`, it suffices to check that
the derivatives of the sections over `U` are regular at `x`, since `𝒪_{A,x}` is a localization of
`Γ(A, U)`. -/
lemma isRegularAt_of_isAffineOpen {U : A.left.Opens} (hU : IsAffineOpen U) {x : A.left}
    (hx : x ∈ U) (h : ∀ a : Γ(A.left, U), D (A.left.presheaf.germ U _
      ((genericPoint_specializes x).mem_open U.isOpen hx) a) ∈ (toGenericStalk A x).range) :
    IsRegularAt A D x := by
  intro f
  let := TopCat.Presheaf.algebra_section_stalk A.left.presheaf (⟨x, hx⟩ : U)
  have := hU.isLocalization_stalk ⟨x, hx⟩
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective
    (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl f
  have hspec := IsLocalization.mk'_spec (A.left.presheaf.stalk x) a b
  have hunit := IsLocalization.map_units (A.left.presheaf.stalk x) b
  have halg (c : Γ(A.left, U)) :
      algebraMap Γ(A.left, U) (A.left.presheaf.stalk x) c = A.left.presheaf.germ U x hx c := rfl
  rw [halg, halg] at hspec
  rw [halg] at hunit
  set u := toGenericStalk A x (IsLocalization.mk' (A.left.presheaf.stalk x) a b)
  set w := toGenericStalk A x ↑hunit.unit⁻¹
  have hu : u * toGenericStalk A x (A.left.presheaf.germ U x hx b) =
      toGenericStalk A x (A.left.presheaf.germ U x hx a) := by
    rw [← map_mul, hspec]
  have hw : w * toGenericStalk A x (A.left.presheaf.germ U x hx b) = 1 := by
    rw [← map_mul, hunit.val_inv_mul, map_one]
  rw [toGenericStalk_germ, toGenericStalk_germ] at hu
  rw [toGenericStalk_germ] at hw
  have hD := congr_arg D hu
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hD
  have key : D u = w * (D (A.left.presheaf.germ U _
      ((genericPoint_specializes x).mem_open U.isOpen hx) a) - u * D (A.left.presheaf.germ U _
        ((genericPoint_specializes x).mem_open U.isOpen hx) b)) := by
    linear_combination (-w) * hD.symm - D u * hw
  rw [key]
  exact mul_mem ⟨_, rfl⟩ (sub_mem (h a) (mul_mem ⟨_, rfl⟩ (h b)))

/-- Regularity is stable under generization. -/
lemma IsRegularAt.of_specializes {x y : A.left} (hxy : x ⤳ y) (hy : IsRegularAt A D y) :
    IsRegularAt A D x := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ :=
    A.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  refine isRegularAt_of_isAffineOpen hU (hxy.mem_open U.isOpen hyU) fun a ↦ ?_
  obtain ⟨g, hg⟩ := hy (A.left.presheaf.germ U y hyU a)
  rw [toGenericStalk_germ] at hg
  exact ⟨(A.left.presheaf.stalkSpecializes hxy).hom g,
    (toGenericStalk_stalkSpecializes A hxy g).trans hg⟩

variable [LocallyOfFiniteType A.hom]

/-- Every derivation of the function field is regular on a nonempty open. -/
lemma exists_isOpen_isRegularAt (D : Derivation k (A.left.presheaf.stalk (genericPoint A.left))
    (A.left.presheaf.stalk (genericPoint A.left))) :
    ∃ V : Set A.left, IsOpen V ∧ genericPoint A.left ∈ V ∧ ∀ x ∈ V, IsRegularAt A D x := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hηU, -⟩ :=
    A.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint A.left))
      isOpen_univ
  let := A.hom.sectionsAlgebra U
  have : Algebra.FiniteType k Γ(A.left, U) := A.hom.finiteType_sectionsAlgebra hU
  obtain ⟨s, hs⟩ := this.out
  choose W hW t ht using fun a : s ↦
    A.left.presheaf.exists_germ_eq (D (A.left.presheaf.germ U _ hηU a))
  refine ⟨(U : Set A.left) ∩ ⋂ a : s, (W a : Set A.left),
    U.isOpen.inter (isOpen_iInter_of_finite fun a ↦ (W a).isOpen),
    ⟨hηU, Set.mem_iInter.mpr hW⟩, fun x hx ↦ ?_⟩
  have hxW : ∀ a : s, x ∈ W a := Set.mem_iInter.mp hx.2
  let := TopCat.Presheaf.algebra_section_stalk A.left.presheaf (⟨_, hηU⟩ : U)
  have := A.hom.isScalarTower_stalkAlgebra U (genericPoint A.left) hηU
  refine isRegularAt_of_isAffineOpen hU hx.1 fun a ↦ ?_
  have ha : a ∈ Algebra.adjoin k (s : Set Γ(A.left, U)) := hs ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    rw [← ht ⟨a, ha⟩, ← toGenericStalk_germ A (hxW ⟨a, ha⟩)]
    exact ⟨_, rfl⟩
  | algebraMap c =>
    have e : A.left.presheaf.germ U _ hηU (algebraMap k Γ(A.left, U) c) =
        algebraMap k _ c :=
      (IsScalarTower.algebraMap_apply k Γ(A.left, U)
        (A.left.presheaf.stalk (genericPoint A.left)) c).symm
    rw [e, Derivation.map_algebraMap]
    exact zero_mem _
  | add a b _ _ ha hb =>
    rw [map_add, map_add]
    exact add_mem ha hb
  | mul a b _ _ ha hb =>
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    refine add_mem (mul_mem ⟨A.left.presheaf.germ U x hx.1 a, ?_⟩ hb)
      (mul_mem ⟨A.left.presheaf.germ U x hx.1 b, ?_⟩ ha) <;>
    exact toGenericStalk_germ A hx.1 _

end Over

namespace InvariantDerivation

open InvariantDifferential

variable {G : Over (Spec (.of k))} [GrpObj G] [IsAbelianVariety G]

/-- The stalk maps of a translation are compatible with its action on the function field. -/
lemma toGenericStalk_stalkMap (g : 𝟙_ (Over (Spec (.of k))) ⟶ G) (y : G.left)
    (f : G.left.presheaf.stalk ((translation g).left y)) :
    Over.toGenericStalk G y (((translation g).left.stalkMap y).hom f) =
      translationFun g (Over.toGenericStalk G _ f) := by
  obtain ⟨W, hW, s, rfl⟩ := G.left.presheaf.exists_germ_eq f
  have hη : genericPoint G.left ∈ W := (genericPoint_specializes _).mem_open W.isOpen hW
  have h1 := Over.toGenericStalk_germ G (U := (translation g).left ⁻¹ᵁ W) (x := y) hW
    ((translation g).left.app W s)
  have h2 := Over.toGenericStalk_germ G (U := W) (x := (translation g).left y) hW s
  rw [Scheme.Hom.germ_stalkMap_apply]
  refine h1.trans ?_
  rw [h2]
  exact (ConcreteCategory.congr_hom (Scheme.Hom.germ_stalkMapOfSpecializes _
    (specializes_of_eq (translation_genericPoint g)) W hη) s).symm

/-- An invariant derivation is regular at `y` if it is regular at the translate of `y`. -/
lemma IsRegularAt.of_translation {D} (hD : D ∈ invariant G) (g : 𝟙_ (Over (Spec (.of k))) ⟶ G)
    {y : G.left} (hy : Over.IsRegularAt G D ((translation g).left y)) :
    Over.IsRegularAt G D y := by
  intro f
  have : IsIso (translation g).left := (Over.forget _).map_isIso (translation g)
  have : IsIso ((translation g).left.stalkMap y) :=
    ((isIso_iff_isIso_stalkMap _).mp inferInstance).2 y
  obtain ⟨f', rfl⟩ := (ConcreteCategory.bijective_of_isIso ((translation g).left.stalkMap y)).2 f
  obtain ⟨d, hd⟩ := hy f'
  refine ⟨((translation g).left.stalkMap y).hom d, ?_⟩
  rw [toGenericStalk_stalkMap, toGenericStalk_stalkMap, hd, hD g]

variable [IsAlgClosed k]

/-- **Invariant derivations are regular everywhere.** -/
theorem isRegularAt {D} (hD : D ∈ invariant G) (x : G.left) : Over.IsRegularAt G D x := by
  have := LocallyOfFiniteType.jacobsonSpace G.hom
  obtain ⟨V, hV, hηV, hreg⟩ := Over.exists_isOpen_isRegularAt D
  obtain ⟨u, hu, huc⟩ := nonempty_inter_closedPoints ⟨_, hηV⟩ hV.isLocallyClosed
  have hclosed {y : G.left} (hyc : y ∈ closedPoints G.left) : Over.IsRegularAt G D y := by
    obtain ⟨g, hg⟩ := exists_translation_apply_eq G hyc huc
    exact IsRegularAt.of_translation hD g (hg ▸ hreg u hu)
  obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints (Z := closure {x}) ⟨x, subset_closure rfl⟩
    isClosed_closure.isLocallyClosed
  exact (hclosed hyc).of_specializes (specializes_iff_mem_closure.mpr hy)

section restrict

variable {D : Derivation k (G.left.presheaf.stalk (genericPoint G.left))
    (G.left.presheaf.stalk (genericPoint G.left))} (hD : D ∈ invariant G) (x : G.left)

omit [IsAlgClosed k] in
lemma toGenericStalk_smul (c : k) (f : G.left.presheaf.stalk x) :
    Over.toGenericStalk G x (c • f) = c • Over.toGenericStalk G x f := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, Over.toGenericStalk_algebraMap]

/-- The function underlying `restrictStalk`. -/
noncomputable def restrictFun (f : G.left.presheaf.stalk x) : G.left.presheaf.stalk x :=
  (isRegularAt hD x f).choose

lemma toGenericStalk_restrictFun (f : G.left.presheaf.stalk x) :
    Over.toGenericStalk G x (restrictFun hD x f) = D (Over.toGenericStalk G x f) :=
  (isRegularAt hD x f).choose_spec

/-- **The restriction of an invariant derivation to a stalk.** An invariant derivation `D` of
`k(G)` restricts to a derivation `D_x` of `𝒪_{G,x}` for every point `x`. -/
noncomputable def restrictStalk :
    Derivation k (G.left.presheaf.stalk x) (G.left.presheaf.stalk x) :=
  Derivation.mk'
    { toFun := restrictFun hD x
      map_add' f g := Over.toGenericStalk_injective G x (by
        rw [map_add, toGenericStalk_restrictFun, toGenericStalk_restrictFun,
          toGenericStalk_restrictFun, map_add, map_add])
      map_smul' c f := Over.toGenericStalk_injective G x (by
        rw [RingHom.id_apply, toGenericStalk_smul, toGenericStalk_restrictFun,
          toGenericStalk_restrictFun, toGenericStalk_smul, D.map_smul]) }
    fun a b ↦ Over.toGenericStalk_injective G x (by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
      rw [map_add, map_mul, map_mul, toGenericStalk_restrictFun, toGenericStalk_restrictFun,
        toGenericStalk_restrictFun, map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul])

@[simp]
lemma toGenericStalk_restrictStalk (f : G.left.presheaf.stalk x) :
    Over.toGenericStalk G x (restrictStalk hD x f) = D (Over.toGenericStalk G x f) :=
  toGenericStalk_restrictFun hD x f

/-- The restriction to the generic point is `D` itself. -/
lemma restrictStalk_genericPoint (f : G.left.presheaf.stalk (genericPoint G.left)) :
    restrictStalk hD (genericPoint G.left) f = D f := by
  have h (f : G.left.presheaf.stalk (genericPoint G.left)) :
      Over.toGenericStalk G (genericPoint G.left) f = f := by
    rw [Over.toGenericStalk_eq_stalkSpecializes, TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  rw [← h (restrictStalk hD _ f), toGenericStalk_restrictStalk, h]

/-- The pairing of `D_x` with a differential at `x` restricts to the pairing of `D` with its
restriction to the generic point. -/
lemma toGenericStalk_kaehlerStalkPairing_restrictStalk (ξ : G.hom.KaehlerStalk x) :
    Over.toGenericStalk G x (Over.kaehlerStalkPairing (restrictStalk hD x) ξ) =
      Over.kaehlerStalkPairing D (Over.toGenericKaehler G x ξ) :=
  ((Over.forall_derivation_stalkMap_iff (𝟙 G) (Over.genericPoint_specializes_id_left G x) D
    (restrictStalk hD x)).mp (fun f ↦ (toGenericStalk_restrictStalk hD x f).symm) ξ).symm

/-- The pairing of the restriction of an invariant derivation with the value of an invariant
differential is the constant `⟨D, ω⟩`. -/
lemma kaehlerStalkPairing_restrictStalk_valueAt (ω : InvariantDifferential.invariant G) :
    Over.kaehlerStalkPairing (restrictStalk hD x) (valueAt x ω) =
      algebraMap k _ (pairing G ⟨D, hD⟩ ω) :=
  Over.toGenericStalk_injective G x (by
    rw [toGenericStalk_kaehlerStalkPairing_restrictStalk, toGenericKaehler_valueAt,
      Over.toGenericStalk_algebraMap, algebraMap_pairing])

/-- The restrictions of commuting invariant derivations commute. -/
lemma lie_restrictStalk_eq_zero {E} (hE : E ∈ invariant G) (h : ⁅D, E⁆ = 0) :
    ⁅restrictStalk hD x, restrictStalk hE x⁆ = 0 := by
  ext f
  refine Over.toGenericStalk_injective G x ?_
  rw [Derivation.commutator_apply, map_sub, toGenericStalk_restrictStalk,
    toGenericStalk_restrictStalk, toGenericStalk_restrictStalk, toGenericStalk_restrictStalk,
    ← Derivation.commutator_apply, h, zero_apply, zero_apply, map_zero]

lemma toGenericStalk_iterate_restrictStalk (n : ℕ) (f : G.left.presheaf.stalk x) :
    Over.toGenericStalk G x ((⇑(restrictStalk hD x))^[n] f) =
      (⇑D)^[n] (Over.toGenericStalk G x f) :=
  Function.Semiconj.iterate_right (fun f ↦ toGenericStalk_restrictStalk hD x f) n f

end restrict

section dualBasis

variable (G)

/-- The invariant derivations dual to the basis `invariantBasis G` of invariant differentials. -/
noncomputable def dualBasis (i : Fin (dim G)) : invariant G :=
  ofConstants G (Pi.single i 1)

variable {G}

lemma kaehlerStalkPairing_dualBasis (i j : Fin (dim G)) :
    Over.kaehlerStalkPairing (dualBasis G i).val (invariantBasis G j) =
      if j = i then 1 else 0 := by
  rw [dualBasis, kaehlerStalkPairing_ofConstants, Pi.single_apply]
  split_ifs <;> simp

/-- Every differential `ξ` of `k(G)` is `∑ᵢ ⟨Dᵢ, ξ⟩ ωᵢ`, for the basis `ωᵢ` of invariant
differentials and its dual basis `Dᵢ` of invariant derivations. -/
lemma sum_kaehlerStalkPairing_dualBasis_smul (ξ : G.hom.KaehlerStalk (genericPoint G.left)) :
    ∑ i, Over.kaehlerStalkPairing (dualBasis G i).val ξ • invariantBasis G i = ξ := by
  have : ∑ i, (Over.kaehlerStalkPairing (dualBasis G i).val).smulRight (invariantBasis G i) =
      LinearMap.id := (invariantBasis G).ext fun j ↦ by
    simp [kaehlerStalkPairing_dualBasis, ite_smul]
  simpa using LinearMap.congr_fun this ξ

/-- **The invariant differentials form a basis of the differentials at every point.** Every
differential `ξ` of `𝒪_{G,x}` is `∑ᵢ ⟨Dᵢ_x, ξ⟩ ωᵢ(x)`, for the basis `ωᵢ` of invariant
differentials and the restrictions `Dᵢ_x` of the dual basis of invariant derivations. -/
theorem sum_kaehlerStalkPairing_restrictStalk_smul_valueAt (x : G.left)
    (ξ : G.hom.KaehlerStalk x) :
    ∑ i, Over.kaehlerStalkPairing (restrictStalk (dualBasis G i).property x) ξ •
      valueAt x (invariantBasisElem G i) = ξ := by
  refine Over.toGenericKaehler_injective G x ?_
  rw [map_sum]
  conv_rhs => rw [← sum_kaehlerStalkPairing_dualBasis_smul (Over.toGenericKaehler G x ξ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Over.toGenericKaehler_apply, LinearMap.map_smulₛₗ, ← Over.toGenericKaehler_apply,
    toGenericKaehler_valueAt]
  exact congr_arg (· • invariantBasis G i)
    (toGenericStalk_kaehlerStalkPairing_restrictStalk (dualBasis G i).property x ξ)

end dualBasis

end InvariantDerivation

end AlgebraicGeometry
