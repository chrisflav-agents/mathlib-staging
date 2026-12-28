/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import MathlibStaging.AlgebraicGeometry.EffectiveDescent.Galois

/-!
# Finite sets of points of smooth group schemes lie in an affine open
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace AlgebraicGeometry.Over

universe u

variable {K : Type u} [Field K] {A : Over (Spec (.of K))} [GrpObj A]

section Translation

/-- Left multiplication by `t : T ⟶ A`, `(a, s) ↦ (t s * a, s)`, is an automorphism of `A ⊗ T`. -/
instance isIso_lift_mul_fst {T : Over (Spec (.of K))} (t : T ⟶ A) :
    IsIso (lift ((snd A T ≫ t) * fst A T) (snd A T)) :=
  ⟨lift ((snd A T ≫ t)⁻¹ * fst A T) (snd A T), by
    apply hom_ext <;> simp [comp_mul, GrpObj.comp_inv, ← _root_.mul_assoc], by
    apply hom_ext <;> simp [comp_mul, ← _root_.mul_assoc]⟩

/-- Right multiplication by `t : T ⟶ A`, `(a, s) ↦ (a * t s, s)`, is an automorphism of `A ⊗ T`.
-/
instance isIso_lift_fst_mul {T : Over (Spec (.of K))} (t : T ⟶ A) :
    IsIso (lift (fst A T * (snd A T ≫ t)) (snd A T)) :=
  ⟨lift (fst A T * (snd A T ≫ t)⁻¹) (snd A T), by
    apply hom_ext <;> simp [comp_mul, GrpObj.comp_inv, _root_.mul_assoc], by
    apply hom_ext <;> simp [comp_mul, _root_.mul_assoc]⟩

variable (A) in
/-- The point `y` of `A`, as the scheme `Spec κ(y)` over `K`. -/
noncomputable abbrev residueFieldOver (y : A.left) : Over (Spec (.of K)) :=
  Over.mk (A.left.fromSpecResidueField y ≫ A.hom)

/-- The point `y` of `A`, as a morphism `Spec κ(y) ⟶ A` over `K`. -/
noncomputable abbrev fromResidueFieldOver (y : A.left) : residueFieldOver A y ⟶ A :=
  Over.homMk (A.left.fromSpecResidueField y)

/-- Right translation by the point `y`: `A ⊗ Spec κ(y) ⟶ A`, `(a, s) ↦ a * y`. -/
noncomputable abbrev mulPoint (y : A.left) : A ⊗ residueFieldOver A y ⟶ A :=
  fst _ _ * (snd _ _ ≫ fromResidueFieldOver y)

variable (U : A.left.Opens)

/-- The points `g` of `A` such that some point `a` over `(g, y)` has `a * y ∉ U`. If `g` is not in
this set, then all translates `g * y'` of points `y'` over `y` lie in `U`
(`AlgebraicGeometry.Over.mem_of_notMem_badTranslates`). -/
noncomputable def badTranslates (y : A.left) : Set A.left :=
  (fst A (residueFieldOver A y)).left '' ((mulPoint y).left ⁻¹' (U : Set A.left)ᶜ)

variable {U}

/-- If `g` is not a bad translate for `y`, then all translates `g * y'` of points `y'` over `y` lie
in `U`. -/
lemma mem_of_notMem_badTranslates {T : Over (Spec (.of K))} (t : T ⟶ A) (x : (A ⊗ T).left)
    (hx : t.left ((snd A T).left x) ∉ badTranslates U ((fst A T).left x)) :
    ((snd A T ≫ t) * fst A T).left x ∈ U := by
  by_contra h
  apply hx
  set y := (fst A T).left x
  let R : Over (Spec (.of K)) := Over.mk ((A ⊗ T).left.fromSpecResidueField x ≫ (A ⊗ T).hom)
  let r : R ⟶ A ⊗ T := Over.homMk ((A ⊗ T).left.fromSpecResidueField x)
  let s : R ⟶ residueFieldOver A y := Over.homMk (Spec.map ((fst A T).left.residueFieldMap x))
    (by simp [R, y])
  have hs : s ≫ fromResidueFieldOver y = r ≫ fst A T := by
    ext1
    simp [s, r, y]
  have hw : lift (r ≫ snd A T ≫ t) s ≫ mulPoint y = r ≫ ((snd A T ≫ t) * fst A T) := by
    rw [comp_mul, comp_mul, lift_fst, lift_snd_assoc, hs]
  let p : R.left := IsLocalRing.closedPoint _
  have hp : r.left p = x := (A ⊗ T).left.fromSpecResidueField_apply x p
  refine ⟨(lift (r ≫ snd A T ≫ t) s).left p, ?_, ?_⟩
  · simp only [Set.mem_preimage, Set.mem_compl_iff, SetLike.mem_coe]
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hw, Over.comp_left, Scheme.Hom.comp_apply, hp]
    exact h
  · rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_fst, Over.comp_left, Over.comp_left,
      Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hp]

variable [LocallyOfFiniteType A.hom]

omit [GrpObj A] in
/-- For a closed point `y`, the projection `A ⊗ Spec κ(y) ⟶ A` is finite. -/
lemma isFinite_fst_residueFieldOver {y : A.left} (hy : IsClosed {y}) :
    IsFinite (fst A (residueFieldOver A y)).left := by
  have := LocallyOfFiniteType.jacobsonSpace A.hom
  have := isClosed_singleton_iff_locallyOfFiniteType.mp hy
  have : IsFinite (A.left.fromSpecResidueField y ≫ A.hom) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  have : IsFinite (residueFieldOver A y).hom := this
  exact inferInstanceAs (IsFinite (pullback.fst _ _))

/-- For a closed point `y`, the bad translates form a closed set: they are the image of a closed
set under the finite projection `A ⊗ Spec κ(y) ⟶ A`. -/
lemma isClosed_badTranslates {y : A.left} (hy : IsClosed {y}) : IsClosed (badTranslates U y) :=
  have := isFinite_fst_residueFieldOver hy
  (fst A (residueFieldOver A y)).left.isClosedMap _
    ((U.isOpen.isClosed_compl).preimage (mulPoint y).left.continuous)

/-- For a closed point `y` and a nonempty open `U` of a geometrically irreducible `A`, the generic
point of `A` is not a bad translate: the only point of `A ⊗ Spec κ(y)` over it is the generic
point, which right translation by `y` fixes. -/
lemma genericPoint_notMem_badTranslates [GeometricallyIrreducible A.hom] [IrreducibleSpace A.left]
    {y : A.left} (hy : IsClosed {y}) (hU : (U : Set A.left).Nonempty) :
    genericPoint A.left ∉ badTranslates U y := by
  rintro ⟨w, hw, hwη⟩
  have := isFinite_fst_residueFieldOver hy
  have : IrreducibleSpace (residueFieldOver A y).left :=
    inferInstanceAs (IrreducibleSpace (Spec (A.left.residueField y)))
  have : IrreducibleSpace (A ⊗ residueFieldOver A y).left :=
    inferInstanceAs (IrreducibleSpace ↥(pullback A.hom (residueFieldOver A y).hom))
  set f := (fst A (residueFieldOver A y)).left
  set ξ := genericPoint (A ⊗ residueFieldOver A y).left
  have hξ : f ξ = genericPoint A.left := by
    have h := (genericPoint_specializes w).map f.continuous
    rw [hwη] at h
    exact (h.antisymm (genericPoint_specializes _)).eq
  have hξw : ξ = w := by
    have := (f.isDiscrete_preimage_singleton (genericPoint A.left)).to_subtype
    have h : (⟨ξ, hξ⟩ : f ⁻¹' {genericPoint A.left}) ⤳ ⟨w, hwη⟩ :=
      subtype_specializes_iff _ _ |>.mpr (genericPoint_specializes w)
    exact congr_arg Subtype.val h.eq
  subst hξw
  let e := lift (mulPoint y) (snd A (residueFieldOver A y))
  have : IsIso e := isIso_lift_fst_mul _
  have hs : closure (e.left '' Set.univ) = Set.univ := by
    rw [Set.image_univ_of_surjective e.left.surjective, closure_univ]
  have he : e.left ξ = ξ :=
    (hs ▸ (genericPoint_spec _).image e.left.continuous : IsGenericPoint _ Set.univ).eq
      (genericPoint_spec _)
  apply hw
  rw [SetLike.mem_coe, ← lift_fst (mulPoint y) (snd A _), Over.comp_left, Scheme.Hom.comp_apply,
    he, hξ]
  exact ((genericPoint_spec A.left).mem_open_set_iff U.isOpen).mpr (by simpa using hU)

end Translation

-- TEMPORARY placeholder, replaced by the density of separable points.
theorem _root_.AlgebraicGeometry.Smooth.exists_fromSpec_isGalois {K : Type u} [Field K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) [Smooth f] {U : X.Opens} (hU : (U : Set X).Nonempty) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L), FiniteDimensional K L ∧ IsGalois K L ∧
      ∃ g : Spec (.of L) ⟶ X, g ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K L)) ∧
        Set.range g ⊆ U := sorry

section AffineOpen

/-- If the preimage of a finite set `s` of points of a `K`-scheme `X` in `X ×[K] L` lies in an
affine open, for a finite Galois extension `L/K`, then `s` lies in an affine open of `X`. -/
lemma _root_.AlgebraicGeometry.exists_isAffineOpen_of_baseChange {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) (L : Type u) [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] {s : Set X} {V : Scheme.Opens
      (pullback f (Spec.map (CommRingCat.ofHom (algebraMap K L))))}
    (hV : IsAffineOpen V)
    (hsV : pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap K L))) ⁻¹' s ⊆ V)
    (hs : (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap K L))) ⁻¹' s).Finite) :
    ∃ U : X.Opens, IsAffineOpen U ∧ s ⊆ U := by
  let ρ := Scheme.SemilinearAction.baseChange (L ≃ₐ[K] L) (L := L) f
  obtain ⟨W, hW, -⟩ := ρ.exists_stableAffineOpens_subset_le hV le_rfl hs fun σ x hx ↦ hsV (by
    simpa [Set.mem_preimage, ← Scheme.Hom.comp_apply, ρ,
      Scheme.SemilinearAction.baseChange_act_fst] using hx)
  let φ := ρ.descentι K W ≫ Scheme.SemilinearAction.descentToBaseChange _ K (L := L) f
  refine ⟨φ.opensRange, isAffineOpen_opensRange φ, fun y hy ↦ ?_⟩
  obtain ⟨x, rfl⟩ := (pullback.fst f
    (Spec.map (CommRingCat.ofHom (algebraMap K L)))).surjective y
  have key : (ρ.restrict W.isStable).toAffineDescent K ≫ φ = W.val.ι ≫ pullback.fst _ _ := by
    rw [← Category.assoc, ← Scheme.SemilinearAction.ι_toDescent, Category.assoc,
      Scheme.SemilinearAction.toDescent_descentToBaseChange]
  refine ⟨(ρ.restrict W.isStable).toAffineDescent K ⟨x, hW hy⟩, ?_⟩
  exact congr($key ⟨x, hW hy⟩)

variable [Smooth A.hom] [GeometricallyIrreducible A.hom]

/-- A finite set of closed points of a smooth, geometrically irreducible group scheme over a field
lies in an affine open. -/
theorem exists_isAffineOpen_subset_of_isClosed {s : Set A.left} (hs : s.Finite)
    (hcl : ∀ y ∈ s, IsClosed {y}) : ∃ U : A.left.Opens, IsAffineOpen U ∧ s ⊆ U := by
  have := GeometricallyIrreducible.irreducibleSpace_of_subsingleton (f := A.hom)
  obtain ⟨U, hU, hUne, -⟩ := exists_isAffineOpen_mem_and_subset
    (x := (η[A]).left (IsLocalRing.closedPoint K)) (U := ⊤) trivial
  -- The good translations: the complement of the bad translates.
  let O : A.left.Opens := ⟨(⋃ y ∈ s, badTranslates U y)ᶜ,
    (hs.isClosed_biUnion fun y hy ↦ isClosed_badTranslates (hcl y hy)).isOpen_compl⟩
  have hO : (O : Set A.left).Nonempty := ⟨genericPoint A.left, by
    simpa [O] using fun y hy ↦ genericPoint_notMem_badTranslates (hcl y hy) ⟨_, hUne⟩⟩
  obtain ⟨L, _, _, _, _, g, hg, hgO⟩ := Smooth.exists_fromSpec_isGalois A.hom hO
  let T : Over (Spec (.of K)) := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L)))
  let t : T ⟶ A := Over.homMk g hg
  let e := lift ((snd A T ≫ t) * fst A T) (snd A T)
  have : IsAffineHom (fst A T).left := isAffineHom.pullback_fst _ _
    (inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap K L)))))
  have : IsFinite T.hom := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : IsIso e := isIso_lift_mul_fst t
  have : IsFinite (fst A T).left := inferInstanceAs (IsFinite (pullback.fst _ _))
  refine exists_isAffineOpen_of_baseChange A.hom L (V := e.left ⁻¹ᵁ (fst A T).left ⁻¹ᵁ U)
    ((hU.preimage _).preimage_of_isIso _) (fun x hx ↦ ?_) ((fst A T).left.finite_preimage hs)
  have h := mem_of_notMem_badTranslates t x fun h ↦ hgO ⟨_, rfl⟩
    (Set.mem_iUnion₂.mpr ⟨_, hx, h⟩)
  rwa [← lift_fst ((snd A T ≫ t) * fst A T) (snd A T), Over.comp_left,
    Scheme.Hom.comp_apply] at h

/-- **Finite sets of points of smooth group schemes lie in an affine open.** A finite set of
points of a smooth, geometrically irreducible group scheme over a field lies in an affine open. -/
theorem exists_isAffineOpen_subset {s : Set A.left} (hs : s.Finite) :
    ∃ U : A.left.Opens, IsAffineOpen U ∧ s ⊆ U := by
  have := LocallyOfFiniteType.jacobsonSpace A.hom
  have (y : A.left) : (closure {y} ∩ closedPoints A.left).Nonempty :=
    nonempty_inter_closedPoints (closure_nonempty_iff.mpr (Set.singleton_nonempty y))
      isClosed_closure.isLocallyClosed
  choose c hc using this
  obtain ⟨U, hU, hcU⟩ := exists_isAffineOpen_subset_of_isClosed (hs.image c)
    (by simpa using fun y _ ↦ (hc y).2)
  exact ⟨U, hU, fun y hy ↦ (specializes_iff_mem_closure.mpr (hc y).1).mem_open U.isOpen
    (hcU ⟨y, hy, rfl⟩)⟩

end AffineOpen

end AlgebraicGeometry.Over
