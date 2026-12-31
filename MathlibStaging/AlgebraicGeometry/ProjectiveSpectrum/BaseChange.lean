/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import MathlibStaging.RingTheory.GradedAlgebra.TensorProduct
public import MathlibStaging.AlgebraicGeometry.ProjectiveSpectrum.Normalization
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-!
# Base change of `Proj`

Let `A` be a graded algebra over a ring `R` and `S` a flat `R`-algebra. Then
`Proj (S ⊗[R] A) ≅ Proj A ×_{Spec R} Spec S`: the square formed by the projection
`Proj (S ⊗[R] A) ⟶ Proj A` (induced by `a ↦ 1 ⊗ a`) and the structure morphisms is a pullback.
On the standard charts this is the isomorphism `S ⊗[R] A_(f) ≅ (S ⊗[R] A)_(1 ⊗ f)`
(`HomogeneousLocalization.Away.baseChangeEquiv`).

Over a field `K`, if `Proj A` is geometrically integral and `A` is a domain generated in degree `1`,
then `L ⊗[K] A` is again a graded domain generated in degree `1` for every field extension `L`, so
projectivity in this sense is stable under base change.

## Main results

* `AlgebraicGeometry.Proj.isPullback_baseChangeMap`: `Proj (S ⊗[R] A)` is the base change of
  `Proj A` along `Spec S ⟶ Spec R`, for `S` flat over `R`.
* `AlgebraicGeometry.Proj.pullbackOverIso`: over a field, `(Proj A)_L ≅ Proj (L ⊗[K] A)` over `L`.
* `AlgebraicGeometry.Proj.isDomain_tensorProduct`: `L ⊗[K] A` is a domain if `Proj A` is
  geometrically integral over `K` and `A` is a domain with a nonzero element of degree `1`.
-/

@[expose] public section

open CategoryTheory Limits HomogeneousLocalization TensorProduct GradedAlgebra

namespace AlgebraicGeometry

universe u

/-- Let `𝒰` be an open cover of `X`, and for every `i` let `V i` be the preimage of `𝒰 i` under
`W ⟶ X`. If the squares `V i ⟶ 𝒰 i ⟶ Z` and `V i ⟶ W ⟶ Y ⟶ Z` are pullbacks, then so is
`W ⟶ X ⟶ Z`, `W ⟶ Y ⟶ Z`. -/
lemma Scheme.isPullback_of_openCover_of_isPullback {W X Y Z : Scheme.{u}} (fWX : W ⟶ X)
    (fWY : W ⟶ Y) (fXZ : X ⟶ Z) (fYZ : Y ⟶ Z) (𝒰 : X.OpenCover) (V : 𝒰.I₀ → Scheme.{u})
    (v : ∀ i, V i ⟶ W) (g : ∀ i, V i ⟶ 𝒰.X i) (h₁ : ∀ i, IsPullback (v i) (g i) fWX (𝒰.f i))
    (h₂ : ∀ i, IsPullback (g i) (v i ≫ fWY) (𝒰.f i ≫ fXZ) fYZ) :
    IsPullback fWX fWY fXZ fYZ :=
  Scheme.isPullback_of_openCover fWX fWY fXZ fYZ 𝒰 fun i ↦
    (h₂ i).of_iso (h₁ i).isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by rw [Iso.refl_hom, Category.comp_id]; exact (h₁ i).isoPullback_hom_snd.symm)
      (by rw [Iso.refl_hom, Category.comp_id]; exact (h₁ i).isoPullback_hom_fst_assoc fWY |>.symm)
      (by simp) (by simp)

namespace Proj

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] (𝒜 : ℕ → Submodule R A)
  [GradedAlgebra 𝒜] (S : Type u) [CommRing S] [Algebra R S]

/-- The projection `Proj (S ⊗[R] A) ⟶ Proj A`, induced by `a ↦ 1 ⊗ a`. -/
noncomputable def baseChangeMap : Proj (baseChangeGrading 𝒜 S) ⟶ Proj 𝒜 :=
  Proj.map (includeRight 𝒜) (GradedAlgebra.irrelevant_le_map_includeRight 𝒜 S)

lemma awayι_toSpec (f : A) {d : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d) :
    awayι 𝒜 f hf hd ≫ toSpec 𝒜 = Spec.map (CommRingCat.ofHom (algebraMap R (Away 𝒜 f))) := by
  rw [Proj.toSpec, awayι_toSpecZero_assoc, ← Spec.map_comp]
  rfl

/-- **Base change of the standard charts.** For `S` flat over `R` and `f` homogeneous, the square
`R ⟶ A_(f)`, `R ⟶ S`, `A_(f) ⟶ (S ⊗[R] A)_(1 ⊗ f)`, `S ⟶ (S ⊗[R] A)_(1 ⊗ f)` is a pushout. -/
lemma isPushout_away [Module.Flat R S] (f : A) {d : ℕ} (hf : f ∈ 𝒜 d) :
    IsPushout (CommRingCat.ofHom (algebraMap R (Away 𝒜 f)))
      (CommRingCat.ofHom (algebraMap R S))
      (CommRingCat.ofHom (Away.map (includeRight (S := S) 𝒜) f))
      (CommRingCat.ofHom
        (algebraMap S (Away (baseChangeGrading 𝒜 S) (includeRight (S := S) 𝒜 f)))) :=
  (CommRingCat.isPushout_tensorProduct R S (Away 𝒜 f)).flip.of_iso (Iso.refl _) (Iso.refl _)
    (Iso.refl _) (Away.baseChangeEquiv 𝒜 S hf).toRingEquiv.toCommRingCatIso
    (by simp) (by simp)
    (CommRingCat.hom_ext <| RingHom.ext fun z ↦
      (Away.baseChangeHom_tmul (𝒜 := 𝒜) S 1 z).trans (by rw [map_one, one_mul]; rfl))
    (CommRingCat.hom_ext <| RingHom.ext fun s ↦
      (Away.baseChangeHom_tmul (𝒜 := 𝒜) S s 1).trans (by rw [map_one, mul_one]; rfl))

/-- **Base change of `Proj`.** For `S` flat over `R`, `Proj (S ⊗[R] A)` is the base change of
`Proj A` along `Spec S ⟶ Spec R`. On the standard chart `D₊(f)`, this is
`S ⊗[R] A_(f) ≅ (S ⊗[R] A)_(1 ⊗ f)` (`AlgebraicGeometry.Proj.isPushout_away`). -/
theorem isPullback_baseChangeMap [Module.Flat R S] :
    IsPullback (baseChangeMap 𝒜 S) (toSpec (baseChangeGrading 𝒜 S)) (toSpec 𝒜)
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  refine Scheme.isPullback_of_openCover_of_isPullback _ _ _ _ (affineOpenCover 𝒜).openCover
    (fun i ↦ Spec (.of (Away (baseChangeGrading 𝒜 S) (includeRight (S := S) 𝒜 i.2))))
    (fun i ↦ awayι (baseChangeGrading 𝒜 S) _ ((includeRight 𝒜).map_mem i.2.property) i.1.pos)
    (fun i ↦ Spec.map (CommRingCat.ofHom (Away.map (includeRight (S := S) 𝒜) i.2)))
    (fun i ↦ ?_) (fun i ↦ ?_)
  · refine (IsOpenImmersion.isPullback _ _ _ _ (awayι_comp_map _ _ i.1.pos _ i.2.property) ?_).flip
    rw [opensRange_awayι, opensRange_awayι]
    exact map_preimage_basicOpen _ _ _
  · have h := isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_away 𝒜 S _ i.2.property)
    rw [← awayι_toSpec _ _ _ i.1.pos, ← awayι_toSpec _ _ i.2.property i.1.pos] at h
    exact h

end Proj

namespace Proj

variable {K A : Type u} [Field K] [CommRing A] [Algebra K A] (𝒜 : ℕ → Submodule K A)
  [GradedAlgebra 𝒜] (L : Type u) [Field L] [Algebra K L]

/-- **Base change of `Proj` over a field.** For a field extension `L` of `K`, the base change of
`Proj A` to `L` is `Proj (L ⊗[K] A)`, as schemes over `L`. -/
noncomputable def pullbackOverIso :
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).obj (Proj.over 𝒜) ≅
      Proj.over (baseChangeGrading 𝒜 L) :=
  Over.isoMk (isPullback_baseChangeMap 𝒜 L).isoPullback.symm
    (isPullback_baseChangeMap 𝒜 L).isoPullback_inv_snd

/-- If `A` is generated in degree `1` and `Proj A` is nonempty, then `A` has a nonzero element of
degree `1`. -/
lemma exists_mem_one_ne_zero [Nonempty (Proj 𝒜)] (h𝒜 : Algebra.adjoin K (𝒜 1 : Set A) = ⊤) :
    ∃ f ∈ 𝒜 1, f ≠ 0 := by
  have : IsScalarTower K (𝒜 0) A :=
    IsScalarTower.of_algebraMap_eq (R := K) (S := 𝒜 0) (A := A) fun c ↦
      (SetLike.GradeZero.coe_algebraMap 𝒜 c).symm
  have htop : Algebra.adjoin (𝒜 0) (Set.range ((↑) : 𝒜 1 → A)) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ Algebra.adjoin K (𝒜 1 : Set A) := h𝒜 ▸ Algebra.mem_top
    rw [← Subtype.range_coe (s := (𝒜 1 : Set A))] at hz
    exact Algebra.adjoin_le
      (S := (Algebra.adjoin (𝒜 0) (Set.range ((↑) : 𝒜 1 → A))).restrictScalars K)
      Algebra.subset_adjoin hz
  obtain ⟨z⟩ := ‹Nonempty (Proj 𝒜)›
  have hz : z ∈ ⨆ i : 𝒜 1, basicOpen 𝒜 i := by
    rw [iSup_basicOpen_eq_top' 𝒜 _ (fun i ↦ ⟨1, i.property⟩) htop]
    trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hz
  refine ⟨i, i.property, fun h ↦ ?_⟩
  rw [h, basicOpen_zero] at hi
  exact hi

variable {𝒜} in
/-- The charts of a geometrically integral `Proj A` are geometrically integral. -/
lemma geometricallyIntegral_away [GeometricallyIntegral (Proj.toSpec 𝒜)] [IsDomain A] {f : A}
    {d : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d) (hf0 : f ≠ 0) :
    GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap K (Away 𝒜 f)))) := by
  have := Away.isDomain 𝒜 hf0
  obtain ⟨x⟩ : Nonempty (Spec (.of (Away 𝒜 f))) := inferInstance
  have : Surjective (awayι 𝒜 f hf hd ≫ Proj.toSpec 𝒜) :=
    ⟨fun y ↦ ⟨x, Subsingleton.elim _ _⟩⟩
  have := GeometricallyIntegral.comp_of_isOpenImmersion (Proj.toSpec 𝒜) (awayι 𝒜 f hf hd)
  rwa [awayι_toSpec] at this

/-- **Base change of a geometrically integral `Proj`.** If `A` is a domain with a nonzero element
of degree `1` and `Proj A` is geometrically integral over `K`, then `L ⊗[K] A` is a domain for
every field extension `L` of `K`. -/
theorem isDomain_tensorProduct [GeometricallyIntegral (Proj.toSpec 𝒜)] [IsDomain A] {f : A}
    (hf : f ∈ 𝒜 1) (hf0 : f ≠ 0) : IsDomain (L ⊗[K] A) := by
  have := geometricallyIntegral_away hf one_pos hf0
  have := GeometricallyIntegral.isDomain_tensorProduct (k := K) (A := Away 𝒜 f) L
  have : IsDomain (L ⊗[K] Away 𝒜 f) :=
    (Algebra.TensorProduct.comm K L (Away 𝒜 f)).toRingEquiv.toMulEquiv.isDomain
  exact HomogeneousLocalization.isDomain_tensorProduct L hf (mem_nonZeroDivisors_of_ne_zero hf0)

omit [GradedAlgebra 𝒜] in
/-- Generation in degree `1` is stable under base change. -/
lemma adjoin_baseChange_eq_top (h𝒜 : Algebra.adjoin K (𝒜 1 : Set A) = ⊤) :
    Algebra.adjoin L ((baseChangeGrading 𝒜 L) 1 : Set (L ⊗[K] A)) = ⊤ := by
  refine top_le_iff.mp ((Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := L) _ h𝒜).ge.trans
    (Algebra.adjoin_mono ?_))
  rintro - ⟨a, ha, rfl⟩
  exact Submodule.tmul_mem_baseChange_of_mem _ ha

end Proj

namespace Proj

variable {K S : Type u} [Field K] [CommRing S] [Algebra K S] {𝒜 : ℕ → Submodule K S}
  [GradedAlgebra 𝒜]

/-- If `S` is generated in degree `1`, its elements of degree `0` are scalars. -/
lemma mem_range_algebraMap_of_mem_zero (h𝒜 : Algebra.adjoin K (𝒜 1 : Set S) = ⊤) {x : S}
    (hx : x ∈ 𝒜 0) : x ∈ Set.range (algebraMap K S) := by
  let φ : S →ₐ[K] S :=
    { GradedRing.projZeroRingHom 𝒜 with
      commutes' r := (GradedRing.projZeroRingHom_apply 𝒜 _).trans
        (DirectSum.decompose_of_mem_same 𝒜 (SetLike.algebraMap_mem_graded 𝒜 r)) }
  have hφ : φ x = x := (GradedRing.projZeroRingHom_apply 𝒜 _).trans
    (DirectSum.decompose_of_mem_same 𝒜 hx)
  have : (⊤ : Subalgebra K S).map φ ≤ ⊥ := by
    rw [← h𝒜, Algebra.map_adjoin, Algebra.adjoin_le_iff]
    rintro - ⟨y, hy, rfl⟩
    rw [show φ y = 0 from (GradedRing.projZeroRingHom_apply 𝒜 y).trans
      (DirectSum.decompose_of_mem_ne 𝒜 hy one_ne_zero)]
    exact zero_mem _
  obtain ⟨r, hr⟩ := Algebra.mem_bot.mp (this ⟨x, trivial, hφ⟩)
  exact ⟨r, hr⟩

/-- `Proj S` is proper over `K` if `S` is of finite type over `K` and generated in degree `1`. -/
lemma isProper_toSpec [Nontrivial S] [Algebra.FiniteType K S]
    (h𝒜 : Algebra.adjoin K (𝒜 1 : Set S) = ⊤) : IsProper (Proj.toSpec 𝒜) := by
  have : IsScalarTower K (𝒜 0) S :=
    IsScalarTower.of_algebraMap_eq (R := K) (S := 𝒜 0) (A := S) fun c ↦
      (SetLike.GradeZero.coe_algebraMap 𝒜 c).symm
  have : Algebra.FiniteType (𝒜 0) S := .of_restrictScalars_finiteType K (𝒜 0) S
  have : Nontrivial (𝒜 0) := ⟨⟨1, 0, fun h ↦ one_ne_zero (congrArg Subtype.val h :)⟩⟩
  have hbij : Function.Bijective (algebraMap K (𝒜 0)) := by
    refine ⟨(algebraMap K (𝒜 0)).injective, fun x ↦ ?_⟩
    obtain ⟨r, hr⟩ := mem_range_algebraMap_of_mem_zero h𝒜 x.property
    exact ⟨r, Subtype.ext ((SetLike.GradeZero.coe_algebraMap 𝒜 r).trans hr)⟩
  have : IsIso (CommRingCat.ofHom (algebraMap K (𝒜 0))) :=
    (RingEquiv.ofBijective _ hbij).toCommRingCatIso.isIso_hom
  rw [Proj.toSpec]
  infer_instance

end Proj

/-- A scheme over a field `K` that is isomorphic over `K` to `Proj S`, for a graded domain `S` of
finite type over `K` generated in degree `1`, is proper over `K`. -/
lemma Over.isProper_of_iso_proj {K S : Type u} [Field K] [CommRing S] [Algebra K S]
    {𝒜 : ℕ → Submodule K S} [GradedAlgebra 𝒜] [Nontrivial S] [Algebra.FiniteType K S]
    {X : Over (Spec (.of K))} (h𝒜 : Algebra.adjoin K (𝒜 1 : Set S) = ⊤) (e : X ≅ Proj.over 𝒜) :
    IsProper X.hom := by
  have : IsProper (Proj.over 𝒜).hom := Proj.isProper_toSpec h𝒜
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  rw [← Over.w e.hom]
  infer_instance

/-- **Projective varieties stay projective under base change.** Let `X` be geometrically integral
over a field `K` and isomorphic to `Proj S` for a graded domain `S` generated in degree `1`. Then
`L ⊗[K] S` is a domain for every field extension `L` of `K` (and `X_L ≅ Proj (L ⊗[K] S)`,
`AlgebraicGeometry.Proj.pullbackOverIso`). -/
lemma Over.isDomain_tensorProduct_of_iso_proj {K S : Type u} [Field K] [CommRing S] [Algebra K S]
    {𝒜 : ℕ → Submodule K S} [GradedAlgebra 𝒜] (X : Over (Spec (.of K)))
    [GeometricallyIntegral X.hom] [IsDomain S] (h𝒜 : Algebra.adjoin K (𝒜 1 : Set S) = ⊤)
    (e : X ≅ Proj.over 𝒜) (L : Type u) [Field L] [Algebra K L] : IsDomain (L ⊗[K] S) := by
  let eL : Proj 𝒜 ≅ X.left := ⟨e.inv.left, e.hom.left, Over.left_comp_eq_id e.inv_hom_id,
    Over.left_comp_eq_id e.hom_inv_id⟩
  have hp : eL.hom ≫ X.hom = Proj.toSpec 𝒜 := Over.w e.inv
  have : IsIso eL.hom := eL.isIso_hom
  have : GeometricallyIntegral (Proj.toSpec 𝒜) :=
    hp ▸ (MorphismProperty.cancel_left_of_respectsIso geometricallyIntegral _ _).mpr ‹_›
  have : IsIntegral (Proj 𝒜) := GeometricallyIntegral.isIntegral_of_subsingleton (Proj.toSpec 𝒜)
  obtain ⟨f, hf, hf0⟩ := Proj.exists_mem_one_ne_zero 𝒜 h𝒜
  exact Proj.isDomain_tensorProduct 𝒜 L hf hf0

end AlgebraicGeometry
