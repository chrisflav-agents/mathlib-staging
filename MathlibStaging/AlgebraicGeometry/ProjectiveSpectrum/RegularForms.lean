/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import MathlibStaging.AlgebraicGeometry.Group.GeneratedDifferential
public import MathlibStaging.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.RingTheory.Unramified.Field

/-!
# Regular differentials of projective varieties

-/

@[expose] public section

open CategoryTheory HomogeneousLocalization

namespace AlgebraicGeometry

universe u

variable {k : Type u} [Field k] {S : Type u} [CommRing S] [Algebra k S] (𝒜 : ℕ → Submodule k S)
  [GradedAlgebra 𝒜]

/-- The structure morphism `Proj S ⟶ Spec k` of a graded `k`-algebra `S`. -/
noncomputable def Proj.toSpec : Proj 𝒜 ⟶ Spec (.of k) :=
  Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0)))

/-- `Proj S` as a scheme over `k`, for a graded `k`-algebra `S`. -/
noncomputable def Proj.over : Over (Spec (.of k)) :=
  Over.mk (Proj.toSpec 𝒜)

instance [IsIntegral (Proj 𝒜)] : IsIntegral (Proj.over 𝒜).left :=
  ‹IsIntegral (Proj 𝒜)›

namespace Proj

variable {𝒜}

/-- In a domain, the chart `D₊(f)` of a nonzero `f` of positive degree is nonempty. -/
lemma nonempty_basicOpen [IsDomain S] {f : S} {m : ℕ} (f_deg : f ∈ 𝒜 m) (hm : 0 < m)
    (hf0 : f ≠ 0) : Nonempty (basicOpen 𝒜 f) := by
  have := Away.isDomain 𝒜 hf0
  obtain ⟨p⟩ : Nonempty (Spec (.of (Away 𝒜 f))) := inferInstance
  exact ⟨(basicOpenIsoSpec 𝒜 f f_deg hm).inv p⟩

variable [IsIntegral (Proj 𝒜)]

/-- The map from the ring `S_(f)` of sections of `D₊(f)` to the function field of `Proj S`. -/
noncomputable def awayToFunctionField (f : S) [Nonempty (basicOpen 𝒜 f)] :
    Away 𝒜 f →+* (Proj 𝒜).functionField :=
  (awayToSection 𝒜 f ≫ (Proj 𝒜).germToFunctionField (basicOpen 𝒜 f)).hom

lemma awayToFunctionField_injective {f : S} {m : ℕ} (f_deg : f ∈ 𝒜 m) (hm : 0 < m)
    [Nonempty (basicOpen 𝒜 f)] :
    Function.Injective (awayToFunctionField (𝒜 := 𝒜) f) := by
  rw [awayToFunctionField, CommRingCat.hom_comp, RingHom.coe_comp]
  exact (Scheme.germToFunctionField_injective _ _).comp
    ((ConcreteCategory.bijective_of_isIso (basicOpenIsoAway 𝒜 f f_deg hm).hom).1)

lemma exists_awayToFunctionField_eq {f : S} {m : ℕ} (f_deg : f ∈ 𝒜 m) (hm : 0 < m)
    [Nonempty (basicOpen 𝒜 f)] (s : Γ(Proj 𝒜, basicOpen 𝒜 f)) :
    ∃ z, awayToFunctionField f z = (Proj 𝒜).germToFunctionField (basicOpen 𝒜 f) s := by
  obtain ⟨z, rfl⟩ := (ConcreteCategory.bijective_of_isIso (basicOpenIsoAway 𝒜 f f_deg hm).hom).2 s
  exact ⟨z, rfl⟩

lemma awayToFunctionField_awayMap {f g x : S} {m' : ℕ} (g_deg : g ∈ 𝒜 m') (hx : x = f * g)
    [Nonempty (basicOpen 𝒜 f)] [Nonempty (basicOpen 𝒜 x)] (a : Away 𝒜 f) :
    awayToFunctionField x (awayMap 𝒜 g_deg hx a) = awayToFunctionField f a := by
  have := congrArg (fun φ ↦ (φ ≫ (Proj 𝒜).germToFunctionField (basicOpen 𝒜 x)).hom a)
    (awayMap_awayToSection 𝒜 g_deg hx)
  simp only [Category.assoc, TopCat.Presheaf.germ_res] at this
  exact this

/-- The maps from the charts to the function field are `k`-linear. -/
lemma awayToFunctionField_algebraMap {f : S} {m : ℕ} (f_deg : f ∈ 𝒜 m) (hm : 0 < m)
    [Nonempty (basicOpen 𝒜 f)] (c : k) :
    letI := (Proj.toSpec 𝒜).stalkAlgebra (genericPoint (Proj 𝒜))
    awayToFunctionField f (algebraMap k (Away 𝒜 f) c) = algebraMap k (Proj 𝒜).functionField c := by
  let := (Proj.toSpec 𝒜).stalkAlgebra (genericPoint (Proj 𝒜))
  rw [Scheme.Hom.stalkAlgebra_algebraMap]
  have hU : genericPoint (Proj 𝒜) ∈ basicOpen 𝒜 f :=
    ((genericPoint_spec (Proj 𝒜)).mem_open_set_iff (basicOpen 𝒜 f).isOpen).mpr
      (by simpa using ‹Nonempty (basicOpen 𝒜 f)›)
  have key : (Scheme.ΓSpecIso (.of k)).inv ≫ (Proj.toSpec 𝒜).appTop ≫
      (Proj 𝒜).presheaf.germ ⊤ (genericPoint (Proj 𝒜)) trivial =
      CommRingCat.ofHom (algebraMap k (𝒜 0)) ≫ CommRingCat.ofHom (fromZeroRingHom 𝒜 _) ≫
        awayToSection 𝒜 f ≫ (Proj 𝒜).germToFunctionField (basicOpen 𝒜 f) := by
    rw [Proj.toSpec, Scheme.Hom.comp_appTop, Category.assoc,
      ← Scheme.ΓSpecIso_inv_naturality_assoc,
      ← (Proj 𝒜).presheaf.germ_res (homOfLE le_top) _ hU, ← Category.assoc (Scheme.Hom.appTop _),
      toSpecZero_appTop_map 𝒜 f f_deg hm]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [key]
  rfl

end Proj

/-- Integrality is preserved by `k`-algebra maps `A → B` sending a set `s` into a subalgebra `t`. -/
lemma isIntegral_map_adjoin {A B : Type*} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (φ : A →ₐ[k] B) {s : Set A} {t : Subalgebra k B} (hst : ∀ a ∈ s, φ a ∈ t) {x : A}
    (hx : _root_.IsIntegral (Algebra.adjoin k s) x) : _root_.IsIntegral t (φ x) := by
  have hle : Algebra.adjoin k s ≤ t.comap φ := Algebra.adjoin_le fun a ha ↦ hst a ha
  let g : Algebra.adjoin k s →+* t :=
    ((φ.comp (Algebra.adjoin k s).val).codRestrict t fun a ↦ hle a.property).toRingHom
  exact IsIntegral.map_of_comp_eq g φ.toRingHom (by ext; rfl) hx

namespace Proj

variable {𝒜}

/-- If a graded domain, generated by elements `x` of degree `1`, is integral over `k[y]` for
elements `y` of degree `1`, and `Proj` is nonempty, then `y` is nonempty: otherwise every `xᵢ` is
nilpotent. -/
lemma ne_zero_of_isIntegral [IsDomain S] [Nonempty (Proj 𝒜)] {n m : ℕ} {x : Fin n → S}
    (hx : ∀ i, x i ∈ 𝒜 1) (hxtop : Algebra.adjoin k (Set.range x) = ⊤) {y : Fin m → S}
    (hy : ∀ i, y i ∈ 𝒜 1) (hint : Algebra.IsIntegral (Algebra.adjoin k (Set.range y)) S) :
    m ≠ 0 := by
  rintro rfl
  have hx0 (i : Fin n) : x i = 0 := by
    obtain ⟨N, Q, hQ, heq⟩ :=
      GradedAlgebra.exists_aeval_isHomogeneous_eq_zero 𝒜 hy (hx i) (hint.isIntegral (x i))
    have hQ0 (l : ℕ) (hl : l ∈ Finset.range N) : Q l = 0 := by
      have h0 : (Q l).coeff 0 = 0 := by
        refine (hQ l).coeff_eq_zero ?_
        simp only [map_zero, one_mul]
        exact (Nat.sub_pos_of_lt (Finset.mem_range.mp hl)).ne
      ext d
      rw [Subsingleton.elim d 0, h0]
      simp
    rw [Finset.sum_eq_zero fun l hl ↦ by rw [hQ0 l hl, map_zero, zero_mul], add_zero] at heq
    rcases N with _ | N
    · simp at heq
    · exact pow_eq_zero_iff (Nat.succ_ne_zero N) |>.mp heq
  have htop : Algebra.adjoin (𝒜 0) (Set.range x) = ⊤ := by
    have : IsScalarTower k (𝒜 0) S :=
      IsScalarTower.of_algebraMap_eq (R := k) (S := 𝒜 0) (A := S) fun c ↦
        (SetLike.GradeZero.coe_algebraMap 𝒜 c).symm
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ Algebra.adjoin k (Set.range x) := hxtop ▸ Algebra.mem_top
    exact Algebra.adjoin_le (S := (Algebra.adjoin (𝒜 0) (Set.range x)).restrictScalars k)
      Algebra.subset_adjoin hz
  have := iSup_basicOpen_eq_top' 𝒜 x (fun i ↦ ⟨1, hx i⟩) htop
  simp only [hx0, basicOpen_zero, iSup_bot] at this
  obtain ⟨p⟩ := ‹Nonempty (Proj 𝒜)›
  have hp : p ∈ (⊤ : (Proj 𝒜).Opens) := trivial
  rw [← this] at hp
  exact hp

variable [IsIntegral (Proj 𝒜)]

/-- The function field of `Proj S` is finite over `k(u)` if the elements of the chart ring
`S_(f)` map to elements integral over `k[u]`, for `S` generated by elements `x` of degree `1`. -/
lemma finiteDimensional_of_isIntegral {f : S} (hf : f ∈ 𝒜 1) [Nonempty (basicOpen 𝒜 f)] {n : ℕ}
    {x : Fin n → S} (hx : ∀ i, x i ∈ 𝒜 1) (hxtop : Algebra.adjoin k (Set.range x) = ⊤)
    {σ : Type*} (u : σ → (Proj 𝒜).functionField) :
    letI := (Proj.toSpec 𝒜).stalkAlgebra (genericPoint (Proj 𝒜))
    (∀ z, _root_.IsIntegral (Algebra.adjoin k (Set.range u))
      (awayToFunctionField (𝒜 := 𝒜) f z)) →
      FiniteDimensional (IntermediateField.adjoin k (Set.range u)) (Proj 𝒜).functionField := by
  let := (Proj.toSpec 𝒜).stalkAlgebra (genericPoint (Proj 𝒜))
  intro hint₀
  let ψ₀ : Away 𝒜 f →ₐ[k] (Proj 𝒜).functionField :=
    { awayToFunctionField f with commutes' := awayToFunctionField_algebraMap hf one_pos }
  let g (j : Fin n) : (Proj 𝒜).functionField :=
    ψ₀ (Away.mk 𝒜 hf 1 (x j) (Away.mk_mem_one_smul 𝒜 (hx j)))
  have hg (j : Fin n) : _root_.IsIntegral (IntermediateField.adjoin k (Set.range u)) (g j) := by
    open scoped IntermediateField.algebraAdjoinAdjoin in exact (hint₀ _).tower_top
  have : FiniteDimensional (IntermediateField.adjoin k (Set.range u))
      (IntermediateField.adjoin (IntermediateField.adjoin k (Set.range u)) (Set.range g)) :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨j, rfl⟩; exact hg j)
  have hmem (s : Γ(Proj 𝒜, basicOpen 𝒜 f)) :
      algebraMap Γ(Proj 𝒜, basicOpen 𝒜 f) (Proj 𝒜).functionField s ∈
        IntermediateField.adjoin (IntermediateField.adjoin k (Set.range u)) (Set.range g) := by
    obtain ⟨w, hw⟩ := exists_awayToFunctionField_eq hf one_pos s
    have hw' : w ∈ Algebra.adjoin k (Set.range fun j ↦
        Away.mk 𝒜 hf 1 (x j) (Away.mk_mem_one_smul 𝒜 (hx j))) := by
      rw [Away.adjoin_mk_eq_top 𝒜 hf hx hxtop]; trivial
    have h1 : ψ₀ w ∈ Algebra.adjoin k (Set.range g) := by
      rw [Set.range_comp', ← AlgHom.map_adjoin]
      exact Subalgebra.mem_map.mpr ⟨w, hw', rfl⟩
    have h2 : Algebra.adjoin k (Set.range g) ≤
        ((IntermediateField.adjoin (IntermediateField.adjoin k (Set.range u))
          (Set.range g)).restrictScalars k).toSubalgebra :=
      Algebra.adjoin_le fun _ h ↦ IntermediateField.subset_adjoin _ _ h
    exact hw ▸ h2 h1
  have htop :
      IntermediateField.adjoin (IntermediateField.adjoin k (Set.range u)) (Set.range g) = ⊤ := by
    have := functionField_isFractionRing_of_isAffineOpen (Proj 𝒜) (basicOpen 𝒜 f)
      (isAffineOpen_basicOpen 𝒜 f hf one_pos)
    refine eq_top_iff.mpr fun z _ ↦ ?_
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Γ(Proj 𝒜, basicOpen 𝒜 f)) z
    exact div_mem (hmem a) (hmem b)
  rw [htop] at this
  exact Module.Finite.equiv IntermediateField.topEquiv.toLinearEquiv

/-- For `f`, `g` of degree `1` with nonempty charts, `(a / g) (g / f) = a / f` in the function
field of `Proj S`. -/
lemma awayToFunctionField_mk_mul_mk {f g a : S} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) (ha : a ∈ 𝒜 1)
    [Nonempty (basicOpen 𝒜 f)] [Nonempty (basicOpen 𝒜 g)] [Nonempty (basicOpen 𝒜 (f * g))] :
    awayToFunctionField g (Away.mk 𝒜 hg 1 a (Away.mk_mem_one_smul 𝒜 ha)) *
      awayToFunctionField f (Away.mk 𝒜 hf 1 g (Away.mk_mem_one_smul 𝒜 hg)) =
      awayToFunctionField f (Away.mk 𝒜 hf 1 a (Away.mk_mem_one_smul 𝒜 ha)) := by
  rw [← awayToFunctionField_awayMap (x := f * g) hf (mul_comm _ _),
    ← awayToFunctionField_awayMap (x := f * g) hg rfl,
    ← awayToFunctionField_awayMap (x := f * g) hg rfl, ← map_mul]
  congr 1
  simp only [awayMap_mk]
  ext
  simp only [val_mul, Away.val_mk, Localization.mk_mul]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp only [Submonoid.coe_mul, pow_one, OneMemClass.coe_one, one_mul]; ring⟩

/-- **Finiteness of regular differentials of projective varieties.** Let `S` be a graded domain
of finite type over a field `k` of characteristic zero, generated in degree `1`, with `Proj S`
integral. Then the differentials of `Proj S` regular at every point form a finite-dimensional
`k`-vector space. The two charts are `D₊(y₀)` and `D₊(y₁)` for a graded Noether normalization
`k[y₀, …, y_d] ⊆ S`. -/
theorem finiteDimensional_regularForms [CharZero k] [IsDomain S] [Algebra.FiniteType k S]
    (h𝒜 : Algebra.adjoin k (𝒜 1 : Set S) = ⊤) :
    FiniteDimensional k (Over.regularForms (Proj.over 𝒜)) := by
  classical
  obtain ⟨n, x, hx, hxtop⟩ := GradedAlgebra.exists_fin_adjoin_eq_top 𝒜 h𝒜
  obtain ⟨m, y, hy, hind, hint⟩ := GradedAlgebra.exists_algebraicIndependent_isIntegral 𝒜 h𝒜
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 :=
    ⟨m - 1, (Nat.succ_pred_eq_of_ne_zero (ne_zero_of_isIntegral hx hxtop hy hint)).symm⟩
  let K := (Proj 𝒜).functionField
  let : Algebra k K := (Proj.toSpec 𝒜).stalkAlgebra (genericPoint (Proj 𝒜))
  have := nonempty_basicOpen (hy 0) one_pos (hind.ne_zero 0)
  let ψ₀ : Away 𝒜 (y 0) →ₐ[k] K :=
    { awayToFunctionField (y 0) with commutes' := awayToFunctionField_algebraMap (hy 0) one_pos }
  let v₀ (j : Fin (d + 1)) : Away 𝒜 (y 0) :=
    Away.mk 𝒜 (hy 0) 1 (y j) (Away.mk_mem_one_smul 𝒜 (hy j))
  let u (i : Fin d) : K := ψ₀ (v₀ i.succ)
  have hu : AlgebraicIndependent k u :=
    (Away.algebraicIndependent_mk 𝒜 hy hind).map' (f := ψ₀)
      (awayToFunctionField_injective (hy 0) one_pos)
  have hv₀0 : ψ₀ (v₀ 0) = 1 := by
    simp only [v₀]
    rw [Away.mk_self, map_one]
  have hint₀ (z : Away 𝒜 (y 0)) : _root_.IsIntegral (Algebra.adjoin k (Set.range u)) (ψ₀ z) := by
    refine isIntegral_map_adjoin ψ₀ ?_ (Away.isIntegral_of_isIntegral 𝒜 (hy 0) hy hint z)
    rintro _ ⟨j, rfl⟩
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · exact hv₀0 ▸ one_mem _
    · exact Algebra.subset_adjoin ⟨i, rfl⟩
  have hξ₀ : genericPoint (Proj 𝒜) ∈ basicOpen 𝒜 (y 0) :=
    ((genericPoint_spec (Proj 𝒜)).mem_open_set_iff (basicOpen 𝒜 (y 0)).isOpen).mpr
      (by simpa using ‹Nonempty (basicOpen 𝒜 (y 0))›)
  have h₀ (s : Γ(Proj 𝒜, basicOpen 𝒜 (y 0))) : _root_.IsIntegral (Algebra.adjoin k (Set.range u))
      ((Proj 𝒜).presheaf.germ (basicOpen 𝒜 (y 0)) _ hξ₀ s) := by
    obtain ⟨z, hz⟩ := exists_awayToFunctionField_eq (hy 0) one_pos s
    exact hz ▸ hint₀ z
  -- `K` is finite over `k(u)`: it is generated by the integral elements `xⱼ / y₀`
  set F := IntermediateField.adjoin k (Set.range u)
  have hfin : FiniteDimensional F K :=
    finiteDimensional_of_isIntegral (hy 0) hx hxtop u hint₀
  have hsep : Algebra.IsSeparable F K := Algebra.IsSeparable.of_integral _ _
  rcases d with _ | d
  · -- a point: `K` is finite separable over `k`, so `Ω[K⁄k] = 0`
    have hF : F = ⊥ := by
      simp only [F, Set.range_eq_empty, IntermediateField.adjoin_empty]
    have : FiniteDimensional k K := by
      have : FiniteDimensional (⊥ : IntermediateField k K) K := hF ▸ hfin
      exact Module.Finite.trans (⊥ : IntermediateField k K) K
    have : Algebra.IsSeparable k K := Algebra.IsSeparable.of_integral _ _
    have : Algebra.FormallyUnramified k K := Algebra.FormallyUnramified.of_isSeparable k K
    have : Subsingleton Ω[K⁄k] := inferInstance
    have : Subsingleton ((Proj.over 𝒜).hom.KaehlerStalk (genericPoint (Proj.over 𝒜).left)) := this
    infer_instance
  -- the second chart `D₊(y₁)`, with coordinates `chartCoord u i₀`
  set i₀ : Fin (d + 1) := 0
  have := nonempty_basicOpen (hy i₀.succ) one_pos (hind.ne_zero _)
  have := nonempty_basicOpen (SetLike.mul_mem_graded (hy 0) (hy i₀.succ)) (by norm_num)
    (mul_ne_zero (hind.ne_zero 0) (hind.ne_zero i₀.succ))
  let ψ₁ : Away 𝒜 (y i₀.succ) →ₐ[k] K :=
    { awayToFunctionField (y i₀.succ) with
      commutes' := awayToFunctionField_algebraMap (hy i₀.succ) one_pos }
  let w (j : Fin (d + 2)) : Away 𝒜 (y i₀.succ) :=
    Away.mk 𝒜 (hy i₀.succ) 1 (y j) (Away.mk_mem_one_smul 𝒜 (hy j))
  have hψ₁ (j : Fin (d + 2)) : ψ₁ (w j) * u i₀ = ψ₀ (v₀ j) := by
    exact awayToFunctionField_mk_mul_mk (hy 0) (hy i₀.succ) (hy j)
  have hu0 : u i₀ ≠ 0 := hu.ne_zero i₀
  have hw (j : Fin (d + 2)) : ψ₁ (w j) ∈ Algebra.adjoin k (Set.range (chartCoord u i₀)) := by
    have : ψ₁ (w j) = ψ₀ (v₀ j) * (u i₀)⁻¹ := by rw [← hψ₁ j, mul_inv_cancel_right₀ hu0]
    rw [this]
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · rw [hv₀0, one_mul, ← chartCoord_self]
      exact Algebra.subset_adjoin ⟨i₀, rfl⟩
    · exact mul_inv_mem_adjoin_chartCoord i
  have hint₁ (z : Away 𝒜 (y i₀.succ)) :
      _root_.IsIntegral (Algebra.adjoin k (Set.range (chartCoord u i₀))) (ψ₁ z) := by
    refine isIntegral_map_adjoin ψ₁ ?_ (Away.isIntegral_of_isIntegral 𝒜 (hy i₀.succ) hy hint z)
    rintro _ ⟨j, rfl⟩
    exact hw j
  have hξ₁ : genericPoint (Proj 𝒜) ∈ basicOpen 𝒜 (y i₀.succ) :=
    ((genericPoint_spec (Proj 𝒜)).mem_open_set_iff (basicOpen 𝒜 (y i₀.succ)).isOpen).mpr
      (by simpa using ‹Nonempty (basicOpen 𝒜 (y i₀.succ))›)
  have h₁ (s : Γ(Proj 𝒜, basicOpen 𝒜 (y i₀.succ))) :
      _root_.IsIntegral (Algebra.adjoin k (Set.range (chartCoord u i₀)))
        ((Proj 𝒜).presheaf.germ (basicOpen 𝒜 (y i₀.succ)) _ hξ₁ s) := by
    obtain ⟨z, hz⟩ := exists_awayToFunctionField_eq (hy i₀.succ) one_pos s
    exact hz ▸ hint₁ z
  exact Over.finiteDimensional_regularForms_of_charts (Proj.over 𝒜) u i₀
    (isAffineOpen_basicOpen 𝒜 _ (hy 0) one_pos) (isAffineOpen_basicOpen 𝒜 _ (hy i₀.succ) one_pos)
    hξ₀ hξ₁ hu hfin hsep h₀ h₁

end Proj

/-- **Albanese morphisms of projective varieties.** Let `k` be algebraically closed of
characteristic zero and let `X` be geometrically integral of finite type over `k`, isomorphic over
`k` to `Proj S` for a graded domain `S` of finite type over `k` generated in degree `1`. Then `X`
has an Albanese morphism. Smoothness of `X` is not needed. -/
theorem Over.exists_isAlbaneseHom_of_iso_proj (X : Over (Spec (.of k)))
    [GeometricallyIntegral X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsAlgClosed k] [CharZero k] [IsDomain S] [Algebra.FiniteType k S]
    (h𝒜 : Algebra.adjoin k (𝒜 1 : Set S) = ⊤) (e : X ≅ Proj.over 𝒜) :
    ∃ (A : Over (Spec (.of k))) (_ : GrpObj A) (α : X ⟶ A), IsAlbaneseHom α := by
  have : IsIntegral X.left := inferInstance
  have : Nonempty (Proj.over 𝒜).left := ⟨e.hom.left (Classical.arbitrary X.left)⟩
  have : IsIso e.inv.left := ⟨e.hom.left, Over.left_comp_eq_id e.inv_hom_id,
    Over.left_comp_eq_id e.hom_inv_id⟩
  have : IsIntegral (Proj.over 𝒜).left := isIntegral_of_isOpenImmersion e.inv.left
  have : IsIntegral (Proj 𝒜) := this
  have := Proj.finiteDimensional_regularForms h𝒜
  have := Over.finiteDimensional_regularForms_of_iso X e
  exact Over.exists_isAlbaneseHom_of_finiteDimensional_regularForms X

end AlgebraicGeometry
