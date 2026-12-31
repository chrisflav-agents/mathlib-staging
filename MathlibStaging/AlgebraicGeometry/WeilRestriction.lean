/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Representability
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import MathlibStaging.RingTheory.WeilRestriction
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-!
# Weil restriction of schemes

Let `L` be a finite free `K`-algebra and `Y` a scheme over `Spec L`. The *Weil restriction*
`R_{L/K}(Y)` represents the functor `T ↦ Hom_L(T_L, Y)` on schemes `T` over `Spec K`, where
`T_L = T ×_{Spec K} Spec L`; equivalently, it is the value at `Y` of a right adjoint of the base
change functor `Over (Spec K) ⥤ Over (Spec L)`.

We construct it when every finite set of points of `Y` lies in an affine open (for example, if
`Y` is a smooth group variety over a field, or quasi-projective over a field). For purely
inseparable `L/K`, a map `T_L ⟶ Y` sends the fibre over a point of `T`, a single point, to a single
point, so it should suffice that every point of `Y` lies in an affine open (always true); this
variant is not formalised here. The construction follows the functor of points:
* `AlgebraicGeometry.WeilRestriction.functor`: the functor `T ↦ Σ (s : T ⟶ Spec K), Hom_L(T_L, Y)`
  on all schemes, a Zariski sheaf (`AlgebraicGeometry.WeilRestriction.isSheaf_functor`);
* for an affine open `U = Spec B` of `Y`, the subfunctor of maps landing in `U` is represented by
  `Spec` of the algebraic Weil restriction of `B` (`Algebra.WeilRestriction`), and it is an open
  subfunctor;
* these open subfunctors cover the functor, so it is representable by
  `AlgebraicGeometry.Scheme.LocalRepresentability`.
-/

@[expose] public section

open CategoryTheory Limits Opposite TensorProduct

namespace AlgebraicGeometry

universe u

/-- Two morphisms to a separated scheme agree if they agree after precomposition with a
scheme-theoretically dominant morphism. -/
lemma ext_of_isSchemeTheoreticallyDominant_of_isSeparated {W X Y Z : Scheme.{u}} {f g : X ⟶ Y}
    (s : Y ⟶ Z) [IsSeparated s] (h : f ≫ s = g ≫ s) (ι : W ⟶ X)
    [IsSchemeTheoreticallyDominant ι] (hU : ι ≫ f = ι ≫ g) : f = g := by
  let X' : Over Z := Over.mk (f ≫ s)
  let Y' : Over Z := Over.mk s
  let f' : X' ⟶ Y' := Over.homMk f
  let g' : X' ⟶ Y' := Over.homMk g
  let ι' : Over.mk (ι ≫ f ≫ s) ⟶ X' := Over.homMk ι
  have : IsSeparated Y'.hom := ‹_›
  let l := equalizer.lift (f := f') (g := g') ι' (by ext1; simpa [ι', f', g'] using hU)
  have hl : l.left ≫ (equalizer.ι f' g').left = ι := by rw [← Over.comp_left, equalizer.lift_ι]; rfl
  have : (equalizer.ι f' g').left.ker = ⊥ :=
    le_bot_iff.mp ((Scheme.Hom.le_ker_comp l.left _).trans (by rw [hl, ι.ker_eq_bot]))
  have := (IsClosedImmersion.isIso_iff_ker_eq_bot (f := (equalizer.ι f' g').left)).mpr this
  rw [← cancel_epi (equalizer.ι f' g').left]
  congrm $(equalizer.condition f' g').left

/-- `Spec` of an injective ring map out of a domain is scheme-theoretically dominant. -/
lemma isSchemeTheoreticallyDominant_specMap_of_injective {R S : CommRingCat.{u}} [IsDomain R]
    (f : R ⟶ S) (hf : Function.Injective f) : IsSchemeTheoreticallyDominant (Spec.map f) := by
  have e : (Spec.map f).appTop = (Scheme.ΓSpecIso R).hom ≫ f ≫ (Scheme.ΓSpecIso S).inv := by
    rw [Scheme.ΓSpecIso_inv_naturality, Iso.hom_inv_id_assoc]
  have : IsDominant (Spec.map f) := isDominant_of_of_appTop_injective (by
    rw [e]
    exact (((Scheme.ΓSpecIso S).commRingCatIsoToRingEquiv.symm.injective.comp hf).comp
      (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.injective :
        Function.Injective ((Scheme.ΓSpecIso S).inv.hom ∘ f.hom ∘ (Scheme.ΓSpecIso R).hom.hom)))
  exact .of_isDominant _

namespace WeilRestriction

variable (K L : Type u) [CommRing K] [CommRing L] [Algebra K L]

/-- The morphism `Spec L ⟶ Spec K`. -/
noncomputable abbrev specMap : Spec (.of L) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K L))

variable {K L} (Y : Over (Spec (.of L)))

variable (K) in
/-- The functor of points of the Weil restriction of `Y`, on all schemes: a point with values in
`T` is a morphism `s : T ⟶ Spec K` with a morphism `T_L ⟶ Y` over `Spec L`. -/
noncomputable def functor : Scheme.{u}ᵒᵖ ⥤ Type u where
  obj T := Σ s : T.unop ⟶ Spec (.of K), (Over.pullback (specMap K L)).obj (Over.mk s) ⟶ Y
  map {T T'} h := TypeCat.ofHom fun x ↦
    ⟨h.unop ≫ x.1, (Over.pullback (specMap K L)).map
      (Over.homMk (U := Over.mk (h.unop ≫ x.1)) (V := Over.mk x.1) h.unop rfl) ≫ x.2⟩
  map_id T := by
    ext ⟨s, g⟩
    · exact Category.id_comp s
    have : ∀ (s' : T.unop ⟶ Spec (.of K)) (e : s' = s) (k : Over.mk s' ⟶ Over.mk s),
        k.left = 𝟙 _ → HEq ((Over.pullback (specMap K L)).map k ≫ g) g := by
      rintro _ rfl k hk
      obtain rfl : k = 𝟙 _ := Over.OverMorphism.ext hk
      simp
    exact this _ (Category.id_comp s) _ rfl
  map_comp {T T' T''} h h' := by
    ext ⟨s, g⟩
    · exact Category.assoc _ _ _
    have : ∀ (s' : T''.unop ⟶ Spec (.of K)) (e : s' = h'.unop ≫ h.unop ≫ s)
        (k : Over.mk s' ⟶ Over.mk s) (k' : Over.mk s' ⟶ Over.mk (h.unop ≫ s)),
        k.left = h'.unop ≫ h.unop → k'.left = h'.unop →
        HEq ((Over.pullback (specMap K L)).map k ≫ g)
          ((Over.pullback (specMap K L)).map k' ≫
            (Over.pullback (specMap K L)).map
              (Over.homMk (U := Over.mk (h.unop ≫ s)) (V := Over.mk s) h.unop rfl) ≫ g) := by
      rintro _ rfl k k' hk hk'
      refine heq_of_eq ?_
      rw [← Functor.map_comp_assoc]
      congr 2
      exact Over.OverMorphism.ext (by simp [hk, hk'])
    exact this _ (Category.assoc _ _ _) _ _ rfl rfl

variable {Y}

lemma functor_map_apply {T T' : Scheme.{u}ᵒᵖ} (h : T ⟶ T') (x : (functor K Y).obj T) :
    (functor K Y).map h x =
      ⟨h.unop ≫ x.1, (Over.pullback (specMap K L)).map
      (Over.homMk (U := Over.mk (h.unop ≫ x.1)) (V := Over.mk x.1) h.unop rfl) ≫ x.2⟩ :=
  rfl

/-- Two points of the functor of the Weil restriction are equal if their structure morphisms
agree and their morphisms to `Y` agree on compatible maps into the two base changes. -/
lemma functor_ext {T : Scheme.{u}} {x y : (functor K Y).obj (op T)} (h₁ : x.1 = y.1)
    (h₂ : (pullback.map x.1 (specMap K L) y.1 (specMap K L) (𝟙 T) (𝟙 _) (𝟙 _) (by simp [h₁])
      (by simp) :
      pullback x.1 (specMap K L) ⟶ pullback y.1 (specMap K L)) ≫ y.2.left = x.2.left) :
    x = y := by
  obtain ⟨s, g⟩ := x
  obtain ⟨s', g'⟩ := y
  obtain rfl : s = s' := h₁
  obtain rfl : g = g' := by
    refine Over.OverMorphism.ext ?_
    rw [← h₂, pullback.map_id, Category.id_comp]
  rfl

lemma functor_ext_iff {T : Scheme.{u}} {x y : (functor K Y).obj (op T)} :
    x = y ↔ ∃ h₁ : x.1 = y.1, (pullback.map x.1 (specMap K L) y.1 (specMap K L) (𝟙 T) (𝟙 _) (𝟙 _)
      (by simp [h₁]) (by simp) :
      pullback x.1 (specMap K L) ⟶ pullback y.1 (specMap K L)) ≫ y.2.left = x.2.left := by
  refine ⟨?_, fun ⟨h₁, h₂⟩ ↦ functor_ext h₁ h₂⟩
  rintro rfl
  exact ⟨rfl, by rw [pullback.map_id, Category.id_comp]⟩

lemma functor_map_snd_left {T T' : Scheme.{u}} (h : T' ⟶ T) (x : (functor K Y).obj (op T)) :
    ((functor K Y).map h.op x).2.left =
      pullback.map (h ≫ x.1) (specMap K L) x.1 (specMap K L) h (𝟙 _) (𝟙 _) (by simp) (by simp) ≫
        x.2.left := by
  simp only [functor_map_apply, Over.comp_left, Over.pullback_map_left, Over.homMk_left]
  congr 1

lemma functor_map_comp_apply {T T' T'' : Scheme.{u}} (f : T'' ⟶ T') (g : T' ⟶ T)
    (x : (functor K Y).obj (op T)) :
    (functor K Y).map (f ≫ g).op x = (functor K Y).map f.op ((functor K Y).map g.op x) := by
  rw [op_comp, Functor.map_comp]
  rfl

lemma range_functor_map_snd_left_subset {T T' : Scheme.{u}} (h : T' ⟶ T)
    (x : (functor K Y).obj (op T)) :
    Set.range ((functor K Y).map h.op x).2.left ⊆ Set.range x.2.left := by
  rw [functor_map_snd_left]
  rintro _ ⟨z, rfl⟩
  exact ⟨_, (Scheme.Hom.comp_apply _ _ z).symm⟩

/-- If two points of the functor of the Weil restriction become equal after pulling back along
`a` and `b`, their morphisms to `Y` agree on compatible maps into the two base changes. -/
lemma comp_snd_eq_of_map_eq {T T' Z W : Scheme.{u}} {x : (functor K Y).obj (op T)}
    {y : (functor K Y).obj (op T')} {a : Z ⟶ T} {b : Z ⟶ T'}
    (h : (functor K Y).map a.op x = (functor K Y).map b.op y) (w : W ⟶ Z)
    (c : W ⟶ pullback x.1 (specMap K L)) (c' : W ⟶ pullback y.1 (specMap K L))
    (hc : c ≫ pullback.fst _ _ = w ≫ a) (hc' : c' ≫ pullback.fst _ _ = w ≫ b)
    (hcc' : c ≫ pullback.snd _ _ = c' ≫ pullback.snd _ _) :
    c ≫ x.2.left = c' ≫ y.2.left := by
  obtain ⟨h₁, h₂⟩ := functor_ext_iff.mp h
  rw [functor_map_snd_left, functor_map_snd_left] at h₂
  let d : W ⟶ pullback (a ≫ x.1) (specMap K L) :=
    pullback.lift w (c ≫ pullback.snd _ _) (by
      rw [Category.assoc, ← pullback.condition, ← reassoc_of% hc])
  have hd : c = d ≫ pullback.map (a ≫ x.1) (specMap K L) x.1 (specMap K L) a (𝟙 _) (𝟙 _)
      (by simp) (by simp) := pullback.hom_ext (by simp [d, hc]) (by simp [d])
  have hd' : c' = d ≫ pullback.map (a ≫ x.1) (specMap K L) (b ≫ y.1) (specMap K L) (𝟙 Z) (𝟙 _)
      (𝟙 _) (by rw [Category.comp_id, Category.id_comp]; exact h₁) (by simp) ≫
        pullback.map (b ≫ y.1) (specMap K L) y.1 (specMap K L) b (𝟙 _) (𝟙 _) (by simp)
          (by simp) := pullback.hom_ext (by simp [d, hc']) (by simp [d, hcc'])
  rw [hd, hd']
  simp only [Category.assoc]
  exact congrArg (d ≫ ·) h₂.symm

/-- Points of the functor of the Weil restriction are determined on an open cover. -/
lemma functor_ext_of_openCover {T : Scheme.{u}} (𝓤 : T.OpenCover) {x y : (functor K Y).obj (op T)}
    (h : ∀ j, (functor K Y).map (𝓤.f j).op x = (functor K Y).map (𝓤.f j).op y) : x = y := by
  have h₁ : x.1 = y.1 := 𝓤.hom_ext _ _ fun j ↦ congrArg Sigma.fst (h j)
  refine functor_ext h₁
    (Scheme.Cover.hom_ext (𝓤.pullback₁ (pullback.fst x.1 (specMap K L))) _ _ fun j ↦ ?_)
  have key (V : Scheme.{u}) (v : V ⟶ pullback x.1 (specMap K L)) (w : V ⟶ 𝓤.X j)
      (hv : v ≫ pullback.fst _ _ = w ≫ 𝓤.f j) :
      v ≫ pullback.map x.1 (specMap K L) y.1 (specMap K L) (𝟙 T) (𝟙 _) (𝟙 _) (by simp [h₁])
        (by simp) ≫ y.2.left = v ≫ x.2.left := by
    rw [← Category.assoc]
    exact (comp_snd_eq_of_map_eq (h j) w v _ hv (by simp [hv]) (by simp)).symm
  exact key _ _ (pullback.snd _ _) pullback.condition

variable (K Y) in
/-- **The functor of points of the Weil restriction is a Zariski sheaf.** -/
theorem isSheaf_functor : Presieve.IsSheaf Scheme.zariskiTopology (functor K Y) := by
  rw [Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange]
  rintro T S hS x hx
  obtain ⟨(𝓤 : Scheme.OpenCover T), rfl⟩ := Scheme.exists_cover_of_mem_pretopology hS
  let xj (j : 𝓤.I₀) := x (𝓤.f j) (.mk j)
  have hcompat {Z : Scheme.{u}} {i j : 𝓤.I₀} (a : Z ⟶ 𝓤.X i) (b : Z ⟶ 𝓤.X j)
      (hab : a ≫ 𝓤.f i = b ≫ 𝓤.f j) :
      (functor K Y).map a.op (xj i) = (functor K Y).map b.op (xj j) :=
    hx a b (.mk i) (.mk j) hab
  -- The structure morphisms glue.
  let s := 𝓤.glueMorphisms (fun j ↦ (xj j).1) fun i j ↦
    congrArg Sigma.fst (hcompat _ _ pullback.condition)
  have hs (j : 𝓤.I₀) : 𝓤.f j ≫ s = (xj j).1 := 𝓤.ι_glueMorphisms _ _ j
  -- The morphisms to `Y` glue on the induced cover of `T_L`.
  let 𝓥 : (pullback s (specMap K L)).OpenCover :=
    { I₀ := 𝓤.I₀
      X j := pullback (pullback.fst s (specMap K L)) (𝓤.f j)
      f j := pullback.fst _ _
      mem₀ := (𝓤.pullback₁ (pullback.fst s (specMap K L))).mem₀ }
  let α (j : 𝓤.I₀) : pullback (pullback.fst s (specMap K L)) (𝓤.f j) ⟶
      pullback (xj j).1 (specMap K L) :=
    pullback.lift (pullback.snd _ _) (pullback.fst _ _ ≫ pullback.snd _ _) (by
      rw [← hs, ← pullback.condition_assoc, Category.assoc, pullback.condition])
  have hα₁ (j : 𝓤.I₀) : α j ≫ pullback.fst _ _ = pullback.snd _ _ := pullback.lift_fst _ _ _
  have hα₂ (j : 𝓤.I₀) : α j ≫ pullback.snd _ _ = pullback.fst _ _ ≫ pullback.snd _ _ :=
    pullback.lift_snd _ _ _
  let g (j : 𝓤.I₀) : 𝓥.X j ⟶ Y.left := α j ≫ (xj j).2.left
  have hg (i j : 𝓤.I₀) : pullback.fst (𝓥.f i) (𝓥.f j) ≫ g i = pullback.snd _ _ ≫ g j := by
    have hab : (pullback.fst (𝓥.f i) (𝓥.f j) ≫ pullback.snd _ _) ≫ 𝓤.f i =
        (pullback.snd (𝓥.f i) (𝓥.f j) ≫ pullback.snd _ _) ≫ 𝓤.f j := by
      simp only [Category.assoc, ← pullback.condition]
      exact pullback.condition_assoc _
    simp only [g, ← Category.assoc]
    refine comp_snd_eq_of_map_eq (hcompat _ _ hab) (𝟙 _) _ _ ?_ ?_ ?_
    · rw [Category.assoc, hα₁, Category.id_comp]
    · rw [Category.assoc, hα₁, Category.id_comp]
    · rw [Category.assoc, hα₂, Category.assoc, hα₂, ← Category.assoc, pullback.condition,
        Category.assoc]
  let ĝ : (Over.pullback (specMap K L)).obj (Over.mk s) ⟶ Y :=
    Over.homMk (𝓥.glueMorphisms g hg) (𝓥.hom_ext _ _ fun j ↦ by
      rw [Scheme.Cover.ι_glueMorphisms_assoc]
      simp only [g, Category.assoc, Over.w, Over.pullback_obj_hom, Over.mk_hom]
      exact (pullback.lift_snd _ _ _).trans (by simp [𝓥]))
  let t : (functor K Y).obj (op T) := ⟨s, ĝ⟩
  have hamalg : x.IsAmalgamation t := by
    rintro _ _ ⟨j⟩
    refine functor_ext (hs j) (Eq.trans ?_ (functor_map_snd_left (𝓤.f j) t).symm)
    let β : pullback (𝓤.f j ≫ s) (specMap K L) ⟶ 𝓥.X j :=
      pullback.lift (pullback.map _ _ _ _ (𝓤.f j) (𝟙 _) (𝟙 _) (by simp) (by simp))
        (pullback.fst _ _) (pullback.lift_fst _ _ _)
    have hβ : pullback.map (𝓤.f j ≫ s) (specMap K L) s (specMap K L) (𝓤.f j) (𝟙 _) (𝟙 _)
        (by simp) (by simp) = β ≫ 𝓥.f j := (pullback.lift_fst _ _ _).symm
    have hβα : β ≫ α j = pullback.map (𝓤.f j ≫ s) (specMap K L) (xj j).1 (specMap K L) (𝟙 _)
        (𝟙 _) (𝟙 _) (by simp [hs]) (by simp) :=
      pullback.hom_ext (by simp [β, hα₁]) (by simp [β, hα₂, 𝓥])
    have : pullback.map (𝓤.f j ≫ s) (specMap K L) s (specMap K L) (𝓤.f j) (𝟙 _) (𝟙 _)
        (by simp) (by simp) ≫ ĝ.left = pullback.map (𝓤.f j ≫ s) (specMap K L) (xj j).1
          (specMap K L) (𝟙 _) (𝟙 _) (𝟙 _) (by simp [hs]) (by simp) ≫ (xj j).2.left := by
      simp only [ĝ, Over.homMk_left]
      rw [hβ, Category.assoc, Scheme.Cover.ι_glueMorphisms, ← reassoc_of% hβα]
    exact this.symm
  exact ⟨_, hamalg, fun t ht ↦ functor_ext_of_openCover 𝓤 fun j ↦
    (ht _ (.mk j)).trans (hamalg _ (.mk j)).symm⟩

section open_

variable [Module.Finite K L]

instance : IsFinite (specMap K L) := by
  rw [IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.mpr inferInstance

/-- The open subset of `T` over which the morphism `T_L ⟶ Y` of a point lands in `U`: the
complement of the image of the closed set of points of `T_L` not mapping to `U` under the finite
projection `T_L ⟶ T`. -/
noncomputable def preimageOpen {T : Scheme.{u}} (x : (functor K Y).obj (op T)) (U : Y.left.Opens) :
    T.Opens where
  carrier := (pullback.fst x.1 (specMap K L) '' {z | x.2.left z ∉ U})ᶜ
  is_open' := ((pullback.fst x.1 (specMap K L)).isClosedMap _
    (by exact (x.2.left ⁻¹ᵁ U).isOpen.isClosed_compl)).isOpen_compl

lemma mem_preimageOpen {T : Scheme.{u}} {x : (functor K Y).obj (op T)} {U : Y.left.Opens}
    {t : T} : t ∈ preimageOpen x U ↔
      ∀ z, pullback.fst x.1 (specMap K L) z = t → x.2.left z ∈ U := by
  refine (Iff.rfl : t ∈ preimageOpen x U ↔
    t ∉ pullback.fst x.1 (specMap K L) '' {z | x.2.left z ∉ U}).trans ?_
  refine ⟨fun h z hz ↦ ?_, fun h ⟨z, hzU, hz⟩ ↦ hzU (h z hz)⟩
  by_contra hzU
  exact h ⟨z, hzU, hz⟩

/-- A pulled back point lands in `U` if and only if the pulling back morphism lands in the
corresponding open subset. -/
lemma range_subset_iff {T T' : Scheme.{u}} (x : (functor K Y).obj (op T)) (U : Y.left.Opens)
    (h : T' ⟶ T) :
    Set.range ((functor K Y).map h.op x).2.left ⊆ U ↔ Set.range h ⊆ preimageOpen x U := by
  rw [functor_map_snd_left]
  have sq : IsPullback (pullback.map (h ≫ x.1) (specMap K L) x.1 (specMap K L) h (𝟙 _) (𝟙 _)
      (by simp) (by simp)) (pullback.fst _ _) (pullback.fst _ _) h :=
    IsPullback.of_right (by simpa using (IsPullback.of_hasPullback (h ≫ x.1) (specMap K L)).flip)
      (by simp) (IsPullback.of_hasPullback x.1 (specMap K L)).flip
  constructor
  · rintro hsub _ ⟨t', rfl⟩
    refine mem_preimageOpen.mpr fun z hz ↦ ?_
    obtain ⟨z', hz', -⟩ := Scheme.exists_preimage_of_isPullback sq z t' hz
    exact hsub ⟨z', (Scheme.Hom.comp_apply _ _ z').trans (congrArg (fun w ↦ x.2.left w) hz')⟩
  · rintro hsub _ ⟨z', rfl⟩
    refine mem_preimageOpen.mp (hsub ⟨pullback.fst (h ≫ x.1) (specMap K L) z', rfl⟩) _ ?_
    exact (Scheme.Hom.comp_apply _ _ z').symm.trans
      ((congrArg (fun f : _ ⟶ T ↦ f z') sq.w).trans (Scheme.Hom.comp_apply _ _ z'))

/-- If every finite set of points of `Y` lies in an affine open, then the open subsets
`preimageOpen x U` for the affine opens `U` cover `T`, since the fibres of `T_L ⟶ T` are
finite. -/
lemma exists_mem_preimageOpen
    (hY : ∀ S : Set Y.left, S.Finite → ∃ U : Y.left.Opens, IsAffineOpen U ∧ S ⊆ U)
    {T : Scheme.{u}} (x : (functor K Y).obj (op T)) (t : T) :
    ∃ U : Y.left.affineOpens, t ∈ preimageOpen x U := by
  obtain ⟨U, hU, hS⟩ := hY _ (((pullback.fst x.1 (specMap K L)).finite_preimage_singleton
    t).image x.2.left)
  exact ⟨⟨U, hU⟩, mem_preimageOpen.mpr fun z hz ↦ hS ⟨z, hz, rfl⟩⟩

end open_

section chart

variable (Y) (U : Y.left.affineOpens)

/-- The sections of `Y` over an affine open `U`, as an `L`-algebra through `Spec Γ(Y, U) ⟶ Y`. -/
def Sections : Type u := Γ(Y.left, U)

noncomputable instance : CommRing (Sections Y U) := inferInstanceAs (CommRing Γ(Y.left, U))

noncomputable instance : Algebra L (Sections Y U) :=
  (Spec.preimage (U.property.fromSpec ≫ Y.hom)).hom.toAlgebra

/-- The chart `Spec Γ(Y, U) ⟶ Y` of an affine open. -/
noncomputable abbrev chartι : Spec (.of (Sections Y U)) ⟶ Y.left := U.property.fromSpec

instance : IsOpenImmersion (chartι Y U) :=
  IsAffineOpen.isOpenImmersion_fromSpec U.property

lemma chartι_hom :
    chartι Y U ≫ Y.hom = Spec.map (CommRingCat.ofHom (algebraMap L (Sections Y U))) :=
  (Spec.map_preimage _).symm

lemma range_chartι : Set.range (chartι Y U) = U := U.property.range_fromSpec

/-- Generators of the `L`-algebra of sections over `U`: a finite set if there is one. -/
noncomputable def generators : Set (Sections Y U) :=
  open scoped Classical in if h : (⊤ : Subalgebra L (Sections Y U)).FG then ↑h.choose else Set.univ

lemma adjoin_generators : Algebra.adjoin L (generators Y U) = ⊤ := by
  classical
  unfold generators
  split_ifs with h
  · exact h.choose_spec
  · exact Algebra.adjoin_univ _ _

lemma finite_generators (h : (⊤ : Subalgebra L (Sections Y U)).FG) :
    (generators Y U).Finite := by
  classical
  unfold generators
  split_ifs
  exact Finset.finite_toSet _

lemma surjective_aeval_generators :
    Function.Surjective
      (MvPolynomial.aeval (R := L) (Subtype.val : generators Y U → Sections Y U)) := by
  rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval, Subtype.range_coe]
  exact adjoin_generators Y U

variable (K) [Module.Free K L] [Module.Finite K L] in
/-- The Weil restriction of the sections of `Y` over an affine open `U`. -/
abbrev ChartRing : Type u :=
  Algebra.WeilRestriction (Module.Free.chooseBasis K L)
    (Subtype.val : generators Y U → Sections Y U)

variable (K) [Module.Free K L] [Module.Finite K L] in
/-- The affine chart `R_{L/K}(U) = Spec W(Γ(Y, U))` of the Weil restriction. -/
noncomputable abbrev chart : Scheme.{u} := Spec (.of (ChartRing K Y U))

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {Y U}

variable (U) in
/-- The morphism `(Spec A)_L ⟶ Y` over `Spec L` given by an `L`-algebra map
`Γ(Y, U) → A ⊗[K] L`. -/
noncomputable def ofAlgHom (A : Type u) [CommRing A] [Algebra K A]
    (χ : Sections Y U →ₐ[L] A ⊗[K] L) :
    (Over.pullback (specMap K L)).obj (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K A)))) ⟶
      Y :=
  Over.homMk ((pullbackSpecIso K A L).hom ≫ Spec.map (CommRingCat.ofHom χ.toRingHom) ≫ chartι Y U)
    (by
      simp only [Over.pullback_obj_hom, Over.mk_hom, Category.assoc, chartι_hom, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap]
      exact pullbackSpecIso_hom_snd K A L)

lemma ofAlgHom_left (A : Type u) [CommRing A] [Algebra K A] (χ : Sections Y U →ₐ[L] A ⊗[K] L) :
    (ofAlgHom U A χ).left =
      (pullbackSpecIso K A L).hom ≫ Spec.map (CommRingCat.ofHom χ.toRingHom) ≫ chartι Y U :=
  rfl

lemma ofAlgHom_injective (A : Type u) [CommRing A] [Algebra K A] :
    Function.Injective (ofAlgHom (K := K) U A) := by
  intro χ χ' h
  have h' := congrArg Over.Hom.left h
  simp only [ofAlgHom_left, Iso.cancel_iso_hom_left, cancel_mono] at h'
  have := Spec.map_injective h'
  exact AlgHom.ext fun b ↦ congrArg (fun f : CommRingCat.of (Sections Y U) ⟶ _ ↦ f.hom b) this

lemma exists_ofAlgHom (A : Type u) [CommRing A] [Algebra K A]
    (g : (Over.pullback (specMap K L)).obj
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K A)))) ⟶ Y)
    (hg : Set.range g.left ⊆ U) : ∃ χ, ofAlgHom U A χ = g := by
  let g' := IsOpenImmersion.lift (chartι Y U) g.left (by rwa [range_chartι])
  let χ₀ := Spec.preimage ((pullbackSpecIso K A L).inv ≫ g')
  have hχ₀ : CommRingCat.ofHom (algebraMap L (Sections Y U)) ≫ χ₀ =
      CommRingCat.ofHom (algebraMap L (A ⊗[K] L)) := by
    refine Spec.map_injective ?_
    rw [Spec.map_comp, Spec.map_preimage, ← chartι_hom, Category.assoc,
      IsOpenImmersion.lift_fac_assoc, Over.w]
    exact pullbackSpecIso_inv_snd K A L
  refine ⟨{ χ₀.hom with commutes' := fun l ↦ congrArg (fun f ↦ f.hom l) hχ₀ },
    Over.OverMorphism.ext ?_⟩
  rw [ofAlgHom_left]
  refine (congrArg (fun f ↦ (pullbackSpecIso K A L).hom ≫ f ≫ chartι Y U)
    (Spec.map_preimage ((pullbackSpecIso K A L).inv ≫ g'))).trans ?_
  simp [g']

/-- Naturality of `pullbackSpecIso` in the first factor. -/
@[reassoc]
lemma pullback_map_pullbackSpecIso_hom {A A' : Type u} [CommRing A] [Algebra K A] [CommRing A']
    [Algebra K A'] (φ : A →ₐ[K] A') :
    pullback.map (Spec.map (CommRingCat.ofHom (algebraMap K A'))) (specMap K L)
        (Spec.map (CommRingCat.ofHom (algebraMap K A))) (specMap K L)
        (Spec.map (CommRingCat.ofHom φ.toRingHom)) (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
          AlgHom.comp_algebraMap]) (by simp) ≫ (pullbackSpecIso K A L).hom =
      (pullbackSpecIso K A' L).hom ≫
        Spec.map (CommRingCat.ofHom (Algebra.WeilRestriction.mapRight A φ).toRingHom) := by
  have : (pullbackSpecIso K A' L).inv ≫
      pullback.map (Spec.map (CommRingCat.ofHom (algebraMap K A'))) (specMap K L)
      (Spec.map (CommRingCat.ofHom (algebraMap K A))) (specMap K L)
      (Spec.map (CommRingCat.ofHom φ.toRingHom)) (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        AlgHom.comp_algebraMap]) (by simp) =
      Spec.map (CommRingCat.ofHom (Algebra.WeilRestriction.mapRight A φ).toRingHom) ≫
        (pullbackSpecIso K A L).inv := by
    refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, pullback.lift_fst, pullbackSpecIso_inv_fst_assoc,
        pullbackSpecIso_inv_fst, ← Spec.map_comp]
      congr 1
    · simp only [Category.assoc, pullback.lift_snd,
        pullbackSpecIso_inv_snd, ← Spec.map_comp, Category.comp_id]
      congr 1
      ext l
      simp
  rw [← cancel_epi (pullbackSpecIso K A' L).inv, reassoc_of% this, Iso.inv_hom_id,
    Iso.inv_hom_id_assoc, Category.comp_id]

/-- Naturality of `ofAlgHom` in the test algebra. -/
lemma functor_map_ofAlgHom {A A' : Type u} [CommRing A] [Algebra K A] [CommRing A']
    [Algebra K A'] (φ : A →ₐ[K] A') (χ : Sections Y U →ₐ[L] A ⊗[K] L) :
    (functor K Y).map (Spec.map (CommRingCat.ofHom φ.toRingHom)).op
        ⟨Spec.map (CommRingCat.ofHom (algebraMap K A)), ofAlgHom U A χ⟩ =
      ⟨Spec.map (CommRingCat.ofHom (algebraMap K A')),
        ofAlgHom U A' ((Algebra.WeilRestriction.mapRight A φ).comp χ)⟩ := by
  have h₁ : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K A)) =
        Spec.map (CommRingCat.ofHom (algebraMap K A')) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap]
  refine functor_ext h₁ (Eq.trans ?_ (functor_map_snd_left _ _).symm)
  rw [ofAlgHom_left, ofAlgHom_left, AlgHom.toRingHom_comp, CommRingCat.ofHom_comp,
    Spec.map_comp]
  simp only [Category.assoc]
  rw [← pullback_map_pullbackSpecIso_hom_assoc]
  refine Eq.trans (Category.assoc _ _ _).symm (congrArg (· ≫ ((pullbackSpecIso K A L).hom ≫
    Spec.map (CommRingCat.ofHom χ.toRingHom) ≫ chartι Y U)) (pullback.hom_ext ?_ ?_))
  · simp only [pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
      Category.comp_id]
    exact (pullback.lift_fst _ _ _).symm
  · simp only [pullback.map, Category.assoc, pullback.lift_snd,
      Category.comp_id]
    exact ((pullback.lift_snd _ _ _).trans (Category.comp_id _)).symm

variable (K U) [Module.Free K L] [Module.Finite K L] in
/-- The universal point of the chart `R_{L/K}(U)`: the counit `R_{L/K}(U)_L ⟶ U ⊆ Y`. -/
noncomputable def chartPoint : (functor K Y).obj (op (chart K Y U)) :=
  ⟨Spec.map (CommRingCat.ofHom (algebraMap K (ChartRing K Y U))),
    ofAlgHom U (ChartRing K Y U) (Algebra.WeilRestriction.homEquiv _ _ _
      (surjective_aeval_generators Y U) (AlgHom.id K _))⟩

variable [Module.Free K L] [Module.Finite K L]

lemma range_chartPoint : Set.range (chartPoint K U).2.left ⊆ U := by
  have : (chartPoint K U).2.left = _ ≫ chartι Y U :=
    (ofAlgHom_left _ _).trans (Category.assoc _ _ _).symm
  rw [this, ← range_chartι Y U]
  rintro _ ⟨z, rfl⟩
  exact ⟨_, (Scheme.Hom.comp_apply _ _ z).symm⟩

lemma functor_map_chartPoint (A : Type u) [CommRing A] [Algebra K A]
    (φ : ChartRing K Y U →ₐ[K] A) :
    (functor K Y).map (Spec.map (CommRingCat.ofHom φ.toRingHom)).op (chartPoint K U) =
      ⟨Spec.map (CommRingCat.ofHom (algebraMap K A)), ofAlgHom U A
        (Algebra.WeilRestriction.homEquiv _ _ _ (surjective_aeval_generators Y U) φ)⟩ := by
  rw [chartPoint, functor_map_ofAlgHom, ← Algebra.WeilRestriction.homEquiv_comp, AlgHom.comp_id]

lemma existsUnique_chart_of_algebra (R : Type u) [CommRing R] [Algebra K R]
    (x : (functor K Y).obj (op (Spec (.of R))))
    (hs : x.1 = Spec.map (CommRingCat.ofHom (algebraMap K R))) (hx : Set.range x.2.left ⊆ U) :
    ∃! t : Spec (.of R) ⟶ chart K Y U, (functor K Y).map t.op (chartPoint K U) = x := by
  obtain ⟨s, g⟩ := x
  obtain rfl : s = _ := hs
  obtain ⟨χ, rfl⟩ := exists_ofAlgHom R g hx
  let e := Algebra.WeilRestriction.homEquiv (Module.Free.chooseBasis K L) Subtype.val R
    (surjective_aeval_generators Y U)
  refine ⟨Spec.map (CommRingCat.ofHom (e.symm χ).toRingHom), ?_, fun t ht ↦ ?_⟩
  · exact (functor_map_chartPoint R _).trans (by rw [Equiv.apply_symm_apply])
  obtain ⟨ρ, rfl⟩ : ∃ ρ, Spec.map ρ = t := ⟨Spec.preimage t, Spec.map_preimage t⟩
  have hρ : CommRingCat.ofHom (algebraMap K (ChartRing K Y U)) ≫ ρ =
      CommRingCat.ofHom (algebraMap K R) :=
    Spec.map_injective ((Spec.map_comp _ _).trans (congrArg Sigma.fst ht))
  let φ : ChartRing K Y U →ₐ[K] R :=
    { ρ.hom with commutes' := fun r ↦ congrArg (fun f ↦ f.hom r) hρ }
  have hφ : ρ = CommRingCat.ofHom φ.toRingHom := rfl
  rw [hφ, functor_map_chartPoint] at ht
  rw [hφ, ← ofAlgHom_injective R (eq_of_heq (Sigma.mk.inj ht).2), Equiv.symm_apply_apply]

/-- **The chart represents the morphisms landing in `U`**, on affine schemes. -/
lemma existsUnique_chart_spec (R : CommRingCat.{u}) (x : (functor K Y).obj (op (Spec R)))
    (hx : Set.range x.2.left ⊆ U) :
    ∃! t : Spec R ⟶ chart K Y U, (functor K Y).map t.op (chartPoint K U) = x :=
  letI : Algebra K R := (Spec.preimage x.1).hom.toAlgebra
  existsUnique_chart_of_algebra R x (Spec.map_preimage x.1).symm hx

/-- Morphisms to the chart are determined by the induced points. -/
lemma chart_hom_ext {T : Scheme.{u}} {t t' : T ⟶ chart K Y U}
    (h : (functor K Y).map t.op (chartPoint K U) = (functor K Y).map t'.op (chartPoint K U)) :
    t = t' := by
  refine T.affineOpenCover.openCover.hom_ext _ _ fun j ↦ ?_
  obtain ⟨t₀, -, ht₀⟩ := existsUnique_chart_spec (U := U) (T.affineOpenCover.X j)
    ((functor K Y).map (T.affineOpenCover.openCover.f j ≫ t).op (chartPoint K U))
    ((range_functor_map_snd_left_subset _ _).trans (range_chartPoint (U := U)))
  have h' : (functor K Y).map (T.affineOpenCover.openCover.f j ≫ t').op (chartPoint K U) =
      (functor K Y).map (T.affineOpenCover.openCover.f j ≫ t).op (chartPoint K U) := by
    rw [functor_map_comp_apply, functor_map_comp_apply, h]
  exact (ht₀ _ rfl).trans (ht₀ _ h').symm

/-- **The chart represents the morphisms landing in `U`.** -/
lemma existsUnique_chart {T : Scheme.{u}} (x : (functor K Y).obj (op T))
    (hx : Set.range x.2.left ⊆ U) :
    ∃! t : T ⟶ chart K Y U, (functor K Y).map t.op (chartPoint K U) = x := by
  let 𝓤 := T.affineOpenCover.openCover
  have (j : 𝓤.I₀) : ∃! t : 𝓤.X j ⟶ chart K Y U,
      (functor K Y).map t.op (chartPoint K U) = (functor K Y).map (𝓤.f j).op x :=
    existsUnique_chart_spec (U := U) (T.affineOpenCover.X j)
      ((functor K Y).map (𝓤.f j).op x) ((range_functor_map_snd_left_subset _ _).trans hx)
  choose t ht _ using this
  let t₀ := 𝓤.glueMorphisms t fun i j ↦ chart_hom_ext (U := U) (by
    rw [functor_map_comp_apply, functor_map_comp_apply, ht, ht, ← functor_map_comp_apply,
      ← functor_map_comp_apply, pullback.condition])
  refine ⟨t₀, functor_ext_of_openCover 𝓤 fun j ↦ ?_, fun t' ht' ↦ 𝓤.hom_ext _ _ fun j ↦ ?_⟩
  · rw [← functor_map_comp_apply, show 𝓤.f j ≫ t₀ = t j from 𝓤.ι_glueMorphisms _ _ j, ht]
  · refine chart_hom_ext (U := U) ?_
    rw [show 𝓤.f j ≫ t₀ = t j from 𝓤.ι_glueMorphisms _ _ j, ht, functor_map_comp_apply, ht']

/-- The morphism of presheaves `yoneda R_{L/K}(U) ⟶ functor` of the chart. -/
noncomputable abbrev chartHom : yoneda.obj (chart K Y U) ⟶ functor K Y :=
  yonedaEquiv.symm (chartPoint K U)

/-- The morphism of a chart into the functor of points is an open immersion of presheaves: the
base change along a point `x` of `T` is the open subscheme `preimageOpen x U` of `T`. -/
lemma isOpenImmersion_chartHom : IsOpenImmersion.presheaf (chartHom (K := K) (U := U)) := by
  refine MorphismProperty.relative.of_exists fun T g ↦ ?_
  let x := yonedaEquiv g
  let V := preimageOpen x U
  obtain ⟨r, hr, -⟩ := existsUnique_chart (U := U) ((functor K Y).map V.ι.op x)
    ((range_subset_iff x U V.ι).mpr (by rw [Scheme.Opens.range_ι]))
  refine ⟨V, yoneda.map r, V.ι, IsPullback.of_forall_isPullback_app fun Z ↦ ?_, inferInstance⟩
  have hg (k : Z.unop ⟶ T) : g.app Z k = (functor K Y).map k.op x :=
    (congrArg (fun φ ↦ φ.app Z k) (Equiv.symm_apply_apply yonedaEquiv g)).symm
  rw [Types.isPullback_iff]
  refine ⟨?_, fun k k' ⟨_, h⟩ ↦ (cancel_mono V.ι).mp h,
    fun (t : Z.unop ⟶ chart K Y U) (k : Z.unop ⟶ T) htk ↦ ?_⟩
  · ext k
    have e : (functor K Y).map (k ≫ r).op (chartPoint K U) = g.app Z (k ≫ V.ι) := by
      rw [hg, functor_map_comp_apply, hr, ← functor_map_comp_apply]
    exact e
  · replace htk : (functor K Y).map t.op (chartPoint K U) = (functor K Y).map k.op x :=
      htk.trans (hg k)
    have hk : Set.range k ⊆ (V : Set T) := by
      rw [← range_subset_iff, ← htk]
      exact (range_functor_map_snd_left_subset _ _).trans (range_chartPoint (U := U))
    refine ⟨IsOpenImmersion.lift V.ι k (by rwa [Scheme.Opens.range_ι]), ?_,
      IsOpenImmersion.lift_fac _ _ _⟩
    refine chart_hom_ext (U := U) ?_
    have e : (functor K Y).map (IsOpenImmersion.lift V.ι k
        (by rwa [Scheme.Opens.range_ι]) ≫ r).op (chartPoint K U) =
          (functor K Y).map t.op (chartPoint K U) := by
      rw [functor_map_comp_apply, hr, ← functor_map_comp_apply, IsOpenImmersion.lift_fac, htk]
    exact e

variable (K Y) in
/-- If every finite set of points of `Y` lies in an affine open, the charts cover the functor of
points of the Weil restriction. -/
lemma isLocallySurjective_sigmaDesc
    (hY : ∀ S : Set Y.left, S.Finite → ∃ U : Y.left.Opens, IsAffineOpen U ∧ S ⊆ U) :
    Presheaf.IsLocallySurjective Scheme.zariskiTopology
      (Sigma.desc fun U : Y.left.affineOpens ↦ chartHom (K := K) (U := U)) where
  imageSieve_mem {T} x := by
    let 𝓥 : T.OpenCover := Scheme.Cover.mkOfCovers Y.left.affineOpens
      (fun U ↦ preimageOpen x U) (fun U ↦ (preimageOpen x U).ι) fun t ↦ by
        obtain ⟨U, hU⟩ := exists_mem_preimageOpen hY x t
        exact ⟨U, ⟨t, hU⟩, rfl⟩
    refine Scheme.mem_grothendieckTopology_iff.mpr ⟨𝓥, Presieve.ofArrows_le_iff.mpr
      fun (U : Y.left.affineOpens) ↦ ?_⟩
    obtain ⟨r, hr, -⟩ := existsUnique_chart (U := U) ((functor K Y).map (preimageOpen x U).ι.op x)
      ((range_subset_iff x U _).mpr (by rw [Scheme.Opens.range_ι]))
    refine ⟨(Sigma.ι (fun U : Y.left.affineOpens ↦ yoneda.obj (chart K Y U)) U).app _ r, ?_⟩
    have e : (Sigma.desc fun U : Y.left.affineOpens ↦ chartHom (K := K) (U := U)).app
        (op (preimageOpen x U).toScheme)
        ((Sigma.ι (fun U : Y.left.affineOpens ↦ yoneda.obj (chart K Y U)) U).app _ r) =
          (chartHom (K := K) (U := U)).app _ r := by
      rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Sigma.ι_comp_desc]
      rfl
    exact e.trans hr

variable (K Y) in
/-- **Representability of the Weil restriction.** Let `L` be a finite free `K`-algebra and `Y` a
scheme over `Spec L` in which every finite set of points lies in an affine open. Then the functor
`T ↦ Σ (s : T ⟶ Spec K), Hom_L(T_L, Y)` on schemes is representable. -/
theorem isRepresentable_functor
    (hY : ∀ S : Set Y.left, S.Finite → ∃ U : Y.left.Opens, IsAffineOpen U ∧ S ⊆ U) :
    (functor K Y).IsRepresentable :=
  have := isLocallySurjective_sigmaDesc K Y hY
  Scheme.LocalRepresentability.isRepresentable
    (F := ⟨functor K Y, (isSheaf_iff_isSheaf_of_type _ _).mpr (isSheaf_functor K Y)⟩)
    (fun U : Y.left.affineOpens ↦ isOpenImmersion_chartHom (U := U))

end chart

section universal

variable {R : Scheme.{u}} (h : (functor K Y).RepresentableBy R)

/-- The point of the functor of points over the identity of the representing scheme. -/
noncomputable abbrev universalPoint : (functor K Y).obj (op R) :=
  h.homEquiv (𝟙 _)

/-- The Weil restriction `R_{L/K}(Y)`, as a scheme over `Spec K`. -/
noncomputable abbrev obj : Over (Spec (.of K)) := Over.mk (universalPoint h).1

/-- The counit `R_{L/K}(Y)_L ⟶ Y`. -/
noncomputable abbrev counit : (Over.pullback (specMap K L)).obj (obj h) ⟶ Y := (universalPoint h).2

lemma functor_map_universalPoint {T : Over (Spec (.of K))} (t : T ⟶ obj h) :
    (functor K Y).map t.left.op (universalPoint h) =
      ⟨T.hom, (Over.pullback (specMap K L)).map t ≫ counit h⟩ := by
  refine functor_ext (Over.w t) (Eq.trans ?_ (functor_map_snd_left _ _).symm)
  simp only [Over.comp_left, Over.pullback_map_left, ← Category.assoc]
  congr 1
  refine pullback.hom_ext ?_ ?_
  · simp only [pullback.map, Category.assoc, pullback.lift_fst, Category.comp_id]
    exact (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _).symm
  · simp only [pullback.map, Category.assoc, pullback.lift_snd, Category.comp_id]
    exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm

/-- **The universal property of the Weil restriction.** Morphisms `T_L ⟶ Y` over `Spec L` are
uniquely of the form `t_L ≫ counit` for a morphism `t : T ⟶ R_{L/K}(Y)` over `Spec K`. -/
lemma existsUnique_comp_counit {T : Over (Spec (.of K))}
    (g : (Over.pullback (specMap K L)).obj T ⟶ Y) :
    ∃! t : T ⟶ obj h, (Over.pullback (specMap K L)).map t ≫ counit h = g := by
  let x : (functor K Y).obj (op T.left) := ⟨T.hom, g⟩
  have he (t : T.left ⟶ R) :
      h.homEquiv t = (functor K Y).map t.op (universalPoint h) := by
    rw [← Category.comp_id t, h.homEquiv_comp, Category.comp_id]
  have ht₀ : h.homEquiv.symm x ≫ (universalPoint h).1 = T.hom := by
    have := congrArg Sigma.fst ((he _).symm.trans (h.homEquiv.apply_symm_apply x))
    exact this
  refine ⟨Over.homMk (h.homEquiv.symm x) ht₀, ?_, fun t ht ↦ Over.OverMorphism.ext ?_⟩
  · have := (functor_map_universalPoint h (Over.homMk (h.homEquiv.symm x) ht₀)).symm.trans
      ((he _).symm.trans (h.homEquiv.apply_symm_apply x))
    exact eq_of_heq (Sigma.mk.inj this).2
  · refine h.homEquiv.injective ((he _).trans ?_)
    refine (functor_map_universalPoint h t).trans ?_
    rw [ht]
    exact (h.homEquiv.apply_symm_apply x).symm

/-- The Weil restriction represents `T ↦ Hom_L(T_L, Y)` on schemes over `Spec K`. -/
noncomputable def representableBy :
    ((Over.pullback (specMap K L)).op ⋙ yoneda.obj Y).RepresentableBy (obj h) where
  homEquiv := Equiv.ofBijective (fun t ↦ (Over.pullback (specMap K L)).map t ≫ counit h)
    ⟨fun t t' htt' ↦ (existsUnique_comp_counit h _).unique htt' rfl,
      fun g ↦ (existsUnique_comp_counit h g).exists⟩
  homEquiv_comp f g := by
    have : (Over.pullback (specMap K L)).map (f ≫ g) ≫ counit h =
        (Over.pullback (specMap K L)).map f ≫ (Over.pullback (specMap K L)).map g ≫ counit h := by
      rw [Functor.map_comp, Category.assoc]
    exact this

end universal

section group

open MonObj

variable {R : Scheme.{u}} (h : (functor K Y).RepresentableBy R) [GrpObj Y]

/-- The Weil restriction represents `T ↦ Hom_L(T_L, Y)` as a presheaf of groups. -/
noncomputable def representableByGrp :
    (((Over.pullback (specMap K L)).op ⋙ yonedaGrpObj Y) ⋙ forget _).RepresentableBy (obj h) where
  homEquiv := (representableBy h).homEquiv
  homEquiv_comp f g := (representableBy h).homEquiv_comp f g

/-- **The Weil restriction of a group scheme is a group scheme.** -/
noncomputable instance grpObj : GrpObj (obj h) :=
  GrpObj.ofRepresentableBy (obj h) ((Over.pullback (specMap K L)).op ⋙ yonedaGrpObj Y)
    (representableByGrp h)

lemma pullback_map_mul_comp_counit {T : Over (Spec (.of K))} (f g : T ⟶ obj h) :
    (Over.pullback (specMap K L)).map (f * g) ≫ counit h =
      ((Over.pullback (specMap K L)).map f ≫ counit h) *
        ((Over.pullback (specMap K L)).map g ≫ counit h) :=
  ((yonedaGrpObjIsoOfRepresentableBy (obj h)
    ((Over.pullback (specMap K L)).op ⋙ yonedaGrpObj Y) (representableByGrp h)).hom.app
    (op T)).hom.map_mul f g

lemma pullback_map_one_comp_counit {T : Over (Spec (.of K))} :
    (Over.pullback (specMap K L)).map (1 : T ⟶ obj h) ≫ counit h = 1 :=
  ((yonedaGrpObjIsoOfRepresentableBy (obj h)
    ((Over.pullback (specMap K L)).op ⋙ yonedaGrpObj Y) (representableByGrp h)).hom.app
    (op T)).hom.map_one

end group

section separated

variable {R : Scheme.{u}} (h : (functor K Y).RepresentableBy R)

instance [Module.Flat K L] : Flat (specMap K L) := by
  rw [Flat.SpecMap_iff]
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

/-- Base change to `L` of a scheme-theoretically dominant morphism `j` is right-cancellable for
morphisms to a separated `Y`. -/
lemma pullback_map_cancel [Module.Flat K L] [IsSeparated Y.hom] {T T' : Over (Spec (.of K))}
    (j : T' ⟶ T) [IsSchemeTheoreticallyDominant j.left] [QuasiCompact j.left]
    {g₁ g₂ : (Over.pullback (specMap K L)).obj T ⟶ Y}
    (hg : (Over.pullback (specMap K L)).map j ≫ g₁ = (Over.pullback (specMap K L)).map j ≫ g₂) :
    g₁ = g₂ := by
  have sq : IsPullback ((Over.pullback (specMap K L)).map j).left (pullback.fst _ _)
      (pullback.fst _ _) j.left :=
    have e₁ : ((Over.pullback (specMap K L)).map j).left ≫ pullback.snd T.hom (specMap K L) =
        pullback.snd T'.hom (specMap K L) := by simp
    IsPullback.of_right (by rw [e₁, Over.w j]; exact (IsPullback.of_hasPullback _ _).flip)
      (by simp) (IsPullback.of_hasPullback T.hom (specMap K L)).flip
  have : IsSchemeTheoreticallyDominant ((Over.pullback (specMap K L)).map j).left :=
    IsSchemeTheoreticallyDominant.of_isPullback sq.flip
  exact Over.OverMorphism.ext (ext_of_isSchemeTheoreticallyDominant_of_isSeparated Y.hom
    (by rw [Over.w, Over.w]) _ (by rw [← Over.comp_left, hg, Over.comp_left]))

/-- **The uniqueness part of the valuative criterion for the Weil restriction** of a separated
scheme. -/
lemma valuativeCriterion_uniqueness [Module.Flat K L] [IsSeparated Y.hom] :
    ValuativeCriterion.Uniqueness (obj h).hom := by
  intro S
  constructor
  rintro ⟨l₁, hl₁, hl₁'⟩ ⟨l₂, hl₂, hl₂'⟩
  let T : Over (Spec (.of K)) := Over.mk S.i₂
  let T' : Over (Spec (.of K)) := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ S.i₂)
  let j : T' ⟶ T := Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap S.R S.K))) rfl
  have : IsSchemeTheoreticallyDominant j.left :=
    isSchemeTheoreticallyDominant_specMap_of_injective _ (IsFractionRing.injective S.R S.K)
  have : QuasiCompact j.left := inferInstanceAs (QuasiCompact (Spec.map _))
  let t₁ : T ⟶ obj h := Over.homMk l₁ hl₁'
  let t₂ : T ⟶ obj h := Over.homMk l₂ hl₂'
  have hj : j ≫ t₁ = j ≫ t₂ := Over.OverMorphism.ext (hl₁.trans hl₂.symm)
  have : t₁ = t₂ := (existsUnique_comp_counit h _).unique rfl (pullback_map_cancel j (by
    rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, hj])).symm
  have := congrArg Over.Hom.left this
  congr

end separated

section glued

variable (K Y) [Module.Free K L] [Module.Finite K L]

/-- The functor of points of the Weil restriction, as a Zariski sheaf. -/
noncomputable abbrev sheaf : Sheaf Scheme.zariskiTopology (Type u) :=
  ⟨functor K Y, (isSheaf_iff_isSheaf_of_type _ _).mpr (isSheaf_functor K Y)⟩

/-- The glue data of the charts of the Weil restriction. -/
noncomputable abbrev chartsGlueData : Scheme.GlueData :=
  Scheme.LocalRepresentability.glueData (F := sheaf K Y) (f := fun U ↦ chartHom (K := K) (U := U))
    fun U ↦ isOpenImmersion_chartHom (U := U)

/-- The Weil restriction, glued from its affine charts. -/
noncomputable abbrev glued : Scheme.{u} := (chartsGlueData K Y).glued

/-- The open immersion of a chart into the Weil restriction. -/
noncomputable abbrev toGlued (U : Y.left.affineOpens) : chart K Y U ⟶ glued K Y :=
  (chartsGlueData K Y).ι U

instance (U : Y.left.affineOpens) : IsOpenImmersion (toGlued K Y U) :=
  inferInstanceAs (IsOpenImmersion (Scheme.LocalRepresentability.toGlued (F := sheaf K Y)
    (f := fun U ↦ chartHom (K := K) (U := U)) (fun U ↦ isOpenImmersion_chartHom (U := U)) U))

variable (hY : ∀ S : Set Y.left, S.Finite → ∃ U : Y.left.Opens, IsAffineOpen U ∧ S ⊆ U)

/-- The glued Weil restriction represents the functor of points. -/
noncomputable def representableByGlued : (functor K Y).RepresentableBy (glued K Y) :=
  have := isLocallySurjective_sigmaDesc K Y hY
  Scheme.LocalRepresentability.representableBy (F := sheaf K Y) _

lemma representableByGlued_homEquiv_toGlued (U : Y.left.affineOpens) :
    (representableByGlued K Y hY).homEquiv (toGlued K Y U) = chartPoint K U := by
  have := isLocallySurjective_sigmaDesc K Y hY
  exact (Scheme.LocalRepresentability.yonedaGluedToSheaf_app_toGlued
    (F := sheaf K Y) (f := fun U ↦ chartHom (K := K) (U := U)) _).trans
      (Equiv.apply_symm_apply _ _)

variable {K Y}

lemma toGlued_comp (U : Y.left.affineOpens) {T : Scheme.{u}} (t : T ⟶ chart K Y U) :
    (representableByGlued K Y hY).homEquiv (t ≫ toGlued K Y U) =
      (functor K Y).map t.op (chartPoint K U) := by
  rw [(representableByGlued K Y hY).homEquiv_comp, representableByGlued_homEquiv_toGlued]

include hY in
/-- Two charts of the Weil restriction of a separated scheme intersect in the chart of the
intersection, which is affine. -/
lemma isAffine_pullback_toGlued [IsSeparated Y.hom] (U V : Y.left.affineOpens) :
    IsAffine (pullback (toGlued K Y U) (toGlued K Y V)) := by
  have : IsSeparated (terminal.from Y.left) := by
    rw [← terminal.comp_from Y.hom]
    infer_instance
  let W : Y.left.affineOpens := ⟨U.val ⊓ V.val, U.property.inf V.property⟩
  let e := representableByGlued K Y hY
  have hW : Set.range (chartPoint K W).2.left ⊆ (W : Y.left.Opens) := range_chartPoint
  have hWU : Set.range (chartPoint K W).2.left ⊆ (U : Y.left.Opens) :=
    hW.trans (fun _ h ↦ h.1)
  have hWV : Set.range (chartPoint K W).2.left ⊆ (V : Y.left.Opens) :=
    hW.trans (fun _ h ↦ h.2)
  obtain ⟨a, ha, -⟩ := existsUnique_chart (U := U) _ hWU
  obtain ⟨b, hb, -⟩ := existsUnique_chart (U := V) _ hWV
  have hab : a ≫ toGlued K Y U = b ≫ toGlued K Y V :=
    e.homEquiv.injective (by rw [toGlued_comp, toGlued_comp, ha, hb])
  obtain ⟨y, hy₀⟩ : ∃ y, y = (functor K Y).map
      (pullback.fst (toGlued K Y U) (toGlued K Y V)).op (chartPoint K U) := ⟨_, rfl⟩
  have hy : y = (functor K Y).map (pullback.snd (toGlued K Y U) (toGlued K Y V)).op
      (chartPoint K V) := by
    rw [hy₀, ← toGlued_comp hY, ← toGlued_comp hY, pullback.condition]
  have hyW : Set.range y.2.left ⊆ (W : Y.left.Opens) := fun z hz ↦
    ⟨(hy₀ ▸ ((range_functor_map_snd_left_subset _ _).trans range_chartPoint)) hz,
      (hy ▸ ((range_functor_map_snd_left_subset _ _).trans range_chartPoint)) hz⟩
  obtain ⟨c, hc, -⟩ := existsUnique_chart (U := W) y hyW
  have h₁ : pullback.lift a b hab ≫ c = 𝟙 _ := chart_hom_ext (U := W) (by
    rw [functor_map_comp_apply, hc, hy₀, ← functor_map_comp_apply, pullback.lift_fst, ha, op_id,
      CategoryTheory.Functor.map_id]
    rfl)
  have h₂ : c ≫ pullback.lift a b hab = 𝟙 _ := by
    refine pullback.hom_ext (chart_hom_ext (U := U) ?_) (chart_hom_ext (U := V) ?_)
    · rw [Category.assoc, pullback.lift_fst, functor_map_comp_apply, ha, hc, Category.id_comp,
        hy₀]
    · rw [Category.assoc, pullback.lift_snd, functor_map_comp_apply, hb, hc, Category.id_comp,
        hy]
  have : IsIso c := ⟨⟨_, h₂, h₁⟩⟩
  exact .of_isIso c

include hY in
lemma quasiSeparatedSpace_glued [IsSeparated Y.hom] : QuasiSeparatedSpace (glued K Y) := by
  refine Scheme.quasiSeparatedSpace_of_isOpenCover
    (fun U : Y.left.affineOpens ↦ (toGlued K Y U).opensRange) ?_
    (fun U ↦ isAffineOpen_opensRange _) fun U V ↦ ?_
  · refine TopologicalSpace.IsOpenCover.mk (eq_top_iff.mpr fun x _ ↦ ?_)
    obtain ⟨U, y, rfl⟩ := (chartsGlueData K Y).ι_jointly_surjective x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨U, y, rfl⟩
  · have := isAffine_pullback_toGlued (K := K) hY U V
    have h := IsOpenImmersion.range_pullback_to_base_of_left (toGlued K Y U) (toGlued K Y V)
    simp only [Scheme.Hom.coe_opensRange]
    rw [← h]
    exact isCompact_range (Scheme.Hom.continuous _)

lemma toGlued_comp_hom (U : Y.left.affineOpens) :
    toGlued K Y U ≫ (obj (representableByGlued K Y hY)).hom =
      Spec.map (CommRingCat.ofHom (algebraMap K (ChartRing K Y U))) := by
  have := congrArg Sigma.fst ((representableByGlued K Y hY).homEquiv_comp (toGlued K Y U) (𝟙 _))
  rw [Category.comp_id, representableByGlued_homEquiv_toGlued] at this
  exact this.symm

/-- **The Weil restriction of a separated scheme is separated.** -/
theorem isSeparated_obj [IsSeparated Y.hom] :
    IsSeparated (obj (representableByGlued K Y hY)).hom :=
  have := quasiSeparatedSpace_glued (K := K) hY
  have : QuasiSeparated (obj (representableByGlued K Y hY)).hom :=
    (quasiSeparated_iff_quasiSeparatedSpace _).mpr this
  IsSeparated.of_valuativeCriterion _ (valuativeCriterion_uniqueness _)

/-- **The Weil restriction of a scheme locally of finite type is locally of finite type.** -/
theorem locallyOfFiniteType_obj [LocallyOfFiniteType Y.hom] :
    LocallyOfFiniteType (obj (representableByGlued K Y hY)).hom := by
  refine IsZariskiLocalAtSource.of_openCover (P := locallyOfFiniteType)
    (chartsGlueData K Y).openCover
    fun (U : Y.left.affineOpens) ↦ ?_
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap L (Sections Y U)))) := by
    rw [← chartι_hom]
    infer_instance
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at this
  have : Algebra.FiniteType L (Sections Y U) := RingHom.finiteType_algebraMap.mp this
  have := (finite_generators Y U Algebra.FiniteType.out).to_subtype
  have : Algebra.FiniteType K (ChartRing K Y U) := Algebra.WeilRestriction.finiteType
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K (ChartRing K Y U)))) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr this)
  rw [← toGlued_comp_hom hY U] at this
  exact this

end glued

section compact

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

/-- `Spec` of a purely inseparable field extension is universally injective. -/
lemma universallyInjective_specMap [IsPurelyInseparable K L] :
    UniversallyInjective (specMap K L) := by
  refine ((tfae_universallyInjective (specMap K L)).out 1 2).mpr fun Ω [Field Ω] g₁ g₂ h ↦ ?_
  obtain ⟨φ₁, rfl⟩ : ∃ φ, Spec.map φ = g₁ := ⟨_, Spec.map_preimage g₁⟩
  obtain ⟨φ₂, rfl⟩ : ∃ φ, Spec.map φ = g₂ := ⟨_, Spec.map_preimage g₂⟩
  have : CommRingCat.ofHom (algebraMap K L) ≫ φ₁ = CommRingCat.ofHom (algebraMap K L) ≫ φ₂ :=
    Spec.map_injective (by rw [Spec.map_comp, Spec.map_comp]; exact h)
  have := IsPurelyInseparable.injective_comp_algebraMap K L Ω (a₁ := φ₁.hom) (a₂ := φ₂.hom)
    (congrArg CommRingCat.Hom.hom this)
  rw [show φ₁ = φ₂ from CommRingCat.hom_ext this]

instance : Surjective (specMap K L) :=
  ⟨fun _ ↦ ⟨Nonempty.some inferInstance, Subsingleton.elim _ _⟩⟩

variable {Y : Over (Spec (.of L))} [Module.Finite K L]
  (hY : ∀ S : Set Y.left, S.Finite → ∃ U : Y.left.Opens, IsAffineOpen U ∧ S ⊆ U)

include hY in
/-- **The Weil restriction along a purely inseparable extension of a quasi-compact scheme is
quasi-compact**: the fibres of `T_L ⟶ T` are single points, so finitely many charts suffice. -/
lemma compactSpace_glued [IsPurelyInseparable K L] [CompactSpace Y.left] :
    CompactSpace (glued K Y) := by
  have := universallyInjective_specMap (K := K) (L := L)
  let e := representableByGlued K Y hY
  let u := universalPoint e
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
    (fun U : Y.left.affineOpens ↦ (U : Set Y.left)) (fun U ↦ U.val.isOpen)
    (fun y _ ↦ by
      obtain ⟨_, ⟨U, hU, rfl⟩, hy, -⟩ :=
        Y.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
      exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hy⟩)
  have hsub (U : Y.left.affineOpens) :
      (preimageOpen u U : Set (glued K Y)) ⊆ Set.range (toGlued K Y U) := by
    rintro r hr
    obtain ⟨t, ht, -⟩ := existsUnique_chart (U := U) ((functor K Y).map (preimageOpen u U).ι.op u)
      ((range_subset_iff u U _).mpr (by rw [Scheme.Opens.range_ι]))
    have : t ≫ toGlued K Y U = (preimageOpen u U).ι := e.homEquiv.injective (by
      rw [toGlued_comp hY, ht, ← Category.comp_id (preimageOpen u U).ι, e.homEquiv_comp,
        Category.comp_id])
    exact ⟨t ⟨r, hr⟩, (Scheme.Hom.comp_apply t (toGlued K Y U) ⟨r, hr⟩).symm.trans
      (by rw [this]; rfl)⟩
  refine ⟨?_⟩
  have hcover : (Set.univ : Set (glued K Y)) ⊆ ⋃ U ∈ S, Set.range (toGlued K Y U) := by
    intro r _
    have : UniversallyInjective (pullback.fst u.1 (specMap K L)) :=
      MorphismProperty.of_isPullback (P := @UniversallyInjective)
        (IsPullback.of_hasPullback _ _).flip
        inferInstance
    have : Surjective (pullback.fst u.1 (specMap K L)) :=
      MorphismProperty.of_isPullback (P := @Surjective)
        (IsPullback.of_hasPullback _ _).flip
        inferInstance
    obtain ⟨z, hz⟩ := (pullback.fst u.1 (specMap K L)).surjective r
    obtain ⟨U, hUS, hU⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ (u.2.left z)))
    refine Set.mem_iUnion₂.mpr ⟨U, hUS, hsub U (mem_preimageOpen.mpr fun z' hz' ↦ ?_)⟩
    rwa [(pullback.fst u.1 (specMap K L)).injective (hz'.trans hz.symm)]
  exact (S.finite_toSet.isCompact_biUnion fun U _ ↦
    isCompact_range (toGlued K Y U).continuous).of_isClosed_subset isClosed_univ hcover

include hY in
/-- **The Weil restriction along a purely inseparable extension of a quasi-compact scheme is
quasi-compact.** -/
theorem quasiCompact_obj [IsPurelyInseparable K L] [CompactSpace Y.left] :
    QuasiCompact (obj (representableByGlued K Y hY)).hom :=
  have := compactSpace_glued (K := K) hY
  (quasiCompact_iff_compactSpace _).mpr this

end compact

end WeilRestriction

end AlgebraicGeometry
