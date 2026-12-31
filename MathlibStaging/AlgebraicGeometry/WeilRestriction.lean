/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Representability
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import MathlibStaging.RingTheory.WeilRestriction

/-!
# Weil restriction of schemes

Let `L` be a finite free `K`-algebra and `Y` a scheme over `Spec L`. The *Weil restriction*
`R_{L/K}(Y)` represents the functor `T ↦ Hom_L(T_L, Y)` on schemes `T` over `Spec K`, where
`T_L = T ×_{Spec K} Spec L`; equivalently, it is the value at `Y` of a right adjoint of the base
change functor `Over (Spec K) ⥤ Over (Spec L)`.

We construct it when every finite set of points of `Y` lies in an affine open (for example, if
`Y` is a smooth group variety over a field, or if `L/K` is purely inseparable and every point of
`Y` lies in an affine open, which always holds). The construction follows the functor of points:
* `AlgebraicGeometry.WeilRestriction.functor`: the functor `T ↦ Σ (s : T ⟶ Spec K), Hom_L(T_L, Y)`
  on all schemes, a Zariski sheaf (`AlgebraicGeometry.WeilRestriction.isSheaf_functor`);
* for an affine open `U = Spec B` of `Y`, the subfunctor of maps landing in `U` is represented by
  `Spec` of the algebraic Weil restriction of `B` (`Algebra.WeilRestriction`), and it is an open
  subfunctor;
* these open subfunctors cover the functor, so it is representable by
  `AlgebraicGeometry.Scheme.LocalRepresentability`.
-/

@[expose] public section

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry

universe u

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

end WeilRestriction

end AlgebraicGeometry
