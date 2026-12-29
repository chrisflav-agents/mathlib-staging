/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.Group.AffineOpen
public import MathlibStaging.AlgebraicGeometry.Group.Torsor

/-!
# Twisting group schemes by Galois cocycles

Let `L/K` be a finite Galois extension with Galois group `G` (`IsGaloisGroup G K L`) and `A` a
group scheme over `K`. The group `G` acts on the `L`-points `Spec L ⟶ A` of `A` through `Spec L`
(`AlgebraicGeometry.Over.galoisAct`). For a cocycle `c : G → A(L)`,
`c (g * h) = c g * g • c h` (`AlgebraicGeometry.Over.IsGaloisCocycle`), the morphisms
`(a, s) ↦ (a * c g s, g s)` of `A_L = A ⊗ Spec L` (`AlgebraicGeometry.Over.twistHom`) form a
semilinear action of `G` (`AlgebraicGeometry.Over.twistAction`); the cocycle identity is the
cocycle condition of the action. If `A` is smooth and geometrically irreducible, this action has
a stable affine cover (`AlgebraicGeometry.Over.hasStableAffineCover`), so it descends to a
`K`-scheme `AlgebraicGeometry.Over.twist hc`, the *twist* of `A` by `c`.

Left multiplication on `A_L` commutes with the twisted action, so it descends to an action of `A`
on the twist, and the twist is a torsor under `A` with an `L`-point. This is the classical
construction of the torsor attached to a class in `H¹(G, A(L))`.

## Main definitions and results

* `AlgebraicGeometry.Over.galoisDesc`: descent of morphisms along `Y ⊗ Spec L ⟶ Y`: a morphism
  `Y ⊗ Spec L ⟶ Z` invariant under the action of `G` on `Spec L` factors through the projection.
* `AlgebraicGeometry.Over.twistAction`: the twisted semilinear action on `A ⊗ Spec L`.
* `AlgebraicGeometry.Over.twist`: its descent, a scheme over `K`, with the invariant morphism
  `AlgebraicGeometry.Over.twistπ : A ⊗ Spec L ⟶ twist hc`.
* `AlgebraicGeometry.Over.twistCoord`: a point `p : Z ⟶ twist hc` lifts uniquely to a point of
  `A_L` over `Z ⊗ Spec L`, and its coordinate `Z ⊗ Spec L ⟶ A` changes by `c` under `G`
  (`AlgebraicGeometry.Over.whiskerLeft_galoisAct_twistCoord`).
* `AlgebraicGeometry.Over.twist.instModObj`, `AlgebraicGeometry.Over.twist.isTorsor`: `A` acts on
  the twist, and the twist is a torsor under `A`.
* `AlgebraicGeometry.Over.twistPoint`: the twist has an `L`-point, and
  `AlgebraicGeometry.Over.twistPullbackIso`: its base change to `L` is `A_L`.
* `AlgebraicGeometry.Over.twistLift`: an equivariant morphism `Y ⊗ Spec L ⟶ A ⊗ Spec L` (for the
  action on `Spec L` and the twisted action) descends to a morphism `Y ⟶ twist hc`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace AlgebraicGeometry.Over

universe u

section Galois

variable (K L : Type u) [Field K] [Field L] [Algebra K L]

/-- `Spec L` as a scheme over `Spec K`. -/
noncomputable abbrev specOver : Over (Spec (.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L)))

instance : Nonempty (specOver K L).left :=
  inferInstanceAs (Nonempty (Spec (.of L)))

instance : QuasiCompact (specOver K L).hom :=
  inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap K L))))

variable {K L} {G : Type u} [Group G] [MulSemiringAction G L] [SMulCommClass G K L]

variable (K) in
/-- The automorphism `Spec g` of `Spec L` over `Spec K`, for `g : G`. -/
noncomputable def galoisAct (g : G) : specOver K L ⟶ specOver K L :=
  Over.homMk ((Scheme.SemilinearAction.spec G L).act g) (by
    simp only [specOver, Over.mk_hom, Scheme.SemilinearAction.spec_act, ← Spec.map_comp]
    congr 2
    ext x
    exact smul_algebraMap (A := L) g x)

@[simp]
lemma galoisAct_left (g : G) :
    (galoisAct K g).left = Spec.map (CommRingCat.ofHom (MulSemiringAction.toRingHom G L g)) :=
  rfl

lemma galoisAct_one : galoisAct K (1 : G) = 𝟙 (specOver K L) :=
  Over.OverMorphism.ext ((Scheme.SemilinearAction.spec G L).act_one)

lemma galoisAct_mul (g h : G) :
    galoisAct K (L := L) (g * h) = galoisAct K g ≫ galoisAct K h :=
  Over.OverMorphism.ext ((Scheme.SemilinearAction.spec G L).act_mul g h)

end Galois

/-! ### Descent of morphisms along `Y ⊗ Spec L ⟶ Y` -/

section Descent

variable {K L : Type u} [Field K] [Field L] [Algebra K L] {G : Type u} [Group G]
  [MulSemiringAction G L] [IsGaloisGroup G K L] [Finite G]

omit [Finite G] in
lemma whiskerLeft_galoisAct_left (Y : Over (Spec (.of K))) (g : G) :
    (Y ◁ galoisAct K (L := L) g).left =
      (Scheme.SemilinearAction.baseChange G (L := L) Y.hom).act g := by
  apply pullback.hom_ext
  · exact (Over.whiskerLeft_left_fst _).trans (by simp)
  · exact (Over.whiskerLeft_left_snd _).trans (by simp)

lemma comp_eq_of_comp_fst_eq {Y Z : Over (Spec (.of K))} (h : Y ⊗ specOver K L ⟶ Z)
    (hh : ∀ g : G, (Y ◁ galoisAct K (L := L) g) ≫ h = h) {W : Scheme.{u}}
    {a b : W ⟶ (Y ⊗ specOver K L).left}
    (hab : a ≫ (fst Y (specOver K L)).left = b ≫ (fst Y (specOver K L)).left) :
    a ≫ h.left = b ≫ h.left := by
  let ρ := Scheme.SemilinearAction.baseChange G (L := L) Y.hom
  refine ρ.comp_eq_of_comp_toDescent_eq K h.left (fun g ↦ ?_) ?_
  · rw [← whiskerLeft_galoisAct_left, ← Over.comp_left, hh]
  rw [← cancel_mono (Scheme.SemilinearAction.descentToBaseChange G K (L := L) Y.hom),
    Category.assoc, Category.assoc, Scheme.SemilinearAction.toDescent_descentToBaseChange]
  exact hab

instance (Y : Over (Spec (.of K))) : EffectiveEpi (fst Y (specOver K L)).left :=
  inferInstanceAs (EffectiveEpi (pullback.fst Y.hom (specOver K L).hom))

variable (G) in
/-- **Galois descent of morphisms along `Y ⊗ Spec L ⟶ Y`.** A morphism `h : Y ⊗ Spec L ⟶ Z`
invariant under the action of `G` on `Spec L` factors through the projection
(`AlgebraicGeometry.Over.fst_galoisDesc`). -/
noncomputable def galoisDesc {Y Z : Over (Spec (.of K))} (h : Y ⊗ specOver K L ⟶ Z)
    (hh : ∀ g : G, (Y ◁ galoisAct K (L := L) g) ≫ h = h) : Y ⟶ Z :=
  Over.homMk (EffectiveEpi.desc (fst Y (specOver K L)).left h.left
      fun {_} _ _ hab ↦ comp_eq_of_comp_fst_eq (G := G) h hh hab) <| by
    rw [← cancel_epi (fst Y (specOver K L)).left, EffectiveEpi.fac_assoc, Over.w h,
      ← Over.w (fst Y (specOver K L))]

@[reassoc (attr := simp)]
lemma fst_galoisDesc {Y Z : Over (Spec (.of K))} (h : Y ⊗ specOver K L ⟶ Z)
    (hh : ∀ g : G, (Y ◁ galoisAct K (L := L) g) ≫ h = h) :
    fst Y (specOver K L) ≫ galoisDesc G h hh = h :=
  Over.OverMorphism.ext (EffectiveEpi.fac (fst Y (specOver K L)).left h.left
    fun {_} _ _ hab ↦ comp_eq_of_comp_fst_eq (G := G) h hh hab)

end Descent

/-! ### Cocycles and the twisted action -/

variable {K L : Type u} [Field K] [Field L] [Algebra K L] {G : Type u} [Group G]
  [MulSemiringAction G L] [SMulCommClass G K L] {A : Over (Spec (.of K))} [GrpObj A]

/-- A *cocycle* of `G` in the `L`-points of `A`: `c (g * h) = c g * g • c h`, where `G` acts on
the `L`-points `Spec L ⟶ A` through `Spec L` (`AlgebraicGeometry.Over.galoisAct`). For
commutative `A`, written additively, this is `c (g * h) = c g + g • c h`. -/
def IsGaloisCocycle (c : G → (specOver K L ⟶ A)) : Prop :=
  ∀ g h, c (g * h) = c g * (galoisAct K g ≫ c h)

variable {c : G → (specOver K L ⟶ A)}

lemma IsGaloisCocycle.map_one (hc : IsGaloisCocycle c) : c 1 = 1 := by
  have h := hc 1 1
  rwa [_root_.one_mul, galoisAct_one, Category.id_comp, left_eq_mul] at h

variable (c) in
/-- The twisted automorphism `(a, s) ↦ (a * c g s, g s)` of `A ⊗ Spec L`. -/
noncomputable def twistHom (g : G) : A ⊗ specOver K L ⟶ A ⊗ specOver K L :=
  lift (fst _ _ * (snd _ _ ≫ c g)) (snd _ _ ≫ galoisAct K g)

@[reassoc (attr := simp)]
lemma twistHom_fst (g : G) :
    twistHom c g ≫ fst _ _ = fst _ _ * (snd A (specOver K L) ≫ c g) :=
  lift_fst _ _

@[reassoc (attr := simp)]
lemma twistHom_snd (g : G) :
    twistHom c g ≫ snd _ _ = snd A (specOver K L) ≫ galoisAct K g :=
  lift_snd _ _

lemma IsGaloisCocycle.twistHom_one (hc : IsGaloisCocycle c) : twistHom c 1 = 𝟙 _ := by
  ext1 <;> simp [hc.map_one, galoisAct_one]

lemma IsGaloisCocycle.twistHom_mul (hc : IsGaloisCocycle c) (g h : G) :
    twistHom c (g * h) = twistHom c g ≫ twistHom c h := by
  ext1 <;> simp [comp_mul, hc g h, galoisAct_mul, _root_.mul_assoc]

/-- The *twisted action* `(a, s) ↦ (a * c g s, g s)` of `G` on `A_L = A ⊗ Spec L`, a semilinear
action over `Spec L` by the cocycle identity. -/
noncomputable def twistAction (hc : IsGaloisCocycle c) :
    (A ⊗ specOver K L).left.SemilinearAction G (snd A (specOver K L)).left where
  act g := (twistHom c g).left
  act_one := by rw [hc.twistHom_one]; rfl
  act_mul g h := by rw [hc.twistHom_mul]; rfl
  act_comp g := by rw [← Over.comp_left, twistHom_snd]; rfl

@[simp]
lemma twistAction_act (hc : IsGaloisCocycle c) (g : G) :
    (twistAction hc).act g = (twistHom c g).left :=
  rfl

/-- The twisted action on a smooth, geometrically irreducible group scheme has a stable affine
cover, so that Galois descent applies. -/
instance (hc : IsGaloisCocycle c) [Finite G] [Smooth A.hom] [GeometricallyIrreducible A.hom] :
    (twistAction hc).HasStableAffineCover :=
  letI : GrpObj (Over.mk A.hom) := ‹GrpObj A›
  letI : GrpObj (Over.mk (pullback.snd A.hom (specOver K L).hom)) :=
    CategoryTheory.Over.grpObjMkPullbackSnd (f := A.hom) (g := (specOver K L).hom)
  have : Smooth (pullback.snd A.hom (specOver K L).hom) :=
    MorphismProperty.pullback_snd (P := smooth) _ _ ‹Smooth A.hom›
  have : Smooth (Over.mk (pullback.snd A.hom (specOver K L).hom)).hom := this
  have : GeometricallyIrreducible (Over.mk (pullback.snd A.hom (specOver K L).hom)).hom :=
    inferInstanceAs (GeometricallyIrreducible (pullback.snd A.hom (specOver K L).hom))
  Over.hasStableAffineCover (A := Over.mk (pullback.snd A.hom (specOver K L).hom)) _

/-! ### The twist -/

variable [IsGaloisGroup G K L] [Finite G] (hc : IsGaloisCocycle c)
  [(twistAction hc).HasStableAffineCover]

/-- The *twist* of `A` by the cocycle `c`: the descent of `A ⊗ Spec L` along the twisted action,
a scheme over `K`. -/
noncomputable def twist : Over (Spec (.of K)) :=
  Over.mk ((twistAction hc).descentToSpec K)

/-- The invariant morphism `A ⊗ Spec L ⟶ twist hc`. -/
noncomputable def twistπ : A ⊗ specOver K L ⟶ twist hc :=
  Over.homMk ((twistAction hc).toDescent K)
    (((twistAction hc).toDescent_descentToSpec K).trans pullback.condition.symm)

@[simp]
lemma twistπ_left : (twistπ hc).left = (twistAction hc).toDescent K :=
  rfl

@[reassoc (attr := simp)]
lemma twistHom_twistπ (g : G) : twistHom c g ≫ twistπ hc = twistπ hc :=
  Over.OverMorphism.ext ((twistAction hc).act_toDescent K g)

instance : IsIso (lift (twistπ hc) (snd A (specOver K L))) := by
  have : IsIso (lift (twistπ hc) (snd A (specOver K L))).left :=
    (twistAction hc).isIso_lift_toDescent K
  have : IsIso ((Over.forget _).map (lift (twistπ hc) (snd A (specOver K L)))) := this
  exact isIso_of_reflects_iso _ (Over.forget _)

@[reassoc]
lemma inv_lift_twistπ_snd :
    inv (lift (twistπ hc) (snd A (specOver K L))) ≫ snd A (specOver K L) = snd _ _ := by
  rw [IsIso.inv_comp_eq, lift_snd]

/-- The isomorphism `twist hc ⊗ Spec L ≅ A ⊗ Spec L` intertwines the action of `G` on `Spec L`
with the twisted action. -/
@[reassoc]
lemma whiskerLeft_galoisAct_inv (g : G) :
    (twist hc ◁ galoisAct K (L := L) g) ≫ inv (lift (twistπ hc) (snd A (specOver K L))) =
      inv (lift (twistπ hc) (snd A (specOver K L))) ≫ twistHom c g := by
  rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
  ext1 <;> simp

/-- The base change of the twist to `L` is `A_L`. -/
noncomputable def twistPullbackIso :
    (Over.pullback (specOver K L).hom).obj (twist hc) ≅
      (Over.pullback (specOver K L).hom).obj A :=
  Over.isoMk (asIso (inv (lift (twistπ hc) (snd A (specOver K L)))).left) <|
    congrArg (·.left) (inv_lift_twistπ_snd hc)

variable {Z : Over (Spec (.of K))}

omit [SMulCommClass G K L] [GrpObj A] [IsGaloisGroup G K L] [Finite G] in
/-- A morphism into `X ⊗ Spec L` is determined by its first component, given the second. -/
private lemma lift_snd_inj {X : Over (Spec (.of K))} (u v : Z ⊗ specOver K L ⟶ X)
    (s : Z ⊗ specOver K L ⟶ specOver K L) :
    lift u s = lift v s ↔ u = v :=
  ⟨fun h ↦ by simpa using congr($h ≫ fst _ _), fun h ↦ h ▸ rfl⟩

/-- The *coordinate* of a point `p : Z ⟶ twist hc`: the unique `b : Z ⊗ Spec L ⟶ A` with
`π (b, s) = p` on `Z ⊗ Spec L`, i.e. such that `(b, s)` lifts `p` to `A_L`
(`AlgebraicGeometry.Over.eq_twistCoord_iff`). -/
noncomputable def twistCoord (p : Z ⟶ twist hc) : Z ⊗ specOver K L ⟶ A :=
  lift (fst _ _ ≫ p) (snd _ _) ≫ inv (lift (twistπ hc) (snd A (specOver K L))) ≫ fst _ _

lemma lift_twistCoord (p : Z ⟶ twist hc) :
    lift (twistCoord hc p) (snd _ _) =
      lift (fst _ _ ≫ p) (snd _ _) ≫ inv (lift (twistπ hc) (snd A (specOver K L))) := by
  ext1
  · simp [twistCoord]
  · simp [inv_lift_twistπ_snd]

/-- The coordinate of `p` is the unique `b` with `π (b, s) = p`. -/
lemma eq_twistCoord_iff (p : Z ⟶ twist hc) (b : Z ⊗ specOver K L ⟶ A) :
    b = twistCoord hc p ↔ lift b (snd _ _) ≫ twistπ hc = fst _ _ ≫ p := by
  rw [← lift_snd_inj b _ (snd Z (specOver K L)), lift_twistCoord, IsIso.eq_comp_inv, comp_lift,
    lift_snd, lift_snd_inj]

@[reassoc (attr := simp)]
lemma lift_twistCoord_twistπ (p : Z ⟶ twist hc) :
    lift (twistCoord hc p) (snd _ _) ≫ twistπ hc = fst _ _ ≫ p :=
  (eq_twistCoord_iff hc p _).mp rfl

lemma twistCoord_injective : Function.Injective (twistCoord hc (Z := Z)) := fun p q h ↦ by
  rw [← cancel_epi (fst Z (specOver K L)), ← lift_twistCoord_twistπ, h, lift_twistCoord_twistπ]

lemma twistCoord_eq_of_fst_comp_eq {p : Z ⟶ twist hc} {f : Z ⊗ specOver K L ⟶ A ⊗ specOver K L}
    (hf : f ≫ snd _ _ = snd _ _) (hp : fst _ _ ≫ p = f ≫ twistπ hc) :
    twistCoord hc p = f ≫ fst _ _ := by
  refine ((eq_twistCoord_iff hc p _).mpr ?_).symm
  rw [hp, ← hf, ← comp_lift, lift_fst_snd, Category.comp_id]

@[reassoc]
lemma whiskerRight_twistCoord {Z' : Over (Spec (.of K))} (g : Z' ⟶ Z) (p : Z ⟶ twist hc) :
    (g ▷ specOver K L) ≫ twistCoord hc p = twistCoord hc (g ≫ p) := by
  refine (eq_twistCoord_iff hc _ _).mpr ?_
  have : lift ((g ▷ specOver K L) ≫ twistCoord hc p) (snd _ _) =
      (g ▷ specOver K L) ≫ lift (twistCoord hc p) (snd _ _) := by
    ext1 <;> simp
  rw [this, Category.assoc, lift_twistCoord_twistπ, whiskerRight_fst_assoc]

/-- Under the action of `G` on `Spec L`, the coordinate of a point changes by the cocycle. -/
lemma whiskerLeft_galoisAct_twistCoord (p : Z ⟶ twist hc) (g : G) :
    (Z ◁ galoisAct K (L := L) g) ≫ twistCoord hc p = twistCoord hc p * (snd _ _ ≫ c g) := by
  have : (Z ◁ galoisAct K (L := L) g) ≫ lift (fst _ _ ≫ p) (snd _ _) =
      lift (fst _ _ ≫ p) (snd _ _) ≫ (twist hc ◁ galoisAct K (L := L) g) := by
    ext1 <;> simp
  rw [twistCoord, reassoc_of% this, whiskerLeft_galoisAct_inv_assoc, twistHom_fst, comp_mul,
    comp_mul, ← twistCoord, inv_lift_twistπ_snd_assoc, lift_snd_assoc]

/-! ### The action of `A` on the twist -/

/-- The action `A ⊗ twist hc ⟶ twist hc`, descended from left multiplication on `A_L`. -/
noncomputable def twistSMul : A ⊗ twist hc ⟶ twist hc :=
  galoisDesc G (lift (fst _ _ ≫ fst _ _ * twistCoord hc (snd A (twist hc))) (snd _ _) ≫ twistπ hc)
    fun g ↦ by
      have : ((A ⊗ twist hc) ◁ galoisAct K (L := L) g) ≫
          lift (fst _ _ ≫ fst _ _ * twistCoord hc (snd A (twist hc))) (snd _ _) =
          lift (fst _ _ ≫ fst _ _ * twistCoord hc (snd A (twist hc))) (snd _ _) ≫
            twistHom c g := by
        ext1
        · simp only [Category.assoc, lift_fst, twistHom_fst, comp_mul, lift_snd_assoc,
            whiskerLeft_galoisAct_twistCoord, whiskerLeft_fst_assoc, _root_.mul_assoc]
        · simp
      rw [reassoc_of% this, twistHom_twistπ]

/-- The coordinate of `a • p` is `a` times the coordinate of `p`. -/
lemma twistCoord_comp_twistSMul (f : Z ⟶ A ⊗ twist hc) :
    twistCoord hc (f ≫ twistSMul hc) =
      fst _ _ ≫ f ≫ fst _ _ * twistCoord hc (f ≫ snd _ _) := by
  refine ((eq_twistCoord_iff hc _ _).mpr ?_).symm
  have : fst Z (specOver K L) ≫ f ≫ twistSMul hc = (f ▷ _) ≫ fst _ _ ≫ twistSMul hc :=
    (whiskerRight_fst_assoc _ _ _).symm
  rw [this, twistSMul, fst_galoisDesc, ← Category.assoc (f ▷ _)]
  congr 1
  ext1
  · simp [comp_mul, whiskerRight_twistCoord]
  · simp

lemma twistSMul_one : η ▷ twist hc ≫ twistSMul hc = (λ_ (twist hc)).hom := by
  refine twistCoord_injective hc ?_
  rw [twistCoord_comp_twistSMul, whiskerRight_fst, whiskerRight_snd, MonObj.one_eq_one,
    MonObj.comp_one, MonObj.comp_one, _root_.one_mul, leftUnitor_hom]

lemma twistSMul_mul :
    μ ▷ twist hc ≫ twistSMul hc = (α_ A A (twist hc)).hom ≫ A ◁ twistSMul hc ≫ twistSMul hc := by
  refine twistCoord_injective hc ?_
  rw [← Category.assoc, twistCoord_comp_twistSMul, twistCoord_comp_twistSMul]
  simp only [Category.assoc, whiskerLeft_snd]
  rw [← Category.assoc (α_ A A (twist hc)).hom (snd _ _) (twistSMul hc), twistCoord_comp_twistSMul]
  simp [MonObj.mul_eq_mul, comp_mul, _root_.mul_assoc]

noncomputable instance twist.instModObj : ModObj A (twist hc) where
  smul := twistSMul hc
  one_smul := twistSMul_one hc
  mul_smul := twistSMul_mul hc

lemma twist_smul_def : γ[A, twist hc] = twistSMul hc :=
  rfl

lemma twistCoord_smul (a : Z ⟶ A) (p : Z ⟶ twist hc) :
    twistCoord hc (a • p) = fst _ _ ≫ a * twistCoord hc p := by
  rw [Hom.smul_def, twist_smul_def, twistCoord_comp_twistSMul, lift_fst, lift_snd]

/-- The `L`-point `s ↦ π (1, s)` of the twist. -/
noncomputable def twistPoint : specOver K L ⟶ twist hc :=
  lift 1 (𝟙 _) ≫ twistπ hc

instance : Nonempty (twist hc).left :=
  ⟨(twistPoint hc).left (Classical.arbitrary _)⟩

/-- **The twist is a torsor.** The twist of a group scheme `A` by a Galois cocycle is a torsor
under `A`: for points `x y` of the twist, `y x⁻¹`, computed in coordinates over `L`, is invariant
under `G` and descends to the unique `a` with `a • x = y`. -/
instance twist.isTorsor : IsTorsor A (twist hc) where
  isIso_leftSMul := by
    rw [ModObj.isIso_leftSMul_iff]
    intro Z x y
    let a := galoisDesc G (twistCoord hc y * (twistCoord hc x)⁻¹) fun g ↦ by
      rw [comp_mul, GrpObj.comp_inv, whiskerLeft_galoisAct_twistCoord,
        whiskerLeft_galoisAct_twistCoord, mul_inv_rev, _root_.mul_assoc,
        mul_inv_cancel_left]
    refine ⟨a, twistCoord_injective hc ?_, fun m hm ↦ ?_⟩
    · rw [twistCoord_smul, fst_galoisDesc, inv_mul_cancel_right]
    · rw [← cancel_epi (fst Z (specOver K L)), fst_galoisDesc, eq_mul_inv_iff_mul_eq,
        ← twistCoord_smul, hm]
  nonempty := inferInstance

/-! ### Descent of equivariant morphisms into the twist -/

/-- An equivariant morphism `f : Y ⊗ Spec L ⟶ A ⊗ Spec L` (for the action of `G` on `Spec L` and
the twisted action) descends to a morphism `Y ⟶ twist hc`. -/
noncomputable def twistLift {Y : Over (Spec (.of K))} (f : Y ⊗ specOver K L ⟶ A ⊗ specOver K L)
    (hf : ∀ g : G, (Y ◁ galoisAct K (L := L) g) ≫ f = f ≫ twistHom c g) : Y ⟶ twist hc :=
  galoisDesc G (f ≫ twistπ hc) fun g ↦ by rw [reassoc_of% hf g, twistHom_twistπ]

@[reassoc (attr := simp)]
lemma fst_twistLift {Y : Over (Spec (.of K))} (f : Y ⊗ specOver K L ⟶ A ⊗ specOver K L)
    (hf : ∀ g : G, (Y ◁ galoisAct K (L := L) g) ≫ f = f ≫ twistHom c g) :
    fst _ _ ≫ twistLift hc f hf = f ≫ twistπ hc :=
  fst_galoisDesc _ _

/-! ### Cocycles on `X ⊗ X` with a Galois point are differences -/

section Cocycle

variable {X : Over (Spec (.of K))} (δ : X ⊗ X ⟶ A) (x₀ : specOver K L ⟶ X)

variable (G) in
/-- The Galois cocycle `g ↦ δ(x₀, g x₀)` of a cocycle `δ : X ⊗ X ⟶ A` and an `L`-point `x₀`. -/
noncomputable def pointCocycle (g : G) : specOver K L ⟶ A :=
  lift x₀ (galoisAct K g ≫ x₀) ≫ δ

variable {δ}

omit [IsGaloisGroup G K L] [Finite G] in
lemma IsCocycle.isGaloisCocycle_pointCocycle (hδ : IsCocycle δ) :
    IsGaloisCocycle (pointCocycle G δ x₀) := fun g h ↦ by
  simp only [pointCocycle, galoisAct_mul, Category.assoc, comp_lift_assoc]
  exact (hδ _ _ _).symm

variable (δ) in
/-- The base change `(x, s) ↦ (δ(x, x₀ s), s)` of `x ↦ δ(x, x₀)`. -/
noncomputable def pointCocycleLift : X ⊗ specOver K L ⟶ A ⊗ specOver K L :=
  lift (lift (fst _ _) (snd _ _ ≫ x₀) ≫ δ) (snd _ _)

omit [IsGaloisGroup G K L] [Finite G] in
lemma IsCocycle.whiskerLeft_galoisAct_pointCocycleLift (hδ : IsCocycle δ) (g : G) :
    (X ◁ galoisAct K (L := L) g) ≫ pointCocycleLift δ x₀ =
      pointCocycleLift δ x₀ ≫ twistHom (pointCocycle G δ x₀) g := by
  ext1
  · simp only [pointCocycleLift, pointCocycle, Category.assoc, lift_fst, twistHom_fst, comp_mul,
      comp_lift_assoc, whiskerLeft_fst, whiskerLeft_snd_assoc, lift_snd_assoc]
    exact (hδ _ _ _).symm
  · simp [pointCocycleLift]

variable [Smooth A.hom] [GeometricallyIrreducible A.hom]

/-- The morphism `X ⟶ twist`, descended from `(x, s) ↦ (δ(x, x₀ s), s)`. -/
noncomputable def IsCocycle.torsorMap (hδ : IsCocycle δ) :
    X ⟶ twist (hδ.isGaloisCocycle_pointCocycle (G := G) x₀) :=
  twistLift _ (pointCocycleLift δ x₀) (hδ.whiskerLeft_galoisAct_pointCocycleLift x₀)

lemma IsCocycle.twistCoord_comp_torsorMap (hδ : IsCocycle δ) {Z : Over (Spec (.of K))}
    (x : Z ⟶ X) :
    twistCoord _ (x ≫ hδ.torsorMap (G := G) x₀) =
      CartesianMonoidalCategory.lift (fst _ _ ≫ x) (snd _ _ ≫ x₀) ≫ δ := by
  rw [twistCoord_eq_of_fst_comp_eq _ (f := (x ▷ _) ≫ pointCocycleLift δ x₀)]
  · rw [Category.assoc, pointCocycleLift, lift_fst, comp_lift_assoc, whiskerRight_fst,
      whiskerRight_snd_assoc]
  · simp [pointCocycleLift]
  · rw [← whiskerRight_fst_assoc, torsorMap, fst_twistLift, Category.assoc]

/-- **Cocycles with a Galois point are differences.** If `X` has a point `x₀` over a finite
Galois extension `L`, every cocycle `δ : X ⊗ X ⟶ A` to a smooth, geometrically irreducible group
scheme is the difference cocycle `(x, y) ↦ α x - α y` of the morphism `α : X ⟶ P` to the twist of
`A` by `g ↦ δ(x₀, g x₀)`, a torsor under `A`. -/
theorem IsCocycle.torsorDiffHom_torsorMap (hδ : IsCocycle δ) :
    torsorDiffHom A (hδ.torsorMap (G := G) x₀) = δ := by
  rw [torsorDiffHom, eq_comm, eq_torsorDiv_iff]
  refine twistCoord_injective _ ?_
  rw [twistCoord_smul, hδ.twistCoord_comp_torsorMap x₀, hδ.twistCoord_comp_torsorMap x₀,
    ← hδ (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _)]
  congr 1
  rw [← comp_lift_assoc, lift_fst_snd, Category.id_comp]

end Cocycle

end AlgebraicGeometry.Over
