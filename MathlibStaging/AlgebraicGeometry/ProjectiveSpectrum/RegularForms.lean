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

end AlgebraicGeometry
