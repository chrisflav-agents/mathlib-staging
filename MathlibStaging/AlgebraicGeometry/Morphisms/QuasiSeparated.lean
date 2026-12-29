/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import MathlibStaging.CategoryTheory.Monoidal.Cartesian.Over

/-!
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

namespace AlgebraicGeometry

/-- A scheme covered by two quasi-separated opens with quasi-compact intersection is
quasi-separated. -/
lemma Scheme.quasiSeparatedSpace_of_sup_eq_top {X : Scheme.{u}} {U V : X.Opens} (hUV : U ⊔ V = ⊤)
    (hU : IsQuasiSeparated (U : Set X)) (hV : IsQuasiSeparated (V : Set X))
    (hUV' : IsCompact ((U : Set X) ∩ V)) : QuasiSeparatedSpace X := by
  -- Two quasi-compact opens `A ⊆ U` and `B ⊆ V` have quasi-compact intersection.
  have key {A B : Set X} (hAU : A ⊆ U) (hBV : B ⊆ V) (hA : IsOpen A) (hA' : IsCompact A)
      (hB : IsOpen B) (hB' : IsCompact B) : IsCompact (A ∩ B) := by
    have h₁ := hU A (U ∩ V : Set X) hAU hA hA' Set.inter_subset_left (U.isOpen.inter V.isOpen) hUV'
    have h₂ := hV B (U ∩ V : Set X) hBV hB hB' Set.inter_subset_right (U.isOpen.inter V.isOpen) hUV'
    have h := hU _ _ (Set.inter_subset_left.trans hAU)
      (hA.inter (U.isOpen.inter V.isOpen)) h₁ ((Set.inter_subset_right.trans Set.inter_subset_left))
      (hB.inter (U.isOpen.inter V.isOpen)) h₂
    convert h using 1
    ext x
    simp only [Set.mem_inter_iff]
    exact ⟨fun ⟨hxA, hxB⟩ ↦ ⟨⟨hxA, hAU hxA, hBV hxB⟩, hxB, hAU hxA, hBV hxB⟩,
      fun ⟨⟨hxA, _⟩, hxB, _⟩ ↦ ⟨hxA, hxB⟩⟩
  let ι := { W : X.affineOpens // (W : X.Opens) ≤ U ∨ (W : X.Opens) ≤ V }
  refine Scheme.quasiSeparatedSpace_of_isOpenCover (fun W : ι ↦ (W.val : X.Opens)) ?_
    (fun W ↦ W.val.property) fun W W' ↦ ?_
  · refine top_le_iff.mp fun x _ ↦ ?_
    have hx : x ∈ U ⊔ V := hUV ▸ trivial
    rcases hx with hx | hx
    · obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWU⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨W, hW⟩, .inl hWU⟩, hxW⟩
    · obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWV⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open hx V.isOpen
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨W, hW⟩, .inr hWV⟩, hxW⟩
  · have hW := W.val.property.isCompact
    have hW' := W'.val.property.isCompact
    rcases W.property with h | h <;> rcases W'.property with h' | h'
    · exact hU _ _ h W.val.val.isOpen hW h' W'.val.val.isOpen hW'
    · exact key h h' W.val.val.isOpen hW W'.val.val.isOpen hW'
    · rw [Set.inter_comm]
      exact key h' h W'.val.val.isOpen hW' W.val.val.isOpen hW
    · exact hV _ _ h W.val.val.isOpen hW h' W'.val.val.isOpen hW'

instance {S : Scheme.{u}} : QuasiSeparated (𝟙_ (Over S)).hom := by dsimp; infer_instance

instance {S : Scheme.{u}} (T U : Over S) [QuasiSeparated T.hom] [QuasiSeparated U.hom] :
    QuasiSeparated (T ⊗ U).hom := by
  dsimp; infer_instance

end AlgebraicGeometry
