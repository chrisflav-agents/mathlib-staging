/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.GroupTheory.Coxeter.InvolutionClasses.Basic

/-!
# Invariance of the higher rank odd graphs under relabelling

Relabelling the generators of a Coxeter matrix by a bijection `e : B ≃ B'` does not change
sphericity, centrality, odd-adjacency or `cc2Formula`.
-/

@[expose] public section

namespace CoxeterMatrix

variable {B B' : Type*} (M : CoxeterMatrix B) (e : B ≃ B')

@[simp]
theorem reindex_apply_apply (i j : B) : M.reindex e (e i) (e j) = M i j := by
  simp [reindex_apply]

@[simp]
theorem reindex_reindex_symm : (M.reindex e).reindex e.symm = M := by
  ext i j
  simp [reindex_apply]

theorem adjIn_reindex_image {J : Set B} {i j : B} :
    (M.reindex e).AdjIn (e '' J) (e i) (e j) ↔ M.AdjIn J i j := by
  simp [AdjIn]

theorem reflTransGen_reindex {J : Set B} {i j : B} (h : Relation.ReflTransGen (M.AdjIn J) i j) :
    Relation.ReflTransGen ((M.reindex e).AdjIn (e '' J)) (e i) (e j) :=
  Relation.ReflTransGen.lift e (fun _ _ h => (M.adjIn_reindex_image e).2 h) _ _ h

theorem component_reindex (J : Set B) (i : B) :
    (M.reindex e).component (e '' J) (e i) = e '' M.component J i := by
  ext j'
  obtain ⟨j, rfl⟩ := e.surjective j'
  simp only [component, Set.mem_ofPred_eq, Set.mem_image, EmbeddingLike.apply_eq_iff_eq,
    exists_eq_right]
  refine ⟨fun h => ?_, M.reflTransGen_reindex e⟩
  have := (M.reindex e).reflTransGen_reindex e.symm h
  simpa [Set.image_image] using this

theorem IsIso.reindex {r : ℕ} {T : CoxeterMatrix (Fin r)} {C : Set B} (h : M.IsIso T C) :
    (M.reindex e).IsIso T (e '' C) := by
  obtain ⟨f, hf, rfl, hl⟩ := h
  exact ⟨e ∘ f, e.injective.comp hf, Set.range_comp _ _, fun a b => by simp [hl]⟩

theorem IsCentralType.reindex {C : Set B} (h : M.IsCentralType C) :
    (M.reindex e).IsCentralType (e '' C) := by
  rcases h with ⟨i, rfl⟩ | ⟨i, j, hij, rfl, h1, h2, h3⟩ | ⟨r, hr, h⟩ | ⟨r, hr, h⟩ |
    h | h | h | h | h
  · exact Or.inl ⟨e i, by simp⟩
  · exact Or.inr (Or.inl ⟨e i, e j, e.injective.ne hij, by simp, by simpa,
      by simpa, by simpa⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨r, hr, h.reindex M e⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr, h.reindex M e⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h.reindex M e)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h.reindex M e))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h.reindex M e)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h.reindex M e))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h.reindex M e))))))))

theorem IsSphericalType.reindex {C : Set B} (h : M.IsSphericalType C) :
    (M.reindex e).IsSphericalType (e '' C) := by
  rcases h with ⟨i, rfl⟩ | ⟨i, j, hij, rfl, h1⟩ | ⟨r, hr, h | h⟩ | ⟨r, hr, h⟩ |
    h | h | h | h | h | h
  · exact Or.inl ⟨e i, by simp⟩
  · exact Or.inr (Or.inl ⟨e i, e j, e.injective.ne hij, by simp, by simpa⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨r, hr, Or.inl (h.reindex M e)⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨r, hr, Or.inr (h.reindex M e)⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr, h.reindex M e⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h.reindex M e)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h.reindex M e))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h.reindex M e)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h.reindex M e))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (h.reindex M e)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (h.reindex M e)))))))))

theorem IsCentral.reindex {J : Set B} (h : M.IsCentral J) : (M.reindex e).IsCentral (e '' J) := by
  rintro _ ⟨i, hi, rfl⟩
  rw [component_reindex]
  exact (h i hi).reindex M e

theorem IsSpherical.reindex {J : Set B} (h : M.IsSpherical J) :
    (M.reindex e).IsSpherical (e '' J) := by
  rintro _ ⟨i, hi, rfl⟩
  rw [component_reindex]
  exact (h i hi).reindex M e

theorem isCentral_reindex_iff {J : Set B} : (M.reindex e).IsCentral (e '' J) ↔ M.IsCentral J := by
  refine ⟨fun h => ?_, IsCentral.reindex M e⟩
  simpa [Set.image_image] using h.reindex _ e.symm

theorem isSpherical_reindex_iff {J : Set B} :
    (M.reindex e).IsSpherical (e '' J) ↔ M.IsSpherical J := by
  refine ⟨fun h => ?_, IsSpherical.reindex M e⟩
  simpa [Set.image_image] using h.reindex _ e.symm

theorem IsIrreducible.reindex (h : M.IsIrreducible) : (M.reindex e).IsIrreducible := by
  intro i' j'
  obtain ⟨i, rfl⟩ := e.surjective i'
  obtain ⟨j, rfl⟩ := e.surjective j'
  simpa using M.reflTransGen_reindex e (h i j)

theorem isIrreducible_reindex_iff : (M.reindex e).IsIrreducible ↔ M.IsIrreducible :=
  ⟨fun h => by simpa using h.reindex _ e.symm, IsIrreducible.reindex M e⟩

variable [DecidableEq B] [DecidableEq B']

theorem OddAdj.reindex {J K : Finset B} (h : M.OddAdj J K) :
    (M.reindex e).OddAdj (J.map e.toEmbedding) (K.map e.toEmbedding) := by
  obtain ⟨l, hl, m, hm, hlK, hmJ, he, ho, hy⟩ := h
  refine ⟨e l, by simpa, e m, by simpa, by simpa, by simpa, ?_, by simpa, ?_⟩
  · have h1 := Finset.map_erase e.toEmbedding J l
    have h2 := Finset.map_erase e.toEmbedding K m
    simp only [Equiv.coe_toEmbedding] at h1 h2
    rw [← h1, ← h2, he]
  · intro y' hy'
    have h1 := Finset.map_erase e.toEmbedding J l
    simp only [Equiv.coe_toEmbedding] at h1
    rw [← h1] at hy'
    obtain ⟨y, hy'', rfl⟩ := Finset.mem_map.1 hy'
    simpa using hy y hy''

theorem oddAdj_reindex_iff {J K : Finset B} :
    (M.reindex e).OddAdj (J.map e.toEmbedding) (K.map e.toEmbedding) ↔ M.OddAdj J K := by
  refine ⟨fun h => ?_, OddAdj.reindex M e⟩
  simpa [Finset.map_map] using h.reindex _ e.symm

/-- Relabelling the generators gives isomorphic `k`-odd graphs. -/
def oddGraphReindexIso (k : ℕ) : M.oddGraph k ≃g (M.reindex e).oddGraph k where
  toFun J := ⟨J.val.map e.toEmbedding, by simpa using J.property.1, by
    simpa [Finset.coe_map] using (M.isCentral_reindex_iff e).2 J.property.2⟩
  invFun J := ⟨J.val.map e.symm.toEmbedding, by simpa using J.property.1, by
    have := (M.isCentral_reindex_iff e (J := e.symm '' (J.val : Set B'))).1
    simp only [Set.image_image, Equiv.apply_symm_apply, Set.image_id'] at this
    simpa [Finset.coe_map] using this J.property.2⟩
  left_inv J := by ext; simp [Finset.map_map]
  right_inv J := by ext; simp [Finset.map_map]
  map_rel_iff' {J K} := M.oddAdj_reindex_iff e

theorem cc2Formula_reindex [Fintype B] [Fintype B'] :
    (M.reindex e).cc2Formula = M.cc2Formula := by
  rw [cc2Formula, cc2Formula, Fintype.card_congr e]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (Nat.card_congr (M.oddGraphReindexIso e k).connectedComponentEquiv).symm

end CoxeterMatrix
