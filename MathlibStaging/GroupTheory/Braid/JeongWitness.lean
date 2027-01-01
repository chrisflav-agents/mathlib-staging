/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.GroupTheory.Braid.JeongCriterion

/-!
# Witnesses for Jeong's conditions

Lemmas for proving that a given chain satisfies Jeong's Conditions III and IV from explicit
witnesses, with kernel computations that stay small: membership in `𝒩𝒞𝒫ₙ` is decided from the
definition of a single partition (`Braid.NCP.mem_ncInner_iff`), and maximality of a chain is
checked by one pass over all set partitions (`Braid.Jeong.maximalCheck`).
-/

@[expose] public section

namespace Braid.NCP

theorem mem_ncInner_iff {n : ℕ} {a : List ℕ} :
    a ∈ ncInner n ↔ (a.length = n ∧ IsMinSeq a = true) ∧ isNoncrossing n a = true ∧
      1 ≤ rank n a ∧ rank n a ≤ n - 2 := by
  simp only [ncInner, nc, List.mem_filter, mem_setPartitions, Bool.and_eq_true,
    decide_eq_true_eq, and_assoc]

end Braid.NCP

namespace Braid.Jeong

open Braid.NCP

/-- A Boolean check that no element of `𝒩𝒞𝒫ₙ` outside `C` is comparable with all elements of
`C`: every set partition is in `C`, incomparable with an element of `C`, or not in `𝒩𝒞𝒫ₙ`. -/
def maximalCheck (n : ℕ) (C : List (List ℕ)) : Bool :=
  (setPartitions n).all fun x => C.contains x || C.any (fun y => !lt n x y && !lt n y x) ||
    !(isNoncrossing n x && decide (1 ≤ rank n x) && decide (rank n x ≤ n - 2))

theorem isMaximalChain_of_check {n : ℕ} {C : List (List ℕ)} (hC : IsChain n C)
    (h : maximalCheck n C = true) : IsMaximalChain n C := by
  refine ⟨hC, fun x hx hxC => ?_⟩
  have hx' := mem_ncInner_iff.1 hx
  simp only [maximalCheck, List.all_eq_true] at h
  have := h x (mem_setPartitions.2 hx'.1)
  simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, Bool.and_eq_true,
    Bool.not_eq_eq_eq_not, Bool.not_true, hx'.2.1,
    hx'.2.2.1, hx'.2.2.2, Bool.true_and, decide_true] at this
  rcases this with (h1 | ⟨y, hy, h2, h3⟩) | h4
  · exact absurd h1 hxC
  · exact ⟨y, hy, h2, h3⟩
  · simp at h4

theorem condIII_of_mem {n : ℕ} {F : List (List ℕ)} {g : Option (List ℕ) × Option (List ℕ)}
    (hg : g ∈ gaps F) {P Q : List ℕ} (hP : P ∈ ncInner n) (hQ : Q ∈ ncInner n)
    (h : (inGap n g P && inGap n g Q && crosses n P Q) = true) : condIII n F = true := by
  simp only [condIII, List.any_eq_true]
  exact ⟨g, hg, P, hP, Q, hQ, h⟩

/-- A Boolean check that `F` is a chain of `𝒩𝒞𝒫ₙ`. -/
def chainCheck (n : ℕ) (F : List (List ℕ)) : Bool :=
  !F.isEmpty && F.all (fun x => decide (x.length = n) && IsMinSeq x && isNoncrossing n x &&
    decide (1 ≤ rank n x) && decide (rank n x ≤ n - 2)) &&
    decide (F.IsChain fun x y => lt n x y = true)

theorem isChain_of_check {n : ℕ} {F : List (List ℕ)} (h : chainCheck n F = true) :
    IsChain n F := by
  simp only [chainCheck, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1, fun x hx => ?_, h.2⟩
  have := h.1.2 x hx
  exact mem_ncInner_iff.2 ⟨⟨this.1.1.1.1, this.1.1.1.2⟩, this.1.1.2, this.1.2, this.2⟩

/-- Conditions I–IV from explicit witnesses: a gap `g` with two crossing elements `P, Q` of
`𝒩𝒞𝒫ₙ` in it (Condition III), and a maximal chain `C` (Condition IV). -/
theorem conditions_of_witness {n : ℕ} {F : List (List ℕ)} (hI : condI n F = true)
    (hII : condII n F = true) {g : Option (List ℕ) × Option (List ℕ)} (hg : g ∈ gaps F)
    {P Q : List ℕ} (hP : chainCheck n [P] = true) (hQ : chainCheck n [Q] = true)
    (hPQ : (inGap n g P && inGap n g Q && crosses n P Q) = true) {C : List (List ℕ)}
    (hC : chainCheck n C = true) (hmax : maximalCheck n C = true)
    (hdis : ∀ i < n, fNbr n F i &&& fNbr n C i = 0) : Conditions n F :=
  ⟨hI, hII, condIII_of_mem hg ((isChain_of_check hP).2.1 P (by simp))
    ((isChain_of_check hQ).2.1 Q (by simp)) hPQ,
    ⟨C, isMaximalChain_of_check (isChain_of_check hC) hmax, hdis⟩⟩

end Braid.Jeong
