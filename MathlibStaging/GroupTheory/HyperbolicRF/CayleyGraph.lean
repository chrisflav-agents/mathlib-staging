/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.GroupTheory.HyperbolicRF.KapovichWise
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Hyperbolicity via Cayley graphs, and the negative answer to Gromov's question

This file compares `Group.IsHyperbolic` with the thin-triangle definition of hyperbolicity for the
Cayley graph `SimpleGraph.mulCayley S` used in the Lean formalization of

> OpenAI, *A torsion-free hyperbolic group that is not residually finite*, preprint
> (23 September 2026), `github.com/openai/math`, theorem `OAI.Release075.main`.

The definitions `Group.Cayley.TorsionFree`, `Group.Cayley.Geodesic`, `Group.Cayley.SideThin` and
`Group.Cayley.WordHyperbolic` are copied verbatim from the challenge statement of that
formalization (`ComparatorChallenges/TorsionFreeHyperbolic`), and `Group.Cayley.NonRFStatement`
is the statement of its main theorem.

## Main results

* `Group.Cayley.wordDist_eq_dist`: for a generating set `S` whose Cayley graph is connected, the
  word distance is the graph distance in `mulCayley S`.
* `Group.Cayley.isHyperbolic_of_wordHyperbolic`: the graph definition implies
  `Group.IsHyperbolic`.
* `Group.Cayley.not_hyperbolicRF`: the statement of the OpenAI theorem implies that not every
  hyperbolic group is residually finite, i.e. `¬ Group.HyperbolicRF`.
* `Group.Cayley.exists_no_properFiniteIndex`: together with the cited hypotheses of the
  Kapovich–Wise reduction it gives a non-elementary hyperbolic group without proper finite index
  subgroups.
-/

@[expose] public section

universe u

open SimpleGraph

namespace Group

namespace Cayley

/-! ### The definitions of the OpenAI formalization -/

/-- No nonidentity element has finite order. This does not assert unique roots. -/
def TorsionFree (G : Type u) [Group G] : Prop :=
  ∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1

/-- A shortest edge path in the unit-edge graph. -/
def Geodesic {V : Type u} (X : SimpleGraph V) {x y : V} (p : X.Walk x y) : Prop :=
  p.length = X.dist x y

/-- Each vertex of `p` is within `δ` of a vertex of `q` or `r`. -/
def SideThin {V : Type u} (X : SimpleGraph V) (δ : ℕ) {x y z : V}
    (p : X.Walk x y) (q : X.Walk y z) (r : X.Walk z x) : Prop :=
  ∀ a ∈ p.support, ∃ b, (b ∈ q.support ∨ b ∈ r.support) ∧ X.dist a b ≤ δ

/-- A finitely generated group with a unit-edge Cayley graph whose geodesic triangles
are uniformly thin. Connectedness of this Cayley graph asserts that `S` generates. -/
def WordHyperbolic (G : Type u) [Group G] : Prop :=
  ∃ S : Set G, S.Finite ∧ (SimpleGraph.mulCayley S).Connected ∧
    ∃ δ : ℕ, ∀ (x y z : G)
      (p : (SimpleGraph.mulCayley S).Walk x y)
      (q : (SimpleGraph.mulCayley S).Walk y z)
      (r : (SimpleGraph.mulCayley S).Walk z x),
      Geodesic (SimpleGraph.mulCayley S) p →
      Geodesic (SimpleGraph.mulCayley S) q →
      Geodesic (SimpleGraph.mulCayley S) r →
      SideThin (SimpleGraph.mulCayley S) δ p q r ∧
      SideThin (SimpleGraph.mulCayley S) δ q r p ∧
      SideThin (SimpleGraph.mulCayley S) δ r p q

/-- The statement of the main theorem `OAI.Release075.main` of the OpenAI formalization: there is
a torsion-free hyperbolic group that is not residually finite. -/
def NonRFStatement : Prop :=
  ∃ (G : Type) (_ : Group G), TorsionFree G ∧ WordHyperbolic G ∧ ¬ Group.ResiduallyFinite G

/-! ### Word distance and graph distance -/

variable {G : Type*} [Group G] {S : Set G}

theorem inv_mul_mem_closure_of_walk {u v : G} (w : (mulCayley S).Walk u v) :
    u⁻¹ * v ∈ Subgroup.closure S := by
  induction w with
  | nil => simp
  | @cons a b c h w ih =>
    rw [mulCayley_adj] at h
    have hab : a⁻¹ * b ∈ Subgroup.closure S := by
      rcases h.2 with h' | h'
      · exact Subgroup.subset_closure h'
      · simpa using inv_mem (Subgroup.subset_closure h')
    simpa [mul_assoc] using mul_mem hab ih

theorem closure_eq_top_of_connected (hS : (mulCayley S).Connected) : Subgroup.closure S = ⊤ :=
  eq_top_iff.mpr fun g _ ↦ by
    simpa using inv_mul_mem_closure_of_walk (hS.preconnected 1 g).some

/-- Every walk in the Cayley graph gives a word of the same length. -/
theorem exists_word_of_walk {u v : G} (w : (mulCayley S).Walk u v) :
    ∃ l : List G, l.length = w.length ∧ IsWord S l ∧ u * l.prod = v := by
  induction w with
  | nil => exact ⟨[], rfl, by simp [IsWord], by simp⟩
  | @cons a b c h w ih =>
    obtain ⟨l, hl, hw, hprod⟩ := ih
    rw [mulCayley_adj] at h
    refine ⟨a⁻¹ * b :: l, by simp [hl], fun s hs ↦ ?_, by simp [← mul_assoc, hprod]⟩
    rcases List.mem_cons.mp hs with rfl | hs
    · rcases h.2 with h' | h'
      · exact .inl h'
      · exact .inr (by simpa using h')
    · exact hw s hs

/-- Every word gives a walk in the Cayley graph of at most the same length (letters that are `1`
give no edge). -/
theorem exists_walk_of_word {l : List G} (hl : IsWord S l) (g : G) :
    ∃ w : (mulCayley S).Walk g (g * l.prod), w.length ≤ l.length := by
  induction l generalizing g with
  | nil => exact ⟨(Walk.nil : (mulCayley S).Walk g g).copy rfl (by simp), by
      rw [Walk.length_copy]; simp⟩
  | cons s l ih =>
    obtain ⟨w, hw⟩ := ih (fun t ht ↦ hl t (List.mem_cons_of_mem s ht)) (g * s)
    have he : g * s * l.prod = g * (s :: l).prod := by simp [mul_assoc]
    by_cases hgs : g = g * s
    · exact ⟨(w.copy hgs.symm he), by
        rw [Walk.length_copy, List.length_cons]; omega⟩
    · have hadj : (mulCayley S).Adj g (g * s) := by
        rw [mulCayley_adj]
        refine ⟨hgs, ?_⟩
        rcases hl s (by simp) with h' | h'
        · exact .inl (by simpa using h')
        · exact .inr (by simpa using h')
      exact ⟨(Walk.cons hadj w).copy rfl he, by
        rw [Walk.length_copy, Walk.length_cons, List.length_cons]; omega⟩

/-- For a generating set with connected Cayley graph, the word distance is the graph distance. -/
theorem wordDist_eq_dist (hS : (mulCayley S).Connected) (u v : G) :
    wordDist S u v = (mulCayley S).dist u v := by
  apply le_antisymm
  · obtain ⟨w, hw⟩ := hS.exists_walk_length_eq_dist u v
    obtain ⟨l, hl, hword, hprod⟩ := exists_word_of_walk w
    exact (wordDist_le hword hprod).trans (hl.trans hw).le
  · obtain ⟨l, hl, hword, hprod⟩ :=
      exists_word_length_eq_wordDist (closure_eq_top_of_connected hS) u v
    obtain ⟨w, hw⟩ := exists_walk_of_word hword u
    rw [← hl]
    exact (dist_le (w.copy rfl hprod)).trans (by simpa using hw)

/-! ### Discrete geodesics as walks -/

/-- The walk through `p 0, p 1, …, p n`, given that consecutive points are adjacent. -/
def walkOf {V : Type*} (X : SimpleGraph V) (p : ℕ → V) :
    (n : ℕ) → (∀ i < n, X.Adj (p i) (p (i + 1))) → X.Walk (p 0) (p n)
  | 0, _ => .nil
  | n + 1, h => (walkOf X p n fun i hi ↦ h i (by omega)).concat (h n (by omega))

theorem length_walkOf {V : Type*} (X : SimpleGraph V) (p : ℕ → V) (n : ℕ)
    (h : ∀ i < n, X.Adj (p i) (p (i + 1))) : (walkOf X p n h).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [walkOf, ih]

theorem mem_support_walkOf {V : Type*} (X : SimpleGraph V) (p : ℕ → V) (n : ℕ)
    (h : ∀ i < n, X.Adj (p i) (p (i + 1))) (v : V) :
    v ∈ (walkOf X p n h).support ↔ ∃ i ≤ n, p i = v := by
  induction n with
  | zero => simp [walkOf, eq_comm]
  | succ n ih =>
    simp only [walkOf, Walk.support_concat, List.mem_append, ih,
      List.mem_singleton]
    constructor
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · exact ⟨i, by omega, rfl⟩
      · exact ⟨n + 1, le_rfl, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_or_ge i (n + 1) with hi' | hi'
      · exact .inl ⟨i, by omega, rfl⟩
      · exact .inr (by rw [show i = n + 1 by omega])

theorem adj_of_isWordGeodesic (hS : (mulCayley S).Connected) {p : ℕ → G} {n : ℕ}
    (hp : IsWordGeodesic S p n) : ∀ i < n, (mulCayley S).Adj (p i) (p (i + 1)) := by
  intro i hi
  rw [← dist_eq_one_iff_adj, ← wordDist_eq_dist hS, hp i hi.le (i + 1) hi]
  simp [Nat.dist]

/-- The graph definition of hyperbolicity implies `Group.IsHyperbolic`: a discrete geodesic is the
vertex sequence of a geodesic walk, with the same vertices. -/
theorem isHyperbolic_of_wordHyperbolic {G : Type u} [Group G] (hG : WordHyperbolic G) :
    IsHyperbolic G := by
  obtain ⟨S, hSfin, hS, δ, hthin⟩ := hG
  refine ⟨hSfin.toFinset, by rw [Set.Finite.coe_toFinset]; exact closure_eq_top_of_connected hS,
    δ, ?_⟩
  rw [Set.Finite.coe_toFinset]
  intro p q r a b c hp hq hr hpq hqr hrp i hi
  let X := mulCayley S
  let wp := (walkOf X p a (adj_of_isWordGeodesic hS hp)).copy rfl hpq
  let wq := (walkOf X q b (adj_of_isWordGeodesic hS hq)).copy rfl hqr
  let wr := (walkOf X r c (adj_of_isWordGeodesic hS hr)).copy rfl hrp
  have geo {f : ℕ → G} {n : ℕ} (hf : IsWordGeodesic S f n) {y : G} (hy : f n = y) :
      X.dist (f 0) y = n := by
    rw [← hy, ← wordDist_eq_dist hS, hf 0 (Nat.zero_le _) n le_rfl]
    simp [Nat.dist]
  have hgp : Geodesic X wp := by
    simp only [Geodesic, wp, Walk.length_copy, length_walkOf, geo hp hpq]
  have hgq : Geodesic X wq := by
    simp only [Geodesic, wq, Walk.length_copy, length_walkOf, geo hq hqr]
  have hgr : Geodesic X wr := by
    simp only [Geodesic, wr, Walk.length_copy, length_walkOf, geo hr hrp]
  have hmem : p i ∈ wp.support := by
    simp only [wp, Walk.support_copy, mem_support_walkOf]
    exact ⟨i, hi, rfl⟩
  obtain ⟨v, hv, hdist⟩ := (hthin _ _ _ wp wq wr hgp hgq hgr).1 (p i) hmem
  rw [← wordDist_eq_dist hS] at hdist
  rcases hv with hv | hv
  · simp only [wq, Walk.support_copy] at hv
    obtain ⟨j, hj, rfl⟩ := (mem_support_walkOf _ _ _ _ _).mp hv
    exact .inl ⟨j, hj, hdist⟩
  · simp only [wr, Walk.support_copy] at hv
    obtain ⟨j, hj, rfl⟩ := (mem_support_walkOf _ _ _ _ _).mp hv
    exact .inr ⟨j, hj, hdist⟩

/-! ### Consequences of the OpenAI theorem -/

/-- The statement of the OpenAI theorem refutes Gromov's question: not every hyperbolic group is
residually finite. -/
theorem not_hyperbolicRF (h : NonRFStatement) : ¬ HyperbolicRF.{0} := by
  intro hRF
  obtain ⟨G, _, -, hG, hnot⟩ := h
  exact hnot (hRF G (isHyperbolic_of_wordHyperbolic hG))

/-- The statement of the OpenAI theorem, together with the cited hypotheses of the Kapovich–Wise
reduction, gives a non-elementary hyperbolic group without proper subgroups of finite index
(equivalently, without nontrivial finite quotients). -/
theorem exists_no_properFiniteIndex (hfree : FreeProductIntHyperbolic.{0})
    (hOl : OlshanskiiNormalQuotient.{0}) (h : NonRFStatement) :
    ∃ (G : Type) (_ : Group G), IsHyperbolic G ∧ ¬ IsVirtuallyCyclic G ∧
      ∀ H : Subgroup G, H.FiniteIndex → H = ⊤ := by
  have := mt (hyperbolicRF_iff hfree hOl).mpr (not_hyperbolicRF h)
  simp only [NonelementaryHasProperFiniteIndex, not_forall, not_exists, not_and, not_not] at this
  obtain ⟨G, _, hG, hne, hH⟩ := this
  exact ⟨G, inferInstance, hG, hne, hH⟩

end Cayley

end Group
