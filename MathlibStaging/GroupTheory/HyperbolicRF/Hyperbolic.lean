/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Order.Group.Int

/-!
# Hyperbolic groups

We define (Gromov, word-) hyperbolic groups through the Rips condition on *vertex* geodesic
triangles of a Cayley graph.

Fix a subset `S` of a group `G`. The *word distance* `Group.wordDist S g h` is the least length
of a word `s₁ ⋯ sₙ` with every `sᵢ ∈ S ∪ S⁻¹` and `g * s₁ ⋯ sₙ = h`; this is the graph distance
between the vertices `g` and `h` of the Cayley graph `Cay(G, S)` (with the junk value `0` if no
such word exists). A *discrete geodesic* of length `n` (`Group.IsWordGeodesic`) is a map
`p : ℕ → G` with `wordDist S (p i) (p j) = |i - j|` for `i, j ≤ n`; these are exactly the vertex
sequences of the edge-path geodesics of the Cayley graph between vertices. The triangles of
`(G, S)` are `δ`-slim (`Group.SlimTriangles S δ`) if every vertex on one side of a discrete
geodesic triangle is within word distance `δ` of a vertex on one of the two other sides.
Finally `G` is *hyperbolic* (`Group.IsHyperbolic G`) if there are a finite generating set `S` and
`δ : ℕ` such that the triangles of `(G, S)` are `δ`-slim.

## Relation to the usual definition

The usual definition asks for geodesic triangles *of the metric graph* `Cay(G, S)` (with
vertices anywhere, including on edges) to be `δ`-slim. Restricting to triangles whose corners are
vertices and to points that are vertices changes the optimal constant only by a bounded amount
(a point on an edge is within `1/2` of a vertex, and a geodesic between points of edges extends
by at most one edge on each side to a vertex geodesic), so the two notions agree up to changing
`δ` (this is standard and *not* formalised here).

The usual definition asks for *some* finite generating set with `δ`-slim triangles, and is
independent of the choice of the finite generating set, because hyperbolicity of geodesic spaces
is a quasi-isometry invariant (Gromov; see Bridson–Haefliger, *Metric spaces of non-positive
curvature*, III.H.1.9). That theorem is *not* formalised here. Our definition is the usual one,
"some finite generating set with `δ`-slim (vertex) triangles", up to the vertex-versus-metric
triangle difference described above and the independence of the generating set; both are
paper-level facts that are not formalised. In particular a proof of
`∀ G, Group.IsHyperbolic G → ResiduallyFinite G` would, modulo these, answer Gromov's question in
its usual form.

## Main results

* `Group.isHyperbolic_of_finite`: finite groups are hyperbolic.
* `Int.isHyperbolic_multiplicative`: the infinite cyclic group is hyperbolic (triangles are
  `0`-slim for the generator `1`).
-/

@[expose] public section

namespace Group

variable {G : Type*} [Group G]

/-- `l` is a word in the letters `S ∪ S⁻¹`. -/
def IsWord (S : Set G) (l : List G) : Prop :=
  ∀ s ∈ l, s ∈ S ∨ s⁻¹ ∈ S

/-- The word distance between `g` and `h` with respect to `S`: the least length of a word `l`
in the letters `S ∪ S⁻¹` with `g * l.prod = h`, i.e. the distance of the vertices `g` and `h` in
the Cayley graph of `(G, S)`. It is `0` if there is no such word (which does not happen when `S`
generates `G`). -/
noncomputable def wordDist (S : Set G) (g h : G) : ℕ :=
  sInf {n | ∃ l : List G, l.length = n ∧ IsWord S l ∧ g * l.prod = h}

/-- A *discrete geodesic* of length `n` from `p 0` to `p n`: the word distances between the points
`p i` (for `i ≤ n`) are exactly the distances of the indices. -/
def IsWordGeodesic (S : Set G) (p : ℕ → G) (n : ℕ) : Prop :=
  ∀ i ≤ n, ∀ j ≤ n, wordDist S (p i) (p j) = Nat.dist i j

/-- The discrete geodesic triangles of `(G, S)` are `δ`-slim: for discrete geodesics `p`, `q`,
`r` of lengths `a`, `b`, `c` forming a triangle (the end of each is the start of the next), every
point of `p` is within word distance `δ` of a point of `q` or of a point of `r`. -/
def SlimTriangles (S : Set G) (δ : ℕ) : Prop :=
  ∀ (p q r : ℕ → G) (a b c : ℕ), IsWordGeodesic S p a → IsWordGeodesic S q b →
    IsWordGeodesic S r c → p a = q 0 → q b = r 0 → r c = p 0 →
    ∀ i ≤ a, (∃ j ≤ b, wordDist S (p i) (q j) ≤ δ) ∨ (∃ j ≤ c, wordDist S (p i) (r j) ≤ δ)

variable (G) in
/-- A group is *(word-)hyperbolic* if it has a finite generating set `S` for which the discrete
geodesic triangles of the Cayley graph are `δ`-slim for some `δ`. See the module docstring for
the relation to the usual definition. -/
def IsHyperbolic : Prop :=
  ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧ ∃ δ : ℕ, SlimTriangles (S : Set G) δ

theorem wordDist_le {S : Set G} {g h : G} {l : List G} (hl : IsWord S l)
    (hgh : g * l.prod = h) : wordDist S g h ≤ l.length :=
  Nat.sInf_le ⟨l, rfl, hl, hgh⟩

/-- If `S` generates `G`, a word of minimal length realises the word distance. -/
theorem exists_word_length_eq_wordDist {S : Set G} (hS : Subgroup.closure S = ⊤) (g h : G) :
    ∃ l : List G, l.length = wordDist S g h ∧ IsWord S l ∧ g * l.prod = h := by
  suffices hne : ∀ x : G, ∃ l : List G, IsWord S l ∧ l.prod = x by
    obtain ⟨l, hl, hprod⟩ := hne (g⁻¹ * h)
    exact Nat.sInf_mem (s := {n | ∃ l : List G, l.length = n ∧ IsWord S l ∧ g * l.prod = h})
      ⟨l.length, l, rfl, hl, by rw [hprod, mul_inv_cancel_left]⟩
  intro x
  have hx : x ∈ Subgroup.closure S := hS ▸ Subgroup.mem_top x
  induction hx using Subgroup.closure_induction with
  | mem s hs => exact ⟨[s], by simp [IsWord, hs], by simp⟩
  | one => exact ⟨[], by simp [IsWord], by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨l₁, h₁, rfl⟩ := hx
    obtain ⟨l₂, h₂, rfl⟩ := hy
    exact ⟨l₁ ++ l₂, fun s hs ↦ (List.mem_append.mp hs).elim (h₁ s) (h₂ s), by simp⟩
  | inv x _ hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    refine ⟨(l.map (·⁻¹)).reverse, fun s hs ↦ ?_, by simp [List.prod_inv_reverse]⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
    simpa [or_comm] using hl t ht

theorem wordDist_le_one_of_forall_mem {S : Set G} (hS : ∀ g, g ∈ S) (g h : G) :
    wordDist S g h ≤ 1 :=
  wordDist_le (l := [g⁻¹ * h]) (by simp [IsWord, hS]) (by simp)

/-- Finite groups are hyperbolic: with `S = G`, all word distances are at most `1`. -/
theorem isHyperbolic_of_finite [Finite G] : IsHyperbolic G := by
  classical
  have := Fintype.ofFinite G
  refine ⟨Finset.univ, by simp, 1, ?_⟩
  intro p q r a b c _ _ _ _ _ _ i _
  exact .inl ⟨0, Nat.zero_le _, wordDist_le_one_of_forall_mem (by simp) _ _⟩

end Group

namespace Int

open Group

/-- The generating set `{1}` of the infinite cyclic group (written multiplicatively). -/
abbrev oneGen : Set (Multiplicative ℤ) := {Multiplicative.ofAdd 1}

theorem natAbs_toAdd_prod_le {l : List (Multiplicative ℤ)} (hl : IsWord oneGen l) :
    l.prod.toAdd.natAbs ≤ l.length := by
  induction l with
  | nil => simp
  | cons s l ih =>
    have hs : s.toAdd = 1 ∨ s.toAdd = -1 := by
      rcases hl s (by simp) with h | h
      · left; simpa using congrArg Multiplicative.toAdd (Set.mem_singleton_iff.mp h)
      · right
        have := congrArg Multiplicative.toAdd (Set.mem_singleton_iff.mp h)
        simp only [toAdd_inv, toAdd_ofAdd] at this
        omega
    have := ih fun t ht ↦ hl t (List.mem_cons_of_mem s ht)
    simp only [List.prod_cons, toAdd_mul, List.length_cons]
    omega

theorem closure_oneGen : Subgroup.closure oneGen = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have : x = Multiplicative.ofAdd 1 ^ x.toAdd := by
    apply Multiplicative.toAdd.injective; simp
  rw [this]
  exact zpow_mem (Subgroup.subset_closure rfl) _

/-- The word distance in `ℤ` with respect to `{1}` is the absolute value of the difference. -/
theorem wordDist_oneGen (g h : Multiplicative ℤ) :
    wordDist oneGen g h = (h.toAdd - g.toAdd).natAbs := by
  apply le_antisymm
  · set d := h.toAdd - g.toAdd
    have hw : IsWord oneGen
        (List.replicate d.natAbs (Multiplicative.ofAdd (if 0 ≤ d then 1 else -1))) := by
      intro s hs
      rw [List.eq_of_mem_replicate hs]
      split_ifs
      · simp
      · right; simp
    refine (wordDist_le hw ?_).trans (by simp)
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, List.prod_replicate, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul]
    split_ifs with h0
    · simp only [mul_one]; omega
    · simp only [mul_neg, mul_one]; omega
  · obtain ⟨l, hl, hw, hprod⟩ := exists_word_length_eq_wordDist (S := oneGen)
      closure_oneGen g h
    rw [← hl]
    have := natAbs_toAdd_prod_le hw
    have h' : h.toAdd = g.toAdd + l.prod.toAdd := by rw [← hprod]; rfl
    omega

/-- In the infinite cyclic group with generator `1`, discrete geodesic triangles are `0`-slim
(the Cayley graph is the line). -/
theorem slimTriangles_oneGen : SlimTriangles oneGen 0 := by
  intro p q r a b c hp hq hr hpq hqr hrp i hi
  simp only [IsWordGeodesic, wordDist_oneGen] at hp hq hr
  simp only [wordDist_oneGen, nonpos_iff_eq_zero, Int.natAbs_eq_zero]
  -- the corners and the point `v = p i`
  set x := (p 0).toAdd
  set y := (q 0).toAdd
  set z := (r 0).toAdd
  set v := (p i).toAdd
  have hy : (p a).toAdd = y := by rw [hpq]
  have hz : (q b).toAdd = z := by rw [hqr]
  have hx : (r c).toAdd = x := by rw [hrp]
  have h1 := hp i hi 0 (Nat.zero_le _)
  have h2 := hp a le_rfl i hi
  have h3 := hp a le_rfl 0 (Nat.zero_le _)
  have h4 := hq b le_rfl 0 (Nat.zero_le _)
  have h5 := hr c le_rfl 0 (Nat.zero_le _)
  simp only [Nat.dist, hy, hz, hx] at h1 h2 h3 h4 h5
  have hxy : (x ≤ v ∧ v ≤ y) ∨ (y ≤ v ∧ v ≤ x) := by clear h4 h5; omega
  clear h1 h2 h3
  by_cases hvyz : (y ≤ v ∧ v ≤ z) ∨ (z ≤ v ∧ v ≤ y)
  · left
    refine ⟨(v - y).natAbs, by omega, ?_⟩
    have e1 := hq _ (show (v - y).natAbs ≤ b by omega) 0 (Nat.zero_le _)
    have e2 := hq b le_rfl _ (show (v - y).natAbs ≤ b by omega)
    simp only [Nat.dist, hz] at e1 e2
    clear hxy h5
    omega
  · right
    refine ⟨(v - z).natAbs, by omega, ?_⟩
    have e1 := hr _ (show (v - z).natAbs ≤ c by omega) 0 (Nat.zero_le _)
    have e2 := hr c le_rfl _ (show (v - z).natAbs ≤ c by omega)
    simp only [Nat.dist, hx] at e1 e2
    clear h4
    omega

/-- The infinite cyclic group is hyperbolic. -/
theorem isHyperbolic_multiplicative : IsHyperbolic (Multiplicative ℤ) :=
  ⟨{Multiplicative.ofAdd 1}, by simpa using closure_oneGen, 0,
    by simpa using slimTriangles_oneGen⟩

end Int
