/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.GroupTheory.Coxeter.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.GroupTheory.Coxeter.Matrix
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Higher rank odd graphs of Coxeter diagrams

Reimann (née Michael), Santos Rêgo, Schwer and Varghese, *Involutions in Coxeter groups*
(Algebr. Represent. Theory 28 (2025), arXiv 2404.03283), count the conjugacy classes of involutions
of a Coxeter group `W_Γ` by the connected components of the *`k`-odd graphs* `Γ^k` (their
Theorem 1.1):
`cc₂(W_Γ) = ∑ₖ |π₀(Γ^k)|`.
This file sets up the combinatorial side of that formula for a Coxeter matrix `M`, with the
convention of mathlib that the label `0` stands for `∞`.

## Main definitions

* `CoxeterMatrix.component M J i`: the connected component of `i` in the Coxeter graph (edges are
  the labels `≠ 2`) restricted to `J`.
* `CoxeterMatrix.IsSphericalType`, `CoxeterMatrix.IsCentralType`: a set of generators is of one of
  the connected spherical types (`A₁`, `I₂(m)`, `Aₙ`, `Bₙ`, `Dₙ`, `E₆`, `E₇`, `E₈`, `F₄`, `H₃`,
  `H₄`), resp. of one of the types whose longest element is central (`A₁`, `I₂(2m)`, `Bₙ`,
  `D₂ₙ`, `E₇`, `E₈`, `F₄`, `H₃`, `H₄`). These lists are Coxeter's classification of the finite
  irreducible Coxeter groups, resp. the list of their types with nontrivial centre; they are taken
  as definitions here.
* `CoxeterMatrix.IsSpherical M J`, `CoxeterMatrix.IsCentral M J`: every component of `J` is of
  spherical, resp. central, type.
* `CoxeterMatrix.OddAdj M J K`: the odd-adjacency of C4, Definition 3.3, in the unfolded form
  `J = Y ∪ {l}`, `K = Y ∪ {m}` with `m(l, m)` odd and `l`, `m` commuting with all of `Y`. The
  equivalence with the literal definition is `CoxeterMatrix.oddAdj_iff_c4`.
* `CoxeterMatrix.oddGraph M k`: the `k`-odd graph `Γ^k`.
* `CoxeterMatrix.cc2Formula M`: `∑_{k = 1}^{n} |π₀(Γ^k)|`.
* `CoxeterMatrix.CountingFormula`: the statement of C4, Theorem 1.1, that `cc2Formula` is the
  number of conjugacy classes of involutions. It is *not* proved here; results depending on it take
  it as a hypothesis.
-/

@[expose] public section

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

/-! ### Subdiagrams and their components -/

/-- Two distinct generators in `J` are joined in the Coxeter graph of the subdiagram on `J`. -/
def AdjIn (J : Set B) (i j : B) : Prop := i ∈ J ∧ j ∈ J ∧ i ≠ j ∧ M i j ≠ 2

/-- The connected component of `i` in the Coxeter graph of the subdiagram on `J`. -/
def component (J : Set B) (i : B) : Set B := {j | Relation.ReflTransGen (M.AdjIn J) i j}

/-- The Coxeter diagram is irreducible (connected). -/
def IsIrreducible : Prop := ∀ i j, Relation.ReflTransGen (M.AdjIn Set.univ) i j

/-- The subdiagram on `C` is isomorphic to the diagram of the Coxeter matrix `T`: there is an
injection `e` from the generators of `T` onto `C` matching the labels. -/
def IsIso {r : ℕ} (T : CoxeterMatrix (Fin r)) (C : Set B) : Prop :=
  ∃ e : Fin r → B, Function.Injective e ∧ Set.range e = C ∧ ∀ a b, M (e a) (e b) = T a b

/-- `C` is the set of generators of a connected spherical diagram, i.e. of type `A₁`, `I₂(m)`
(`m ≠ ∞`), `Aₙ`, `Bₙ`, `Dₙ`, `E₆`, `E₇`, `E₈`, `F₄`, `H₃` or `H₄`. -/
def IsSphericalType (C : Set B) : Prop :=
  (∃ i, C = {i}) ∨ (∃ i j, i ≠ j ∧ C = {i, j} ∧ M i j ≠ 0) ∨
  (∃ r, 3 ≤ r ∧ (M.IsIso (CoxeterMatrix.A r) C ∨ M.IsIso (CoxeterMatrix.B r) C)) ∨
  (∃ r, 4 ≤ r ∧ M.IsIso (CoxeterMatrix.D r) C) ∨
  M.IsIso E₆ C ∨ M.IsIso E₇ C ∨ M.IsIso E₈ C ∨ M.IsIso F₄ C ∨ M.IsIso H₃ C ∨ M.IsIso H₄ C

/-- `C` is the set of generators of a connected spherical diagram whose longest element is
central, i.e. of type `A₁`, `I₂(2m)` (`m ≥ 2`, this includes `B₂` and `G₂`), `Bₙ` (`n ≥ 3`),
`D₂ₙ` (`n ≥ 2`), `E₇`, `E₈`, `F₄`, `H₃` or `H₄` (C4, Lemma 2.3 and Figure 1). -/
def IsCentralType (C : Set B) : Prop :=
  (∃ i, C = {i}) ∨ (∃ i j, i ≠ j ∧ C = {i, j} ∧ M i j ≠ 0 ∧ M i j ≠ 2 ∧ Even (M i j)) ∨
  (∃ r, 3 ≤ r ∧ M.IsIso (CoxeterMatrix.B r) C) ∨
  (∃ r, 2 ≤ r ∧ M.IsIso (CoxeterMatrix.D (2 * r)) C) ∨
  M.IsIso E₇ C ∨ M.IsIso E₈ C ∨ M.IsIso F₄ C ∨ M.IsIso H₃ C ∨ M.IsIso H₄ C

/-- Every connected component of the subdiagram on `J` is spherical; by Coxeter's classification
this says that the standard parabolic subgroup `W_J` is finite. -/
def IsSpherical (J : Set B) : Prop := ∀ i ∈ J, M.IsSphericalType (M.component J i)

/-- Every connected component of the subdiagram on `J` is of a type with central longest element;
these are the vertices of the higher rank odd graphs. -/
def IsCentral (J : Set B) : Prop := ∀ i ∈ J, M.IsCentralType (M.component J i)

/-! ### Higher rank odd graphs -/

variable [DecidableEq B]

/-- Odd-adjacency of C4, Definition 3.3, unfolded: `J = Y ∪ {l}`, `K = Y ∪ {m}`, the label
`m(l, m)` is odd (in particular finite), and `l` and `m` commute with every element of `Y`. -/
def OddAdj (J K : Finset B) : Prop :=
  ∃ l ∈ J, ∃ m ∈ K, l ∉ K ∧ m ∉ J ∧ J.erase l = K.erase m ∧ Odd (M l m) ∧
    ∀ y ∈ J.erase l, M l y = 2 ∧ M m y = 2

theorem oddAdj_symm {J K : Finset B} (h : M.OddAdj J K) : M.OddAdj K J := by
  obtain ⟨l, hl, m, hm, hlK, hmJ, he, ho, hy⟩ := h
  refine ⟨m, hm, l, hl, hmJ, hlK, he.symm, by rwa [M.symmetric], fun y hy' => ?_⟩
  rw [← he] at hy'
  exact (hy y hy').symm

theorem not_oddAdj_self (J : Finset B) : ¬M.OddAdj J J := by
  rintro ⟨l, hl, m, hm, hlK, -⟩
  exact hlK hl

/-- Odd-adjacency, with the neighbour `K = (J \ {l}) ∪ {m}` made explicit. -/
theorem oddAdj_iff_exists (J K : Finset B) :
    M.OddAdj J K ↔ ∃ l ∈ J, ∃ m ∉ J, K = insert m (J.erase l) ∧ Odd (M l m) ∧
      ∀ y ∈ J.erase l, M l y = 2 ∧ M m y = 2 := by
  constructor
  · rintro ⟨l, hl, m, hm, hlK, hmJ, he, ho, hy⟩
    exact ⟨l, hl, m, hmJ, by rw [he, Finset.insert_erase hm], ho, hy⟩
  · rintro ⟨l, hl, m, hmJ, rfl, ho, hy⟩
    have hlm : l ≠ m := fun h => hmJ (h ▸ hl)
    refine ⟨l, hl, m, Finset.mem_insert_self _ _, by simp [hlm], hmJ, ?_, ho, hy⟩
    rw [Finset.erase_insert (fun h => hmJ (Finset.mem_of_mem_erase h))]

/-- The odd-adjacency of C4, Definition 3.3, written out combinatorially: there are `L`, `L'`,
`X` with
1. `W_J = W_L × W_X` and `W_K = W_{L'} × W_X`, i.e. `J = L ⊔ X`, `K = L' ⊔ X` with all labels
   between `L` (resp. `L'`) and `X` equal to `2`;
2. `W_L ≅ W_{L'} ≅ (ℤ/2)^ℓ` with `ℓ ≥ 1`, i.e. `L` and `L'` are nonempty sets of pairwise
   commuting generators of the same size;
3. `L` and `L'` differ in exactly one generator: `L \ L' = {l}` and `L' \ L = {m}`;
4. the label `m(l, m)` is odd. -/
def C4OddAdj (J K : Finset B) : Prop :=
  ∃ L L' X : Finset B, Disjoint L X ∧ J = L ∪ X ∧ Disjoint L' X ∧ K = L' ∪ X ∧
    (∀ a ∈ L, ∀ x ∈ X, M a x = 2) ∧ (∀ a ∈ L', ∀ x ∈ X, M a x = 2) ∧
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → M a b = 2) ∧ (∀ a ∈ L', ∀ b ∈ L', a ≠ b → M a b = 2) ∧
    ∃ l m, L \ L' = {l} ∧ L' \ L = {m} ∧ Odd (M l m)

/-- The unfolded odd-adjacency `OddAdj` is C4's definition. -/
theorem oddAdj_iff_c4 (J K : Finset B) : M.OddAdj J K ↔ M.C4OddAdj J K := by
  constructor
  · rintro ⟨l, hl, m, hm, hlK, hmJ, he, ho, hy⟩
    have hlm : l ≠ m := fun h => hmJ (h ▸ hl)
    refine ⟨{l}, {m}, J.erase l, by simp, by simp [Finset.insert_erase hl], by simp [hmJ],
      ?_, by simpa using fun x hx => (hy x hx).1, by simpa using fun x hx => (hy x hx).2,
      by simp, by simp, l, m, by simp [hlm], by simp [hlm.symm], ho⟩
    rw [he]; simp [Finset.insert_erase hm]
  · rintro ⟨L, L', X, hLX, rfl, hL'X, rfl, hLx, hL'x, hL, hL', l, m, hl, hm, ho⟩
    have hlL : l ∈ L := (Finset.mem_sdiff.1 (hl ▸ Finset.mem_singleton_self l)).1
    have hlL' : l ∉ L' := (Finset.mem_sdiff.1 (hl ▸ Finset.mem_singleton_self l)).2
    have hmL' : m ∈ L' := (Finset.mem_sdiff.1 (hm ▸ Finset.mem_singleton_self m)).1
    have hmL : m ∉ L := (Finset.mem_sdiff.1 (hm ▸ Finset.mem_singleton_self m)).2
    have hLL' : ∀ y, y ∈ L → y ≠ l → y ∈ L' := fun y hy hyl => by
      by_contra h
      have : y ∈ L \ L' := Finset.mem_sdiff.2 ⟨hy, h⟩
      rw [hl] at this; exact hyl (Finset.mem_singleton.1 this)
    have hL'L : ∀ y, y ∈ L' → y ≠ m → y ∈ L := fun y hy hym => by
      by_contra h
      have : y ∈ L' \ L := Finset.mem_sdiff.2 ⟨hy, h⟩
      rw [hm] at this; exact hym (Finset.mem_singleton.1 this)
    have hlX : l ∉ X := Finset.disjoint_left.1 hLX hlL
    have hmX : m ∉ X := Finset.disjoint_left.1 hL'X hmL'
    refine ⟨l, Finset.mem_union_left _ hlL, m, Finset.mem_union_left _ hmL', ?_, ?_, ?_, ho, ?_⟩
    · simp [hlL', hlX]
    · simp [hmL, hmX]
    · ext y
      simp only [Finset.mem_erase, Finset.mem_union]
      constructor
      · rintro ⟨hyl, hy | hy⟩
        · have := hLL' y hy hyl
          exact ⟨fun h => hmL (h ▸ hy), Or.inl this⟩
        · exact ⟨fun h => hmX (h ▸ hy), Or.inr hy⟩
      · rintro ⟨hym, hy | hy⟩
        · have := hL'L y hy hym
          exact ⟨fun h => hlL' (h ▸ hy), Or.inl this⟩
        · exact ⟨fun h => hlX (h ▸ hy), Or.inr hy⟩
    · intro y hy
      simp only [Finset.mem_erase, Finset.mem_union] at hy
      obtain ⟨hyl, hy | hy⟩ := hy
      · exact ⟨hL l hlL y hy (Ne.symm hyl),
          hL' m hmL' y (hLL' y hy hyl) (fun h => hmL (h ▸ hy))⟩
      · exact ⟨hLx l hlL y hy, hL'x m hmL' y hy⟩

/-- The `k`-odd graph `Γ^k`: its vertices are the `k`-subsets `J` such that `W_J` is spherical with
central longest element, and its edges are given by odd-adjacency. -/
def oddGraph (k : ℕ) : SimpleGraph {J : Finset B // J.card = k ∧ M.IsCentral J} where
  Adj J K := M.OddAdj J.val K.val
  symm := ⟨fun _ _ h => M.oddAdj_symm h⟩
  loopless := ⟨fun J h => M.not_oddAdj_self J.val h⟩

/-- The right hand side `∑_{k=1}^{n} |π₀(Γ^k)|` of the counting formula of C4, Theorem 1.1. -/
noncomputable def cc2Formula [Fintype B] : ℕ :=
  ∑ k ∈ Finset.Icc 1 (Fintype.card B), Nat.card (M.oddGraph k).ConnectedComponent

/-! ### The link with the Coxeter group -/

/-- The number of conjugacy classes of involutions of the Coxeter group `W` of `M`. -/
noncomputable def involutionClassCount : ℕ :=
  Nat.card {c : ConjClasses M.Group // ∃ g : M.Group, ConjClasses.mk g = c ∧ orderOf g = 2}

/-- The statement of Theorem 1.1 of Reimann (née Michael), Santos Rêgo, Schwer, Varghese,
*Involutions in Coxeter groups* (arXiv 2404.03283): for every Coxeter system of finite rank, the
number of conjugacy classes of involutions is `∑ₖ |π₀(Γ^k)|`. This is **not** proved here; it is
the one external input of the results on involution classes, which take it as a hypothesis. -/
def CountingFormula : Prop :=
  ∀ (n : ℕ) (M : CoxeterMatrix (Fin n)), M.involutionClassCount = M.cc2Formula

end CoxeterMatrix
