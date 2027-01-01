/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.GroupTheory.Braid.JeongCriterion

/-!
# A verified checker for Jeong's criterion

Evaluating the definitions of `MathlibStaging.GroupTheory.Braid.JeongCriterion` directly on all
chains of `𝒩𝒞𝒫ₙ` is far too slow for the kernel. This file provides a certificate format
`Braid.Jeong.Check.Data` and a proof that a certificate passing the Boolean checks
`Data.Valid` and `Data.checkAll` implies `Braid.Jeong.Criterion n`
(`Braid.Jeong.Check.Data.criterion`).

A certificate lists the elements of `𝒩𝒞𝒫ₙ` and, for each, its relation bitmask, rank, blocks,
universality, the indices of the elements below and above it, and the index of its dual. It also
contains a lookup table for crossing blocks and a list `mins` of vectors `(C'_i)_i` such that
every maximal chain `C` has `C'_i ⊇ m_i` for some `m ∈ mins`. `Data.Valid` checks all these
tables against the definitions. `Data.checkAll` runs through all chains of `𝒩𝒞𝒫ₙ` (by a
depth-first search along the tables) and checks, for each chain `F`, that `F` or `F*` violates one
of Conditions I–IV. Conditions III and IV are checked in a form that is only *necessary* for them
(`Data.condIII_of`, `Data.condIV_of`), which suffices for the criterion.
-/

@[expose] public section

namespace Braid.Jeong.Check

open Braid.NCP

/-! ### Bitmask order -/

/-- The strict inclusion `a ⊊ b` of bitmasks; `lt n P Q = ltRel (rel n P) (rel n Q)`. -/
def ltRel (a b : ℕ) : Bool := a &&& b == a && !(b &&& a == b)

theorem ltRel_irrefl (a : ℕ) : ltRel a a = false := by simp [ltRel]

theorem ltRel_trans {a b c : ℕ} (h₁ : ltRel a b = true) (h₂ : ltRel b c = true) :
    ltRel a c = true := by
  simp only [ltRel, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at *
  refine ⟨?_, fun h => h₁.2 ?_⟩
  · rw [← h₁.1, Nat.and_assoc, h₂.1]
  · calc b &&& a = (b &&& c) &&& a := by rw [h₂.1]
      _ = b := by rw [Nat.and_assoc, h, h₂.1]

theorem lt_eq_ltRel (n : ℕ) (a b : List ℕ) : lt n a b = ltRel (rel n a) (rel n b) := rfl

/-- The gaps of an index chain. -/
def gapsI (F : List ℕ) : List (Option ℕ × Option ℕ) :=
  (none :: F.map some).zip (F.map some ++ [none])

/-- `SliceChecks l p a [b₁, …, bₘ]`: `p` holds on the slices `[a, b₁)`, `[b₁, b₂)`, …,
`[bₘ, ∞)` of `l`. This lets a long check be split into several kernel computations. -/
def SliceChecks {α : Type*} (l : List α) (p : α → Bool) : ℕ → List ℕ → Prop
  | a, [] => (l.drop a).all p = true
  | a, b :: bs => ((l.drop a).take (b - a)).all p = true ∧ SliceChecks l p b bs

theorem all_drop_of_sliceChecks {α : Type*} {l : List α} {p : α → Bool} :
    ∀ {a : ℕ} {bs : List ℕ}, SliceChecks l p a bs → (l.drop a).all p = true
  | a, [], h => h
  | a, b :: bs, h => by
    have ih := all_drop_of_sliceChecks h.2
    rw [← List.take_append_drop (b - a) (l.drop a), List.all_append, h.1, Bool.true_and,
      List.drop_drop]
    rw [List.all_eq_true] at ih ⊢
    intro x hx
    rcases le_total a b with hab | hab
    · rw [show a + (b - a) = b by omega] at hx; exact ih x hx
    · rw [show a + (b - a) = b + (a - b) by omega, ← List.drop_drop] at hx
      exact ih x (List.mem_of_mem_drop hx)

/-! ### Certificates -/

/-- The data recorded for one element of `𝒩𝒞𝒫ₙ`. -/
structure Info where
  /-- The relation bitmask `Braid.NCP.rel`. -/
  rel : ℕ
  /-- The rank. -/
  rank : ℕ
  /-- Whether the element is universal. -/
  univ : Bool
  /-- The blocks. -/
  blocks : List ℕ
  /-- The indices of the elements strictly below. -/
  down : List ℕ
  /-- The indices of the elements strictly above. -/
  up : List ℕ
  /-- The index of the dual element. -/
  dual : ℕ
deriving Inhabited

/-- A certificate for Jeong's criterion. -/
structure Data where
  /-- The number of points. -/
  n : ℕ
  /-- The elements of `𝒩𝒞𝒫ₙ`. -/
  elems : List (List ℕ)
  /-- The data of the elements, in the same order. -/
  info : List Info
  /-- Bit `σ * 2 ^ n + τ` is set iff the blocks `σ` and `τ` cross. -/
  crossTab : ℕ
  /-- Vectors `(m_i)_{i < n}` such that every maximal chain `C` has `m_i ⊆ C'_i` for some `m`. -/
  mins : List (List ℕ)

namespace Data

variable (D : Data)

/-- The number of elements. -/
def N : ℕ := D.elems.length

/-- The element with index `k`. -/
def E (k : ℕ) : List ℕ := D.elems.getD k []

/-- The data of the element with index `k`. -/
def I (k : ℕ) : Info := D.info.getD k default

/-- The strict order on indices. -/
def ltI (j k : ℕ) : Bool := ltRel (D.I j).rel (D.I k).rel

/-- Crossing of elements, by the lookup table. -/
def crossI (p q : ℕ) : Bool :=
  (D.I p).blocks.any fun σ => (D.I q).blocks.any fun τ => D.crossTab.testBit (σ * 2 ^ D.n + τ)

/-- Condition I on an index chain. -/
def condIF (F : List ℕ) : Bool :=
  (List.range' 1 (D.n - 3)).any fun r =>
    !(F.any fun k => (D.I k).rank == r) && !(F.any fun k => (D.I k).rank == r + 1)

/-- Condition II on an index chain. -/
def condIIF (F : List ℕ) : Bool := F.any fun k => !(D.I k).univ

/-- `F'_i` on an index chain. -/
def fNbrF (F : List ℕ) (i : ℕ) : ℕ :=
  ((F.flatMap fun k => (D.I k).blocks).filter (·.testBit i)).foldl
    (fun b s => if card D.n s < card D.n b then s else b) (2 ^ D.n - 1) &&&
    (2 ^ ((i + D.n - 1) % D.n) ||| 2 ^ ((i + 1) % D.n))

/-- A necessary condition for Condition IV: `F'_i ∩ m_i = ∅` for some `m ∈ mins`. -/
def condIVF (F : List ℕ) : Bool :=
  D.mins.any fun m => (List.range D.n).all fun i => D.fNbrF F i &&& m.getD i 0 == 0

/-- The indices of the elements in a gap. -/
def gapElems : Option ℕ × Option ℕ → List ℕ
  | (none, none) => List.range D.N
  | (none, some k) => (D.I k).down
  | (some j, none) => (D.I j).up
  | (some j, some k) => (D.I k).down.filter (D.ltI j ·)

/-- Condition III on an index chain. -/
def condIIIF (F : List ℕ) : Bool :=
  (gapsI F).any fun g => (D.gapElems g).any fun p => (D.gapElems g).any fun q => D.crossI p q

/-- The necessary conditions for I–IV together. -/
def condsF (F : List ℕ) : Bool := D.condIF F && D.condIIF F && D.condIVF F && D.condIIIF F

/-- The dual of an index chain. -/
def dualF (F : List ℕ) : List ℕ := (F.map fun k => (D.I k).dual).reverse

/-- The index chain `F` has ranks `1, 2, …, n - 2`. -/
def saturated (F : List ℕ) : Bool :=
  (F.map fun k => (D.I k).rank).head? == some 1 &&
    (F.map fun k => (D.I k).rank).getLast? == some (D.n - 2) &&
    decide ((F.map fun k => (D.I k).rank).IsChain fun a b => b = a + 1)

/-- The vector `m` is dominated by `(C'_i)_i`. -/
def dominated (C : List ℕ) (m : List ℕ) : Bool :=
  (List.range D.n).all fun i => m.getD i 0 &&& D.fNbrF C i == m.getD i 0

/-- The check for one chain: `F` or `F*` violates one of the conditions, and, if `F` is
maximal, it dominates some element of `mins`. -/
def checkChain (F : List ℕ) : Bool :=
  (!D.condsF F || !D.condsF (D.dualF F)) && (!D.saturated F || D.mins.any (D.dominated F))

/-- Depth-first search through the chains ending in `L`, extending them downwards. -/
def dfs (p : List ℕ → Bool) : ℕ → List ℕ → Bool
  | 0, L => p L
  | f + 1, L => p L && match L with
    | [] => true
    | x :: _ => (D.I x).down.all fun y => dfs p f (y :: L)

/-- `p` holds for all chains of `𝒩𝒞𝒫ₙ`, if the tables are correct. -/
def allChains (p : List ℕ → Bool) : Bool := (List.range D.N).all fun x => D.dfs p D.n [x]

/-- The check of all chains. -/
def checkAll : Bool := D.allChains D.checkChain

/-- The pairs `(x, y)` of indices with `y < x`. -/
def allPairs : List (ℕ × ℕ) := (List.range D.N).flatMap fun x => (D.I x).down.map fun y => (x, y)

/-- The check of the chains whose two greatest elements are `y < x`. -/
def checkPair (xy : ℕ × ℕ) : Bool := D.dfs D.checkChain (D.n - 1) [xy.2, xy.1]

/-- The check of the chains with one element. -/
def checkTops : Bool := (List.range D.N).all fun x => D.checkChain [x]

/-- The table of crossing blocks is correct. -/
def crossTabValid : Bool :=
  (List.range (2 ^ D.n)).all fun σ => (List.range (2 ^ D.n)).all fun τ =>
    D.crossTab.testBit (σ * 2 ^ D.n + τ) == blocksCross D.n σ τ

/-- The per-element data is correct, except for `down` and `up`. -/
def infoValid : Bool :=
  (D.elems.zip D.info).all fun (e, I) =>
    I.rel == rel D.n e && I.rank == rank D.n e && I.univ == isUniversal D.n e &&
      I.blocks == blocks D.n e && decide (I.dual < D.N) && dual D.n e == D.E I.dual &&
      I.blocks.all (decide <| · < 2 ^ D.n) && decide (1 ≤ I.rank) && decide (I.rank ≤ D.n - 2)

/-- The lists `down` and `up` are correct. -/
def orderValid : Bool :=
  D.info.zipIdx.all fun (I, _) =>
    I.down == ((D.info.zipIdx.filter fun (J, _) => ltRel J.rel I.rel).map (·.2)) &&
      I.up == ((D.info.zipIdx.filter fun (J, _) => ltRel I.rel J.rel).map (·.2))

/-- Facts about ranks: they increase strictly, and `𝒩𝒞𝒫ₙ` is graded. -/
def rankValid : Bool :=
  D.info.zipIdx.all fun (I, k) =>
    I.up.all (fun j => decide (I.rank < (D.I j).rank)) &&
      (!decide (2 ≤ I.rank) || !I.down.isEmpty) &&
      (!decide (I.rank + 3 ≤ D.n) || !I.up.isEmpty) &&
      I.up.all fun j => !decide (I.rank + 2 ≤ (D.I j).rank) || (D.I j).down.any (D.ltI k ·)

/-- All tables of the certificate are correct. -/
def Valid : Bool :=
  ncInner D.n == D.elems && D.info.length == D.N && D.infoValid && D.orderValid &&
    D.rankValid && D.crossTabValid


/-! ### Soundness: the tables -/

section Soundness

variable {D}

theorem E_eq {k : ℕ} (hk : k < D.N) : D.E k = D.elems[k] := by
  simp [E, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

theorem info_length (hv : D.Valid = true) : D.info.length = D.N := by
  simp only [Valid, Bool.and_eq_true, beq_iff_eq] at hv
  exact hv.1.1.1.1.2

theorem I_eq (hv : D.Valid = true) {k : ℕ} (hk : k < D.N) :
    D.I k = D.info[k]'(by rw [info_length hv]; exact hk) := by
  rw [I, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]
  rfl

theorem ncInner_eq (hv : D.Valid = true) : ncInner D.n = D.elems := by
  simp only [Valid, Bool.and_eq_true, beq_iff_eq] at hv
  exact hv.1.1.1.1.1

theorem mem_ncInner (hv : D.Valid = true) {x : List ℕ} :
    x ∈ ncInner D.n ↔ ∃ k < D.N, D.E k = x := by
  rw [ncInner_eq hv, List.mem_iff_getElem]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, E_eq hk⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, (E_eq hk).symm⟩

theorem E_mem (hv : D.Valid = true) {k : ℕ} (hk : k < D.N) : D.E k ∈ ncInner D.n :=
  (mem_ncInner hv).2 ⟨k, hk, rfl⟩

/-- The facts recorded by `infoValid` for one element. -/
theorem info_spec (hv : D.Valid = true) {k : ℕ} (hk : k < D.N) :
    (D.I k).rel = rel D.n (D.E k) ∧ (D.I k).rank = rank D.n (D.E k) ∧
      (D.I k).univ = isUniversal D.n (D.E k) ∧ (D.I k).blocks = blocks D.n (D.E k) ∧
      (D.I k).dual < D.N ∧ dual D.n (D.E k) = D.E (D.I k).dual ∧
      (∀ σ ∈ (D.I k).blocks, σ < 2 ^ D.n) ∧ 1 ≤ (D.I k).rank ∧ (D.I k).rank ≤ D.n - 2 := by
  have h := hv
  simp only [Valid, Bool.and_eq_true] at h
  have h' := h.1.1.1.2
  simp only [infoValid, List.all_eq_true] at h'
  have hk' : k < D.info.length := by rw [info_length hv]; exact hk
  have hk'' : k < D.elems.length := hk
  have hz : (D.elems[k], D.info[k]) ∈ D.elems.zip D.info := by
    rw [List.mem_iff_getElem]
    exact ⟨k, by simp only [List.length_zip]; omega, by simp⟩
  have := h' _ hz
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at this
  rw [E_eq hk, I_eq hv hk]
  exact ⟨this.1.1.1.1.1.1.1.1, this.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.2, this.1.1.1.1.1.2,
    this.1.1.1.1.2, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩

theorem lt_E (hv : D.Valid = true) {j k : ℕ} (hj : j < D.N) (hk : k < D.N) :
    lt D.n (D.E j) (D.E k) = D.ltI j k := by
  rw [lt_eq_ltRel, ltI, (info_spec hv hj).1, (info_spec hv hk).1]

theorem ltI_irrefl (j : ℕ) : D.ltI j j = false := ltRel_irrefl _

theorem ltI_trans {a b c : ℕ} (h₁ : D.ltI a b = true) (h₂ : D.ltI b c = true) :
    D.ltI a c = true := ltRel_trans h₁ h₂

theorem mem_filter_zipIdx {p : Info × ℕ → Bool} {j : ℕ} :
    j ∈ (D.info.zipIdx.filter p).map (·.2) ↔
      ∃ h : j < D.info.length, p (D.info[j], j) = true := by
  simp only [List.mem_map, List.mem_filter, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨J, i⟩, ⟨h1, h2⟩, rfl⟩
    simp only [List.getElem?_eq_some_iff] at h1
    obtain ⟨hi, rfl⟩ := h1
    exact ⟨hi, h2⟩
  · rintro ⟨hj, h⟩
    exact ⟨(D.info[j], j), ⟨by simp [hj], h⟩, rfl⟩

theorem order_spec (hv : D.Valid = true) {k : ℕ} (hk : k < D.N) :
    (∀ j, j ∈ (D.I k).down ↔ j < D.N ∧ D.ltI j k = true) ∧
      (∀ j, j ∈ (D.I k).up ↔ j < D.N ∧ D.ltI k j = true) := by
  have h := hv
  simp only [Valid, Bool.and_eq_true] at h
  have h' := h.1.1.2
  simp only [orderValid, List.all_eq_true] at h'
  have hk' : k < D.info.length := by rw [info_length hv]; exact hk
  have hz : (D.info[k], k) ∈ D.info.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]; simp [hk']
  have := h' _ hz
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  rw [I_eq hv hk, this.1, this.2]
  refine ⟨fun j => ?_, fun j => ?_⟩ <;> rw [mem_filter_zipIdx] <;>
    constructor <;> rintro ⟨hj, h⟩
  · have hj' : j < D.N := by rwa [info_length hv] at hj
    exact ⟨hj', by rw [ltI, I_eq hv hj', I_eq hv hk]; exact h⟩
  · exact ⟨by rw [info_length hv]; exact hj, by rwa [ltI, I_eq hv hj, I_eq hv hk] at h⟩
  · have hj' : j < D.N := by rwa [info_length hv] at hj
    exact ⟨hj', by rw [ltI, I_eq hv hj', I_eq hv hk]; exact h⟩
  · exact ⟨by rw [info_length hv]; exact hj, by rwa [ltI, I_eq hv hj, I_eq hv hk] at h⟩

/-- The facts recorded by `rankValid` for one element. -/
theorem rank_spec (hv : D.Valid = true) {k : ℕ} (hk : k < D.N) :
    (∀ j ∈ (D.I k).up, (D.I k).rank < (D.I j).rank) ∧
      (2 ≤ (D.I k).rank → (D.I k).down ≠ []) ∧ ((D.I k).rank + 3 ≤ D.n → (D.I k).up ≠ []) ∧
      ∀ j ∈ (D.I k).up, (D.I k).rank + 2 ≤ (D.I j).rank → ∃ z ∈ (D.I j).down, D.ltI k z = true := by
  have h := hv
  simp only [Valid, Bool.and_eq_true] at h
  have h' := h.1.2
  simp only [rankValid, List.all_eq_true] at h'
  have hk' : k < D.info.length := by rw [info_length hv]; exact hk
  have hz : (D.info[k], k) ∈ D.info.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]; simp [hk']
  have := h' _ hz
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, List.isEmpty_eq_false_iff, List.any_eq_true]
    at this
  rw [I_eq hv hk]
  refine ⟨this.1.1.1, fun h2 => this.1.1.2.resolve_left (by omega),
    fun h3 => this.1.2.resolve_left (by omega), fun j hj hr => (this.2 j hj).resolve_left
      (by omega)⟩

theorem crossTab_spec (hv : D.Valid = true) {σ τ : ℕ} (hσ : σ < 2 ^ D.n) (hτ : τ < 2 ^ D.n) :
    D.crossTab.testBit (σ * 2 ^ D.n + τ) = blocksCross D.n σ τ := by
  have h := hv
  simp only [Valid, Bool.and_eq_true] at h
  have h' := h.2
  simp only [crossTabValid, List.all_eq_true, List.mem_range, beq_iff_eq] at h'
  exact h' σ hσ τ hτ

end Soundness

/-! ### Soundness: the depth-first search -/

section DFS

variable {D}

theorem dfs_self {p : List ℕ → Bool} {f : ℕ} {L : List ℕ} (h : D.dfs p f L = true) :
    p L = true := by
  cases f <;> simp_all [dfs]

theorem dfs_complete (hv : D.Valid = true) (p : List ℕ → Bool) :
    ∀ (R : List ℕ) (f x : ℕ) (L : List ℕ), x < D.N → D.dfs p f (x :: L) = true →
      (R.reverse ++ x :: L).IsChain (fun a b => D.ltI a b = true) → (∀ y ∈ R, y < D.N) →
      R.length ≤ f → p (R.reverse ++ x :: L) = true := by
  intro R
  induction R with
  | nil => intro f x L _ h _ _ _; simpa using dfs_self h
  | cons y R ih =>
    intro f x L hx h hc hR hl
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hl; omega⟩
    have hc' : (R.reverse ++ y :: x :: L).IsChain (fun a b => D.ltI a b = true) := by
      simpa using hc
    have hyx : D.ltI y x = true :=
      List.isChain_iff_forall_rel_of_append_cons_cons.1 hc' (l₁ := R.reverse) (l₂ := L) rfl
    have hy : y < D.N := hR y (by simp)
    have hdown : y ∈ (D.I x).down := ((order_spec hv hx).1 y).2 ⟨hy, hyx⟩
    simp only [dfs, Bool.and_eq_true, List.all_eq_true] at h
    have := ih f y (x :: L) hy (h.2 y hdown) hc' (fun z hz => hR z (by simp [hz]))
      (by simp at hl; omega)
    simpa using this

theorem length_le_of_isChain {f : ℕ → ℕ} {B : ℕ} :
    ∀ (a : ℕ) (l : List ℕ), (a :: l).IsChain (fun x y => f x < f y) →
      (∀ x ∈ a :: l, f x ≤ B) → (a :: l).length + f a ≤ B + 1 := by
  intro a l
  induction l generalizing a with
  | nil => intro _ h; have := h a (by simp); simp; omega
  | cons b l ih =>
    intro hc hB
    rw [List.isChain_cons_cons] at hc
    have := ih b hc.2 (fun x hx => hB x (by simp_all))
    simp only [List.length_cons] at this ⊢
    omega

theorem rank_lt (hv : D.Valid = true) {j k : ℕ} (hj : j < D.N) (hk : k < D.N)
    (h : D.ltI j k = true) : (D.I j).rank < (D.I k).rank :=
  (rank_spec hv hj).1 k (((order_spec hv hj).2 k).2 ⟨hk, h⟩)

/-- `p` holds for every chain of indices. -/
theorem of_dfs (hv : D.Valid = true) {p : List ℕ → Bool}
    (hc : ∀ x < D.N, D.dfs p D.n [x] = true) {F : List ℕ} (hF : F ≠ [])
    (hN : ∀ k ∈ F, k < D.N) (hch : F.IsChain fun a b => D.ltI a b = true) : p F = true := by
  obtain ⟨R, x, rfl⟩ : ∃ (R : List ℕ) (x : ℕ), F = R.reverse ++ [x] := by
    obtain ⟨G, x, rfl⟩ := List.eq_nil_or_concat F |>.resolve_left hF
    exact ⟨G.reverse, x, by simp⟩
  have hx : x < D.N := hN x (by simp)
  have hlen : (R.reverse ++ [x]).length ≤ D.n - 2 + 1 := by
    obtain ⟨a, l, hal⟩ : ∃ a l, R.reverse ++ [x] = a :: l := by
      cases h : R.reverse with
      | nil => exact ⟨x, [], by simp⟩
      | cons a l => exact ⟨a, l ++ [x], by simp⟩
    rw [hal] at hN hch ⊢
    have := length_le_of_isChain (f := fun k => (D.I k).rank) (B := D.n - 2) a l
      (by
        refine (List.isChain_iff_forall_rel_of_append_cons_cons.2 fun a' b l₁ l₂ he => ?_)
        have := List.isChain_iff_forall_rel_of_append_cons_cons.1 hch he
        exact rank_lt hv (hN a' (by rw [he]; simp)) (hN b (by rw [he]; simp)) this)
      (fun y hy => (info_spec hv (hN y hy)).2.2.2.2.2.2.2.2)
    omega
  exact dfs_complete hv p R D.n x [] hx (hc x hx) hch (fun y hy => hN y (by simp [hy]))
    (by simp at hlen ⊢; omega)

end DFS

/-! ### Soundness: the conditions -/

section Conditions

variable {D}

theorem any_congr' {α : Type*} {l : List α} {p q : α → Bool} (h : ∀ x ∈ l, p x = q x) :
    l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.any_cons, h a (by simp), ih fun x hx => h x (by simp [hx])]

theorem flatMap_congr' {α β : Type*} {l : List α} {f g : α → List β} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [h a (by simp), ih fun x hx => h x (by simp [hx])]

theorem exists_idx (hv : D.Valid = true) :
    ∀ {F : List (List ℕ)}, (∀ x ∈ F, x ∈ ncInner D.n) →
      ∃ G : List ℕ, F = G.map D.E ∧ ∀ k ∈ G, k < D.N
  | [], _ => ⟨[], rfl, by simp⟩
  | x :: F, h => by
    obtain ⟨k, hk, rfl⟩ := (mem_ncInner hv).1 (h x (by simp))
    obtain ⟨G, hFG, hG⟩ := exists_idx hv (F := F) (fun y hy => h y (List.mem_cons_of_mem _ hy))
    subst hFG
    exact ⟨k :: G, rfl, by simp_all⟩

theorem isChain_map_E (hv : D.Valid = true) :
    ∀ {G : List ℕ}, (∀ k ∈ G, k < D.N) →
      ((G.map D.E).IsChain (fun x y => lt D.n x y = true) ↔
        G.IsChain (fun a b => D.ltI a b = true))
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: G, h => by
    simp only [List.map_cons, List.isChain_cons_cons]
    rw [lt_E hv (h a (by simp)) (h b (by simp))]
    rw [← List.map_cons, isChain_map_E hv (fun k hk => h k (List.mem_cons_of_mem _ hk))]

theorem condI_eq (hv : D.Valid = true) {G : List ℕ} (hG : ∀ k ∈ G, k < D.N) :
    condI D.n (G.map D.E) = D.condIF G := by
  have key : ∀ r, (G.any fun x => rank D.n (D.E x) == r) = G.any fun k => (D.I k).rank == r :=
    fun r => any_congr' fun k hk => by rw [(info_spec hv (hG k hk)).2.1]
  simp only [condI, condIF, List.any_map, Function.comp_def, key]

theorem condII_eq (hv : D.Valid = true) {G : List ℕ} (hG : ∀ k ∈ G, k < D.N) :
    condII D.n (G.map D.E) = D.condIIF G := by
  simp only [condII, condIIF, List.any_map, Function.comp_def]
  exact any_congr' fun k hk => by rw [(info_spec hv (hG k hk)).2.2.1]

theorem fNbr_eq (hv : D.Valid = true) {G : List ℕ} (hG : ∀ k ∈ G, k < D.N) (i : ℕ) :
    fNbr D.n (G.map D.E) i = D.fNbrF G i := by
  simp only [fNbr, fBlock, fNbrF, List.flatMap_map]
  rw [flatMap_congr' (g := fun k => (D.I k).blocks) fun k hk =>
    (info_spec hv (hG k hk)).2.2.2.1.symm]

theorem dualChain_eq (hv : D.Valid = true) {G : List ℕ} (hG : ∀ k ∈ G, k < D.N) :
    dualChain D.n (G.map D.E) = (D.dualF G).map D.E ∧ ∀ k ∈ D.dualF G, k < D.N := by
  constructor
  · simp only [dualChain, dualF, List.map_reverse, List.map_map]
    congr 1
    exact List.map_congr_left fun k hk => (info_spec hv (hG k hk)).2.2.2.2.2.1
  · simp only [dualF, List.mem_reverse, List.mem_map]
    rintro _ ⟨k, hk, rfl⟩
    exact (info_spec hv (hG k hk)).2.2.2.2.1

theorem crosses_E (hv : D.Valid = true) {p q : ℕ} (hp : p < D.N) (hq : q < D.N) :
    crosses D.n (D.E p) (D.E q) = D.crossI p q := by
  rw [crosses, crossI, ← (info_spec hv hp).2.2.2.1, ← (info_spec hv hq).2.2.2.1]
  refine any_congr' fun σ hσ => any_congr' fun τ hτ => ?_
  rw [crossTab_spec hv ((info_spec hv hp).2.2.2.2.2.2.1 σ hσ)
    ((info_spec hv hq).2.2.2.2.2.2.1 τ hτ)]

theorem gaps_map (G : List ℕ) (E : ℕ → List ℕ) :
    gaps (G.map E) = (gapsI G).map fun g => (g.1.map E, g.2.map E) := by
  simp only [gaps, gapsI]
  have h1 : (none :: (G.map E).map some) = (none :: G.map some).map (Option.map E) := by simp
  have h2 : ((G.map E).map some ++ [none]) = (G.map some ++ [none]).map (Option.map E) := by simp
  rw [h1, h2, List.zip_map]
  rfl

theorem mem_gapElems (hv : D.Valid = true) {g : Option ℕ × Option ℕ}
    (hg : ∀ j, g.1 = some j ∨ g.2 = some j → j < D.N) {p : ℕ} (hp : p < D.N)
    (h : inGap D.n (g.1.map D.E, g.2.map D.E) (D.E p) = true) : p ∈ D.gapElems g := by
  obtain ⟨g1, g2⟩ := g
  cases g1 with
  | none =>
    cases g2 with
    | none => simpa [gapElems] using hp
    | some k =>
      have hk := hg k (by simp)
      simp only [inGap, Option.map_some, Option.map_none, Bool.true_and] at h
      exact ((order_spec hv hk).1 p).2 ⟨hp, by rwa [lt_E hv hp hk] at h⟩
  | some j =>
    have hj := hg j (by simp)
    cases g2 with
    | none =>
      simp only [inGap, Option.map_some, Option.map_none, Bool.and_true] at h
      exact ((order_spec hv hj).2 p).2 ⟨hp, by rwa [lt_E hv hj hp] at h⟩
    | some k =>
      have hk := hg k (by simp)
      simp only [inGap, Option.map_some, Bool.and_eq_true] at h
      simp only [gapElems, List.mem_filter]
      exact ⟨((order_spec hv hk).1 p).2 ⟨hp, by rw [← lt_E hv hp hk]; exact h.2⟩,
        by rw [← lt_E hv hj hp]; exact h.1⟩

/-- Condition III implies its index version. -/
theorem condIII_of (hv : D.Valid = true) {G : List ℕ} (hG : ∀ k ∈ G, k < D.N)
    (h : condIII D.n (G.map D.E) = true) : D.condIIIF G = true := by
  simp only [condIII, gaps_map, List.any_map, Function.comp_def, List.any_eq_true,
    Bool.and_eq_true] at h
  obtain ⟨g, hg, P, hP, Q, hQ, ⟨hgP, hgQ⟩, hc⟩ := h
  obtain ⟨p, hp, rfl⟩ := (mem_ncInner hv).1 hP
  obtain ⟨q, hq, rfl⟩ := (mem_ncInner hv).1 hQ
  have hgN : ∀ j, g.1 = some j ∨ g.2 = some j → j < D.N := by
    intro j hj
    have := List.of_mem_zip hg
    rcases hj with hj | hj
    · rw [hj] at this; simpa using hG j (by simpa using this.1)
    · rw [hj] at this; simpa using hG j (by simpa using this.2)
  simp only [condIIIF, List.any_eq_true]
  exact ⟨g, hg, p, mem_gapElems hv hgN hp hgP, q, mem_gapElems hv hgN hq hgQ,
    by rwa [crosses_E hv hp hq] at hc⟩

end Conditions

/-! ### Soundness: maximal chains and the main theorem -/

section Main

variable {D}

instance : Trans (fun a b => D.ltI a b = true) (fun a b => D.ltI a b = true)
    (fun a b => D.ltI a b = true) := ⟨ltI_trans⟩

theorem ltI_eq_false_of_E_eq (hv : D.Valid = true) {y c : ℕ} (hy : y < D.N) (hc : c < D.N)
    (h : D.E y = D.E c) : D.ltI y c = false ∧ D.ltI c y = false := by
  have : (D.I y).rel = (D.I c).rel := by
    rw [(info_spec hv hy).1, (info_spec hv hc).1, h]
  simp [ltI, this, ltRel_irrefl]

/-- No element can be added to a maximal chain. -/
theorem not_comparable_all (hv : D.Valid = true) {Ci : List ℕ} (hN : ∀ k ∈ Ci, k < D.N)
    (hmax : IsMaximalChain D.n (Ci.map D.E)) {y : ℕ} (hy : y < D.N)
    (hcomp : ∀ c ∈ Ci, D.ltI y c = true ∨ D.ltI c y = true) : False := by
  by_cases hyC : D.E y ∈ Ci.map D.E
  · obtain ⟨c, hc, he⟩ := List.mem_map.1 hyC
    have := ltI_eq_false_of_E_eq hv hy (hN c hc) he.symm
    rcases hcomp c hc with h | h <;> simp_all
  · obtain ⟨z, hz, h1, h2⟩ := hmax.2 _ (E_mem hv hy) hyC
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hz
    rw [lt_E hv hy (hN c hc)] at h1
    rw [lt_E hv (hN c hc) hy] at h2
    rcases hcomp c hc with h | h <;> simp_all

theorem saturated_of_maximal (hv : D.Valid = true) {Ci : List ℕ} (hN : ∀ k ∈ Ci, k < D.N)
    (hmax : IsMaximalChain D.n (Ci.map D.E)) : D.saturated Ci = true := by
  have hne : Ci ≠ [] := by
    intro h; apply hmax.1.1; simp [h]
  have hch : Ci.IsChain fun a b => D.ltI a b = true := (isChain_map_E hv hN).1 hmax.1.2.2
  have hpw : Ci.Pairwise fun a b => D.ltI a b = true := List.isChain_iff_pairwise.1 hch
  have hrk : ∀ k ∈ Ci, 1 ≤ (D.I k).rank ∧ (D.I k).rank ≤ D.n - 2 := fun k hk =>
    ⟨(info_spec hv (hN k hk)).2.2.2.2.2.2.2.1, (info_spec hv (hN k hk)).2.2.2.2.2.2.2.2⟩
  -- the least element has rank `1`
  have hhead : ∀ a l, Ci = a :: l → (D.I a).rank = 1 := by
    intro a l he
    have ha : a < D.N := hN a (by simp [he])
    by_contra hne1
    have h2 : 2 ≤ (D.I a).rank := by have := hrk a (by simp [he]); omega
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ ((rank_spec hv ha).2.1 h2)
    obtain ⟨hyN, hya⟩ := ((order_spec hv ha).1 y).1 hy
    refine not_comparable_all hv hN hmax hyN fun c hc => Or.inl ?_
    rw [he] at hc hpw
    rcases List.mem_cons.1 hc with rfl | hc
    · exact hya
    · exact ltI_trans hya (List.rel_of_pairwise_cons hpw hc)
  -- the greatest element has rank `n - 2`
  have hlast : ∀ l b, Ci = l ++ [b] → (D.I b).rank = D.n - 2 := by
    intro l b he
    have hb : b < D.N := hN b (by simp [he])
    by_contra hne1
    have h3 : (D.I b).rank + 3 ≤ D.n := by have := hrk b (by simp [he]); omega
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ ((rank_spec hv hb).2.2.1 h3)
    obtain ⟨hyN, hby⟩ := ((order_spec hv hb).2 y).1 hy
    refine not_comparable_all hv hN hmax hyN fun c hc => Or.inr ?_
    rw [he] at hc hpw
    rcases List.mem_append.1 hc with hc | hc
    · exact ltI_trans ((List.pairwise_append.1 hpw).2.2 c hc b (by simp)) hby
    · rw [List.mem_singleton] at hc; subst hc; exact hby
  -- consecutive elements have consecutive ranks
  have hcons : Ci.IsChain fun a b => (D.I b).rank = (D.I a).rank + 1 := by
    refine List.isChain_iff_forall_rel_of_append_cons_cons.2 fun a b l₁ l₂ he => ?_
    have hab := List.isChain_iff_forall_rel_of_append_cons_cons.1 hch he
    have ha : a < D.N := hN a (by simp [he])
    have hb : b < D.N := hN b (by simp [he])
    have hlt := rank_lt hv ha hb hab
    by_contra hne1
    have hb_up : b ∈ (D.I a).up := ((order_spec hv ha).2 b).2 ⟨hb, hab⟩
    obtain ⟨z, hz, haz⟩ := (rank_spec hv ha).2.2.2 b hb_up (by omega)
    obtain ⟨hzN, hzb⟩ := ((order_spec hv hb).1 z).1 hz
    refine not_comparable_all hv hN hmax hzN fun c hc => ?_
    rw [he] at hc hpw
    rw [List.pairwise_append] at hpw
    rcases List.mem_append.1 hc with hc | hc
    · exact Or.inr (ltI_trans (hpw.2.2 c hc a (by simp)) haz)
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact Or.inr haz
      · rcases List.mem_cons.1 hc with rfl | hc
        · exact Or.inl hzb
        · have := List.rel_of_pairwise_cons (List.pairwise_cons.1 hpw.2.1).2 hc
          exact Or.inl (ltI_trans hzb this)
  obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨l', b, hlb⟩ := (List.eq_nil_or_concat Ci).resolve_left hne
  simp only [saturated, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hal]; simp [hhead a l hal]
  · rw [hlb]; simp [hlast l' b (by simpa using hlb)]
  · exact (List.isChain_map _).2 hcons

/-- Condition IV implies its index version. -/
theorem condIV_of (hv : D.Valid = true) (hc : ∀ x < D.N, D.dfs D.checkChain D.n [x] = true)
    {G : List ℕ} (hG : ∀ k ∈ G, k < D.N) (h : CondIV D.n (G.map D.E)) : D.condIVF G = true := by
  obtain ⟨C, hmax, hdis⟩ := h
  obtain ⟨Ci, rfl, hCi⟩ := exists_idx hv hmax.1.2.1
  have hne : Ci ≠ [] := by intro h; apply hmax.1.1; simp [h]
  have hch : Ci.IsChain fun a b => D.ltI a b = true := (isChain_map_E hv hCi).1 hmax.1.2.2
  have hck := of_dfs hv hc hne hCi hch
  simp only [checkChain, saturated_of_maximal hv hCi hmax, Bool.and_eq_true, Bool.not_true,
    Bool.false_or] at hck
  obtain ⟨m, hm, hdom⟩ := List.any_eq_true.1 hck.2
  simp only [dominated, List.all_eq_true, List.mem_range, beq_iff_eq] at hdom
  simp only [condIVF, List.any_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq]
  refine ⟨m, hm, fun i hi => ?_⟩
  have h1 := hdis i hi
  rw [fNbr_eq hv hG, fNbr_eq hv hCi] at h1
  rw [← hdom i hi, Nat.and_comm (m.getD i 0), ← Nat.and_assoc, h1, Nat.zero_and]

theorem condsF_of (hv : D.Valid = true) (hc : ∀ x < D.N, D.dfs D.checkChain D.n [x] = true)
    {G : List ℕ} (hG : ∀ k ∈ G, k < D.N) (h : Conditions D.n (G.map D.E)) :
    D.condsF G = true := by
  obtain ⟨hI, hII, hIII, hIV⟩ := h
  rw [condI_eq hv hG] at hI
  rw [condII_eq hv hG] at hII
  simp [condsF, hI, hII, condIV_of hv hc hG hIV, condIII_of hv hG hIII]

/-- A valid certificate whose depth-first search succeeds proves Jeong's criterion. -/
theorem criterion_of_dfs (hv : D.Valid = true)
    (hc : ∀ x < D.N, D.dfs D.checkChain D.n [x] = true) : Criterion D.n := by
  intro F hF ⟨h1, h2⟩
  obtain ⟨G, rfl, hG⟩ := exists_idx hv hF.2.1
  have hne : G ≠ [] := by intro h; apply hF.1; simp [h]
  have hch := (isChain_map_E hv hG).1 hF.2.2
  have hck := of_dfs hv hc hne hG hch
  obtain ⟨hd, hdG⟩ := dualChain_eq hv hG
  rw [hd] at h2
  simp only [checkChain, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hck
  rcases hck.1 with h | h
  · simp [condsF_of hv hc hG h1] at h
  · simp [condsF_of hv hc hdG h2] at h

/-- A valid certificate passing `checkAll` proves Jeong's criterion. -/
theorem criterion (hv : D.Valid = true) (hc : D.checkAll = true) : Criterion D.n :=
  criterion_of_dfs hv fun x hx => by
    simp only [checkAll, allChains, List.all_eq_true, List.mem_range] at hc
    exact hc x hx

/-- A valid certificate proves Jeong's criterion if the check succeeds on the chains with one
element and, slice by slice, on the chains with given two greatest elements. -/
theorem criterion_of_slices (hv : D.Valid = true) (ht : D.checkTops = true) (bs : List ℕ)
    (hs : SliceChecks D.allPairs D.checkPair 0 bs) : Criterion D.n :=
  criterion_of_dfs hv fun x hx => by
    have hp := all_drop_of_sliceChecks hs
    simp only [List.drop_zero, allPairs, List.all_flatMap, List.all_map, List.all_eq_true,
      List.mem_range, Function.comp_apply, checkPair] at hp
    simp only [checkTops, List.all_eq_true, List.mem_range] at ht
    rcases h : D.n with _ | m
    · simpa [dfs] using ht x hx
    · simp only [dfs, ht x hx, Bool.true_and, List.all_eq_true]
      intro y hy
      have := hp x hx y hy
      rwa [h] at this

end Main

end Data

end Braid.Jeong.Check
