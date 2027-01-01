/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Combinatorics.Enumerative.Bell

/-!
# Noncrossing partitions, computably

This file sets up the lattice `NCₙ` of noncrossing partitions of an `n`-element cyclically
ordered set in a form that the kernel can compute with. It follows the conventions of
S. G. Jeong, *The seven-strand braid group is CAT(0)*, arXiv:2009.09350v1, §2.3, and of
T. Haettel, D. Kielak, P. Schwer, *The 6-strand braid group is CAT(0)*, arXiv:1304.5990. The only
difference is that the points `1, …, n` of the paper are `0, …, n - 1` here; all arithmetic on
points is modulo `n`, so cyclic notions (consecutive blocks, the duality) are unaffected.

## Encoding

* A subset of `{0, …, n - 1}` is a bitmask `s : ℕ`; `k ∈ s` means `s.testBit k`.
* A set partition of `{0, …, n - 1}` is encoded by its *block-minimum sequence*: the list
  `a = [a₀, …, aₙ₋₁]` where `aᵢ` is the least element of the block containing `i`. These are exactly
  the lists of length `n` with `aᵢ ≤ i` and `a_{aᵢ} = aᵢ` (`IsMinSeq`), so the set partitions of
  `{0, …, n - 1}` correspond bijectively to `setPartitions n`, which enumerates all of them
  (`mem_setPartitions`).
* `parts n a` is the list of parts (as bitmasks, including singletons), `blocks n a` the parts with
  more than one element; following Jeong, §2.3, only the latter are called *blocks*.

## Main definitions

* `Braid.NCP.le`: the refinement order (`P ≤ Q` if every part of `P` lies in a part of `Q`),
  computed as inclusion of the equivalence relations (`Braid.NCP.le_iff`).
* `Braid.NCP.blocksCross`, `Braid.NCP.crosses`: crossing blocks and crossing partitions
  (Jeong, §2.3, `P ∦ Q`).
* `Braid.NCP.nc n`: the noncrossing partitions of `{0, …, n - 1}`; `Braid.NCP.ncInner n` omits
  the least and the greatest partition (Jeong's `𝒩𝒞𝒫ₙ`).
* `Braid.NCP.rank`: `n` minus the number of parts.
* `Braid.NCP.dual`: the duality `P ↦ P*` of Jeong, §2.6 (the Kreweras complement).
* `Braid.NCP.isUniversal`: partitions with exactly one block, which is consecutive (HKS,
  Definition of universal points, §3.6 of arXiv:1304.5990).

## Main results

* `Braid.NCP.card_nc_le_six`: `NCₙ` has the Catalan number `catalan n` of elements, for `n ≤ 6`.
-/

@[expose] public section

namespace Braid.NCP

/-! ### Subsets as bitmasks -/

/-- The subset `{k < N | p k}` of `ℕ`, as a bitmask. -/
def bitsOf (N : ℕ) (p : ℕ → Bool) : ℕ :=
  ((List.range N).filter p).foldl (fun m k => m ||| 2 ^ k) 0

theorem testBit_foldl_or (L : List ℕ) (m k : ℕ) :
    (L.foldl (fun m k => m ||| 2 ^ k) m).testBit k = (m.testBit k || decide (k ∈ L)) := by
  induction L generalizing m with
  | nil => simp
  | cons a L ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Nat.testBit_two_pow]
    by_cases h : a = k
    · simp [h]
    · simp [h, Ne.symm h]

theorem testBit_bitsOf (N : ℕ) (p : ℕ → Bool) (k : ℕ) :
    (bitsOf N p).testBit k = (decide (k < N) && p k) := by
  rw [bitsOf, testBit_foldl_or]
  simp

/-- The number of elements of the subset `s` of `{0, …, n - 1}`. -/
def card (n s : ℕ) : ℕ := (List.range n).countP s.testBit

/-! ### Set partitions -/

/-- All lists `a` of length `n` with `a[i] ≤ i` for all `i`. -/
def seqs : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (seqs n).flatMap fun a => (List.range (n + 1)).map fun v => a ++ [v]

theorem mem_seqs {n : ℕ} {a : List ℕ} :
    a ∈ seqs n ↔ a.length = n ∧ ∀ i < n, a.getD i 0 ≤ i := by
  induction n generalizing a with
  | zero => simp [seqs, List.length_eq_zero_iff]
  | succ n ih =>
    simp only [seqs, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨b, hb, v, hv, rfl⟩
      rw [ih] at hb
      refine ⟨by simp [hb.1], fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [List.getD_append _ _ _ _ (by omega)]
        exact hb.2 i hi
      · rw [List.getD_append_right _ _ _ _ (by omega)]
        simp [hb.1]
        omega
    · rintro ⟨hl, h⟩
      obtain ⟨b, v, rfl⟩ : ∃ b v, a = b ++ [v] := by
        rcases List.eq_nil_or_concat a with h' | ⟨b, v, h'⟩
        · simp [h'] at hl
        · exact ⟨b, v, by simpa using h'⟩
      simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hl
      refine ⟨b, ih.2 ⟨hl, fun i hi => ?_⟩, v, ?_, rfl⟩
      · have := h i (by omega)
        rwa [List.getD_append _ _ _ _ (by omega)] at this
      · have := h n (by omega)
        rw [List.getD_append_right _ _ _ _ (by omega)] at this
        simp [hl] at this
        omega

/-- `a` is a block-minimum sequence: `aᵢ ≤ i` and `a_{aᵢ} = aᵢ` for all `i`. Then `aᵢ` is the least
element of `{j | aⱼ = aᵢ}`, so `a` encodes the set partition whose blocks are the fibres of
`i ↦ aᵢ`, and every set partition has exactly one such encoding. -/
def IsMinSeq (a : List ℕ) : Bool :=
  (List.range a.length).all fun i => decide (a.getD i 0 ≤ i) && a.getD (a.getD i 0) 0 == a.getD i 0

/-- All set partitions of `{0, …, n - 1}`, as block-minimum sequences. -/
def setPartitions (n : ℕ) : List (List ℕ) := (seqs n).filter IsMinSeq

theorem mem_setPartitions {n : ℕ} {a : List ℕ} :
    a ∈ setPartitions n ↔ a.length = n ∧ IsMinSeq a = true := by
  rw [setPartitions, List.mem_filter, mem_seqs]
  constructor
  · rintro ⟨⟨h, -⟩, h'⟩
    exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩
    refine ⟨⟨h, fun i hi => ?_⟩, h'⟩
    simp only [IsMinSeq, List.all_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq] at h'
    exact (h' i (by omega)).1

/-- `i` and `j` lie in the same part of the partition `a`. -/
def same (a : List ℕ) (i j : ℕ) : Bool := a.getD i 0 == a.getD j 0

/-- The parts of the partition `a` of `{0, …, n - 1}` (singletons included), as bitmasks,
ordered by their least elements. -/
def parts (n : ℕ) (a : List ℕ) : List ℕ :=
  ((List.range n).filter fun i => a.getD i 0 == i).map fun i => bitsOf n fun j => a.getD j 0 == i

/-- The blocks of `a`: its parts with more than one element (Jeong, §2.3). -/
def blocks (n : ℕ) (a : List ℕ) : List ℕ := (parts n a).filter fun s => 2 ≤ card n s

/-- The rank of a partition of `{0, …, n - 1}` in the partition lattice: `n` minus the number of
its parts. -/
def rank (n : ℕ) (a : List ℕ) : ℕ := n - (parts n a).length

/-- The equivalence relation of `a`, as the bitmask with bit `n * i + j` set iff `i` and `j` lie
in the same part. -/
def rel (n : ℕ) (a : List ℕ) : ℕ := bitsOf (n * n) fun k => same a (k / n) (k % n)

/-- The refinement order: `P ≤ Q` iff every part of `P` is contained in a part of `Q`, i.e. iff
the equivalence relation of `P` is contained in that of `Q` (`le_iff`). -/
def le (n : ℕ) (a b : List ℕ) : Bool := rel n a &&& rel n b == rel n a

/-- The strict refinement order. -/
def lt (n : ℕ) (a b : List ℕ) : Bool := le n a b && !le n b a

theorem testBit_rel {n : ℕ} {a : List ℕ} {i j : ℕ} (hi : i < n) (hj : j < n) :
    (rel n a).testBit (n * i + j) = same a i j := by
  have h1 : (n * i + j) / n = i := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj,
      Nat.zero_add]
  have h2 : (n * i + j) % n = j := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have h3 : n * i + j < n * n := by
    calc n * i + j < n * i + n := by omega
      _ = n * (i + 1) := by ring
      _ ≤ n * n := Nat.mul_le_mul_left _ hi
  rw [rel, testBit_bitsOf, h1, h2]
  simp [h3]

theorem le_iff {n : ℕ} {a b : List ℕ} :
    le n a b = true ↔ ∀ i < n, ∀ j < n, same a i j = true → same b i j = true := by
  rw [le, beq_iff_eq]
  constructor
  · intro h i hi j hj hij
    have := congrArg (fun m => m.testBit (n * i + j)) h
    simp only [Nat.testBit_and, testBit_rel hi hj, hij] at this
    exact this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and]
    simp only [rel, testBit_bitsOf]
    by_cases hk : k < n * n
    · have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp at hk
        · exact hn
      have hi : k / n < n := Nat.div_lt_of_lt_mul hk
      have hj : k % n < n := Nat.mod_lt _ hn
      cases hs : same a (k / n) (k % n)
      · simp
      · simp [hk, h _ hi _ hj hs]
    · simp [hk]

/-! ### Crossing blocks and noncrossing partitions -/

/-- The blocks `σ, τ ⊆ {0, …, n - 1}` cross (Jeong, §2.3): they are disjoint and there are
`σ₁, σ₂ ∈ σ`, `τ₁, τ₂ ∈ τ` with `σ₁ < τ₁ < σ₂ < τ₂` or `τ₁ < σ₁ < τ₂ < σ₂`. -/
def blocksCross (n σ τ : ℕ) : Bool :=
  σ &&& τ == 0 &&
    (List.range n).any fun x => (List.range' (x + 1) (n - (x + 1))).any fun y =>
      (List.range' (y + 1) (n - (y + 1))).any fun z =>
        (List.range' (z + 1) (n - (z + 1))).any fun w =>
          (σ.testBit x && τ.testBit y && σ.testBit z && τ.testBit w) ||
            (τ.testBit x && σ.testBit y && τ.testBit z && σ.testBit w)

/-- The partitions `P` and `Q` cross, `P ∦ Q` (Jeong, §2.3): a block of `P` and a block of `Q`
cross. -/
def crosses (n : ℕ) (a b : List ℕ) : Bool :=
  (blocks n a).any fun σ => (blocks n b).any fun τ => blocksCross n σ τ

/-- A partition is noncrossing if no two of its blocks cross (Jeong, §2.3). Two equal blocks are
not disjoint, so this is `¬ P ∦ P`. -/
def isNoncrossing (n : ℕ) (a : List ℕ) : Bool := !crosses n a a

/-- The noncrossing partitions of `{0, …, n - 1}`: the lattice `NCₙ` of Jeong, §2.3. -/
def nc (n : ℕ) : List (List ℕ) := (setPartitions n).filter (isNoncrossing n)

/-- Jeong's `𝒩𝒞𝒫ₙ`: the noncrossing partitions other than the least one (all parts singletons,
rank `0`) and the greatest one (one part, rank `n - 1`). -/
def ncInner (n : ℕ) : List (List ℕ) :=
  (nc n).filter fun a => decide (1 ≤ rank n a) && decide (rank n a ≤ n - 2)

/-! ### Consecutive blocks, universal vertices, duality -/

/-- The subset `σ` of `{0, …, n - 1}` is consecutive modulo `n`: it is
`{s, s + 1, …, s + |σ| - 1}` (mod `n`) for some `s ∈ σ` (Jeong, §2.3). -/
def isConsecutive (n σ : ℕ) : Bool :=
  (List.range n).any fun s => σ.testBit s && (List.range (card n σ)).all fun k =>
    σ.testBit ((s + k) % n)

/-- A *universal* vertex: a partition with exactly one block, and this block is consecutive
(HKS, §3.6, definition of universal points; Jeong, Condition II). -/
def isUniversal (n : ℕ) (a : List ℕ) : Bool :=
  match blocks n a with
  | [σ] => isConsecutive n σ
  | _ => false

/-- The cyclic predecessor of `y` in the subset `m` (assumed to contain `y`): the largest element
of `m` below `y`, or the largest element of `m` if `y` is the least. -/
def cycPred (m y : ℕ) : ℕ :=
  if m % 2 ^ y == 0 then Nat.log2 m else Nat.log2 (m % 2 ^ y)

/-- The part of `a` containing `i`, as a bitmask. -/
def partOf (n : ℕ) (a : List ℕ) (i : ℕ) : ℕ := bitsOf n fun j => same a i j

/-- The step `x ↦ π⁻¹(x + 1)` of the duality, where `π` sends each point to the next point of its
part in cyclic order. -/
def dualStep (n : ℕ) (a : List ℕ) (x : ℕ) : ℕ :=
  cycPred (partOf n a ((x + 1) % n)) ((x + 1) % n)

/-- The dual `P*` of a partition `P` (Jeong, §2.6): its blocks are the orbits `{i₁, …, iₖ}` of
`dualStep`, i.e. `i_{j+1} = π⁻¹(i_j + 1)` lies in the part `σ_{j+1}` of `P` containing `i_j + 1`,
exactly as in Jeong's definition. This is the Kreweras complement. The result is again a
block-minimum sequence: the least element of the orbit of each point. -/
def dual (n : ℕ) (a : List ℕ) : List ℕ :=
  (List.range n).map fun i =>
    ((List.range n).map fun k => (dualStep n a)^[k] i).foldl min i

/-! ### Cardinalities -/

theorem length_setPartitions_le_six :
    ∀ n ≤ 6, (setPartitions n).length = Nat.bell n := by decide +kernel

theorem card_nc_le_six : ∀ n ≤ 6, (nc n).length = catalan n := by decide +kernel

end Braid.NCP
