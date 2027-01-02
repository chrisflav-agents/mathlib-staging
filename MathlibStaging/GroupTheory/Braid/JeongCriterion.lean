/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.GroupTheory.Braid.NoncrossingPartition

/-!
# Jeong's chain criterion

S. G. Jeong, *The seven-strand braid group is CAT(0)*, arXiv:2009.09350v1, reduces CAT(1)-ness of
the diagonal link of the Brady–McCammond orthoscheme complex of the braid group `Bₙ` to a
combinatorial statement about chains in the poset `𝒩𝒞𝒫ₙ` of noncrossing partitions
(`Braid.NCP.ncInner`). This file states his four conditions (Jeong, §2.7) as computable
predicates on chains.

A chain `F = {P₁ < ⋯ < Pₖ}` of `𝒩𝒞𝒫ₙ` is a nonempty list of elements of `𝒩𝒞𝒫ₙ` which is strictly
increasing in the refinement order. For `0 ≤ i < n`, `F_i` is the smallest block of a partition in
`F` containing `i`, or the whole set if `i` is a singleton in every partition of `F`, and
`F'_i = F_i ∩ {i - 1, i + 1}` (indices modulo `n`). Jeong's conditions are:

* **I.** `cork F = {1, …, n - 2} \ rk F` contains two consecutive integers.
* **II.** Some `P ∈ F` is not universal (`Braid.NCP.isUniversal`).
* **III.** There are `P⁺, P⁻ ∈ 𝒩𝒞𝒫ₙ` with `P⁺ ∦ P⁻` lying in the same gap of `F`: both strictly
  between `Pᵢ` and `Pᵢ₊₁` for some `i`, or both below `P₁`, or both above `Pₖ`.
* **IV.** There is a maximal chain `C` of `𝒩𝒞𝒫ₙ` with `F'_i ∩ C'_i = ∅` for all `i`.

Jeong's Theorem 12 (arXiv:2009.09350v1, §4): if the diagonal link of `|NCPₙ|` is not CAT(1) but
the diagonal links of `|NCPₘ|` are CAT(1) for all `m < n`, then some chain `F` of `𝒩𝒞𝒫ₙ` such that
`F` and its dual `F*` both satisfy I–IV exists. His Theorem 5 says that no such chain exists for
`n = 7`. We call the nonexistence statement `Braid.Jeong.Criterion n`.

## Main definitions

* `Braid.Jeong.IsChain n F`: `F` is a chain of `𝒩𝒞𝒫ₙ`.
* `Braid.Jeong.condI`, `condII`, `condIII`, `CondIV`: Jeong's conditions I–IV.
* `Braid.Jeong.dualChain`: the dual chain `F*`.
* `Braid.Jeong.Criterion n`: no chain `F` of `𝒩𝒞𝒫ₙ` such that `F` and `F*` satisfy I–IV.
-/

@[expose] public section

namespace Braid.Jeong

open Braid.NCP

/-- `F` is a chain of `𝒩𝒞𝒫ₙ`: a nonempty, strictly increasing list of elements of `𝒩𝒞𝒫ₙ`. -/
def IsChain (n : ℕ) (F : List (List ℕ)) : Prop :=
  F ≠ [] ∧ (∀ x ∈ F, x ∈ ncInner n) ∧ F.IsChain fun x y => lt n x y = true

/-- The chain `C` of `𝒩𝒞𝒫ₙ` is maximal: no further element of `𝒩𝒞𝒫ₙ` is comparable with all of
its elements. -/
def IsMaximalChain (n : ℕ) (C : List (List ℕ)) : Prop :=
  IsChain n C ∧ ∀ x ∈ ncInner n, x ∉ C → ∃ y ∈ C, lt n x y = false ∧ lt n y x = false

/-- Condition I (Jeong, §2.7): the corank `{1, …, n - 2} \ rk F` of `F` contains two consecutive
integers `r, r + 1`. -/
def condI (n : ℕ) (F : List (List ℕ)) : Bool :=
  (List.range' 1 (n - 3)).any fun r =>
    !(F.any fun P => rank n P == r) && !(F.any fun P => rank n P == r + 1)

/-- Condition II (Jeong, §2.7): some element of `F` is not universal. -/
def condII (n : ℕ) (F : List (List ℕ)) : Bool := F.any fun P => !isUniversal n P

/-- The gaps of the chain `P₁ < ⋯ < Pₖ`: the pairs `(none, P₁)`, `(Pᵢ, Pᵢ₊₁)` and `(Pₖ, none)`,
where `none` stands for "no bound". -/
def gaps (F : List (List ℕ)) : List (Option (List ℕ) × Option (List ℕ)) :=
  (none :: F.map some).zip (F.map some ++ [none])

/-- `P` lies strictly inside the gap `g`. -/
def inGap (n : ℕ) (g : Option (List ℕ) × Option (List ℕ)) (P : List ℕ) : Bool :=
  (match g.1 with | none => true | some L => lt n L P) &&
    (match g.2 with | none => true | some U => lt n P U)

/-- Condition III (Jeong, §2.7): there are crossing `P⁺, P⁻ ∈ 𝒩𝒞𝒫ₙ` in the same gap of `F`. -/
def condIII (n : ℕ) (F : List (List ℕ)) : Bool :=
  (gaps F).any fun g => (ncInner n).any fun P => (ncInner n).any fun Q =>
    inGap n g P && inGap n g Q && crosses n P Q

/-- `F_i` (Jeong, §2.7): the smallest block of a partition in `F` containing `i`, or the whole set
`{0, …, n - 1}` if there is none. In a chain the blocks containing `i` are nested, so the
smallest one is well defined; here it is the first one of least cardinality. -/
def fBlock (n : ℕ) (F : List (List ℕ)) (i : ℕ) : ℕ :=
  ((F.flatMap (blocks n)).filter (·.testBit i)).foldl
    (fun b s => if card n s < card n b then s else b) (2 ^ n - 1)

/-- `F'_i = F_i ∩ {i - 1, i + 1}` (Jeong, §2.7), indices modulo `n`. -/
def fNbr (n : ℕ) (F : List (List ℕ)) (i : ℕ) : ℕ :=
  fBlock n F i &&& (2 ^ ((i + n - 1) % n) ||| 2 ^ ((i + 1) % n))

/-- Condition IV (Jeong, §2.7): there is a maximal chain `C` of `𝒩𝒞𝒫ₙ` such that
`F'_i ∩ C'_i = ∅` for all `i`. -/
def CondIV (n : ℕ) (F : List (List ℕ)) : Prop :=
  ∃ C, IsMaximalChain n C ∧ ∀ i < n, fNbr n F i &&& fNbr n C i = 0

/-- `F` satisfies Jeong's conditions I, II, III and IV. -/
def Conditions (n : ℕ) (F : List (List ℕ)) : Prop :=
  condI n F = true ∧ condII n F = true ∧ condIII n F = true ∧ CondIV n F

/-- The dual chain `F* = {Pₖ* < ⋯ < P₁*}` (Jeong, §2.6; the duality reverses the order). -/
def dualChain (n : ℕ) (F : List (List ℕ)) : List (List ℕ) := (F.map (dual n)).reverse

/-- *Jeong's criterion* for `n`: there is no chain `F` of `𝒩𝒞𝒫ₙ` such that both `F` and its dual
`F*` satisfy conditions I–IV. Jeong's Theorem 5 is `Criterion 7`; by his Theorem 12 it implies,
given that the diagonal links of `|NCPₘ|` are CAT(1) for `m < n`, that the diagonal link of
`|NCPₙ|` is CAT(1). -/
def Criterion (n : ℕ) : Prop :=
  ∀ F, IsChain n F → ¬ (Conditions n F ∧ Conditions n (dualChain n F))

end Braid.Jeong
