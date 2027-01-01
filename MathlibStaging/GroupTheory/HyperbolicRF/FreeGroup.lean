/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import MathlibStaging.GroupTheory.HyperbolicRF.Hyperbolic
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Tactic.Group

/-!
# Free groups are hyperbolic

We show that a free group on finitely many generators is hyperbolic: with respect to the free
generators, discrete geodesic triangles are `0`-slim (the Cayley graph is a tree, so geodesic
triangles are tripods).

## Main results

* `FreeGroup.wordDist_range_of`: the word distance with respect to the free generators is
  `wordDist (Set.range of) g h = norm (g⁻¹ * h)`.
* `FreeGroup.slimTriangles_range_of`: discrete geodesic triangles are `0`-slim.
* `FreeGroup.isHyperbolic`: free groups of finite rank are hyperbolic.

## Proof

The word distance is the length of the reduced word of `g⁻¹ * h`. If
`norm (u * w) = norm u + norm w`, then the reduced word of `u * w` is the concatenation of those
of `u` and `w` (`FreeGroup.toWord_mul_of_norm_eq`). For elements `g`, `h` this says that
`norm (g⁻¹ * h) = norm g + norm h` if and only if the reduced words of `g` and `h` do not start
with the same letter. Given three elements `x`, `y`, `z` as seen from a point `v`, if the words
of `x` and `y` start differently, the word of `z` starts differently from the one of `x` or from
the one of `y`; so `v` lies between `y` and `z` or between `z` and `x`. Finally, a point lying
between the endpoints of a discrete geodesic lies on it (`FreeGroup.eq_of_isWordGeodesic`).
-/

@[expose] public section

namespace FreeGroup

open Group

variable {α : Type*} [DecidableEq α]

/-- If the concatenation of the reduced words of `u` and `w` is reduced, the norm is additive
on `u` and `w`. -/
theorem norm_mul_eq_of_isReduced {u w : FreeGroup α}
    (h : IsReduced (toWord u ++ toWord w)) : norm (u * w) = norm u + norm w := by
  rw [norm, toWord_mul, h.reduce_eq, List.length_append, norm, norm]

/-- If the norm is additive on `u` and `w`, the reduced word of `u * w` is the concatenation of
the reduced words of `u` and `w`. -/
theorem toWord_mul_of_norm_eq {u w : FreeGroup α} (h : norm (u * w) = norm u + norm w) :
    toWord (u * w) = toWord u ++ toWord w := by
  rw [toWord_mul]
  by_cases hred : IsReduced (toWord u ++ toWord w)
  · exact hred.reduce_eq
  exfalso
  have hj : ¬ ∀ x ∈ (toWord u).getLast?, ∀ y ∈ (toWord w).head?, x.1 = y.1 → x.2 = y.2 :=
    fun hj ↦ hred (List.isChain_append.mpr ⟨isReduced_toWord, isReduced_toWord, hj⟩)
  push Not at hj
  obtain ⟨x, hx, y, hy, h1, h2⟩ := hj
  have hu := List.dropLast_append_getLast? x hx
  have hw := List.eq_cons_of_mem_head? hy
  have hy' : y = (x.1, !x.2) := Prod.ext h1.symm (Bool.eq_not.mpr (Ne.symm h2))
  have hstep : Red.Step ((toWord u).dropLast ++ x :: (x.1, !x.2) :: (toWord w).tail)
      ((toWord u).dropLast ++ (toWord w).tail) := Red.Step.not
  have hsplit : toWord u ++ toWord w =
      (toWord u).dropLast ++ x :: (x.1, !x.2) :: (toWord w).tail := by
    conv_lhs => rw [← hu, hw, hy']
    rw [List.append_assoc, List.singleton_append]
  rw [← hsplit] at hstep
  have hmk : u * w = mk ((toWord u).dropLast ++ (toWord w).tail) := by
    rw [← reduce.exact (reduce.Step.eq hstep), ← mul_mk, mk_toWord, mk_toWord]
  have hle := norm_mk_le (L₁ := (toWord u).dropLast ++ (toWord w).tail)
  rw [← hmk, h, List.length_append, List.length_dropLast, List.length_tail] at hle
  have hu0 : (toWord u).length ≠ 0 := by
    rw [← hu]; simp
  have hw0 : (toWord w).length ≠ 0 := by
    rw [hw]; simp
  rw [norm, norm] at hle
  omega

/-- The norm is additive on `g⁻¹` and `h` if and only if the reduced words of `g` and `h` do not
start with the same letter. -/
theorem norm_inv_mul_eq_iff (g h : FreeGroup α) :
    norm (g⁻¹ * h) = norm g + norm h ↔
      ∀ a ∈ (toWord g).head?, ∀ b ∈ (toWord h).head?, a ≠ b := by
  have hlast : (toWord g⁻¹).getLast? = (toWord g).head?.map fun a ↦ (a.1, !a.2) := by
    rw [toWord_inv, invRev, List.getLast?_reverse, List.head?_map]
  constructor
  · intro hn a ha b hb hab
    subst hab
    rw [← norm_inv_eq (x := g)] at hn
    have hred : IsReduced (toWord g⁻¹ ++ toWord h) := by
      rw [← toWord_mul_of_norm_eq hn]; exact isReduced_toWord
    have := (List.isChain_append.mp hred).2.2 (a.1, !a.2) (by rw [hlast, Option.mem_map]; exact
      ⟨a, ha, rfl⟩) a hb rfl
    cases h : a.2 <;> simp_all
  · intro hd
    rw [← norm_inv_eq (x := g)]
    refine norm_mul_eq_of_isReduced (List.isChain_append.mpr
      ⟨isReduced_toWord, isReduced_toWord, fun x hx y hy hxy ↦ ?_⟩)
    rw [hlast, Option.mem_map] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    have := hd a ha y hy
    obtain ⟨a1, a2⟩ := a
    obtain ⟨y1, y2⟩ := y
    simp only at hxy this ⊢
    subst hxy
    cases a2 <;> cases y2 <;> simp_all

/-- In a tree, a point `v` (here `1`) lying between `x` and `y` lies between `y` and `z` or
between `z` and `x`. -/
theorem norm_tripod {x y z : FreeGroup α} (h : norm (x⁻¹ * y) = norm x + norm y) :
    norm (y⁻¹ * z) = norm y + norm z ∨ norm (z⁻¹ * x) = norm z + norm x := by
  simp only [norm_inv_mul_eq_iff] at h ⊢
  by_contra hc
  push Not at hc
  obtain ⟨⟨b, hb, c, hc, rfl⟩, ⟨c', hc', a, ha, rfl⟩⟩ := hc
  rw [hc, Option.mem_some_iff] at hc'
  subst hc'
  exact h _ ha _ hb rfl

/-- A word of length `n` in the free generators and their inverses has norm at most `n`. -/
theorem norm_prod_le {l : List (FreeGroup α)} (hl : IsWord (Set.range of) l) :
    norm l.prod ≤ l.length := by
  induction l with
  | nil => simp
  | cons s l ih =>
    have hs : norm s = 1 := by
      rcases hl s (by simp) with ⟨a, rfl⟩ | ⟨a, ha⟩
      · exact norm_of a
      · rw [← norm_inv_eq, ← ha, norm_of]
    have := ih fun t ht ↦ hl t (List.mem_cons_of_mem s ht)
    have := norm_mul_le s l.prod
    rw [List.prod_cons, List.length_cons]
    omega

/-- The word distance in a free group with respect to the free generators is the norm (length
of the reduced word) of `g⁻¹ * h`. -/
theorem wordDist_range_of (g h : FreeGroup α) :
    wordDist (Set.range of) g h = norm (g⁻¹ * h) := by
  apply le_antisymm
  · have hw : IsWord (Set.range of)
        ((toWord (g⁻¹ * h)).map fun x ↦ cond x.2 (of x.1) (of x.1)⁻¹) := by
      intro s hs
      obtain ⟨⟨a, b⟩, -, rfl⟩ := List.mem_map.mp hs
      cases b
      · right; simp
      · left; simp
    refine (wordDist_le hw ?_).trans (by simp [norm])
    have hprod : ((toWord (g⁻¹ * h)).map fun x ↦ cond x.2 (of x.1) (of x.1)⁻¹).prod =
        g⁻¹ * h := by
      rw [← (lift_mk (f := of)), mk_toWord, lift_of_apply]
    rw [hprod, mul_inv_cancel_left]
  · obtain ⟨l, hl, hw, hprod⟩ := exists_word_length_eq_wordDist (S := Set.range of)
      (closure_range_of α) g h
    rw [← hl, ← hprod, inv_mul_cancel_left]
    exact norm_prod_le hw

omit [DecidableEq α] in
/-- The word distance of a point to itself is `0`. -/
theorem wordDist_self (g : FreeGroup α) : wordDist (Set.range of) g g = 0 := by
  classical
  simp [wordDist_range_of]

/-- A point lying between the endpoints of a discrete geodesic (for the free generators) lies on
the geodesic. -/
theorem eq_of_isWordGeodesic {p : ℕ → FreeGroup α} {n : ℕ}
    (hp : IsWordGeodesic (Set.range of) p n) {v : FreeGroup α}
    (hv : norm ((p 0)⁻¹ * v) + norm (v⁻¹ * p n) = n) :
    norm ((p 0)⁻¹ * v) ≤ n ∧ v = p (norm ((p 0)⁻¹ * v)) := by
  set k := norm ((p 0)⁻¹ * v)
  have hk : k ≤ n := by omega
  refine ⟨hk, ?_⟩
  have hn := hp 0 (Nat.zero_le _) n le_rfl
  have hk0 := hp 0 (Nat.zero_le _) k hk
  have hkn := hp k hk n le_rfl
  rw [wordDist_range_of] at hn hk0 hkn
  simp only [Nat.dist] at hn hk0 hkn
  have e1 : ((p 0)⁻¹ * v) * (v⁻¹ * p n) = (p 0)⁻¹ * p n := by group
  have e2 : ((p 0)⁻¹ * p k) * ((p k)⁻¹ * p n) = (p 0)⁻¹ * p n := by group
  have w1 := toWord_mul_of_norm_eq (u := (p 0)⁻¹ * v) (w := v⁻¹ * p n) (by rw [e1]; omega)
  have w2 := toWord_mul_of_norm_eq (u := (p 0)⁻¹ * p k) (w := (p k)⁻¹ * p n)
    (by rw [e2]; omega)
  rw [e1] at w1
  rw [e2, w1] at w2
  have := (List.append_inj w2 (by rw [← norm, ← norm]; omega)).1
  exact mul_left_cancel (toWord_injective this)

omit [DecidableEq α] in
/-- In a free group with the free generators, discrete geodesic triangles are `0`-slim. -/
theorem slimTriangles_range_of : SlimTriangles (Set.range (of : α → FreeGroup α)) 0 := by
  classical
  intro p q r a b c hp hq hr hpq hqr hrp i hi
  have h1 := hp 0 (Nat.zero_le _) i hi
  have h2 := hp i hi a le_rfl
  have h3 := hp 0 (Nat.zero_le _) a le_rfl
  rw [wordDist_range_of] at h1 h2 h3
  simp only [Nat.dist] at h1 h2 h3
  obtain ⟨v, hv⟩ : ∃ v, p i = v := ⟨_, rfl⟩
  rw [hv] at h1 h2 ⊢
  have hxy : norm ((v⁻¹ * p 0)⁻¹ * (v⁻¹ * p a)) =
      norm (v⁻¹ * p 0) + norm (v⁻¹ * p a) := by
    have e : (v⁻¹ * p 0)⁻¹ * (v⁻¹ * p a) = (p 0)⁻¹ * p a := by group
    rw [← norm_inv_eq (x := v⁻¹ * p 0), e, mul_inv_rev, inv_inv]
    omega
  rcases norm_tripod (z := v⁻¹ * r 0) hxy with h | h
  · left
    have e1 : (v⁻¹ * p a)⁻¹ * (v⁻¹ * r 0) = (q 0)⁻¹ * q b := by rw [hpq, hqr]; group
    have e2 : norm (v⁻¹ * p a) = norm ((q 0)⁻¹ * v) := by
      rw [← norm_inv_eq, mul_inv_rev, inv_inv, hpq]
    have e3 : v⁻¹ * r 0 = v⁻¹ * q b := by rw [hqr]
    rw [e1, e2, e3] at h
    have hb := hq 0 (Nat.zero_le _) b le_rfl
    rw [wordDist_range_of] at hb
    simp only [Nat.dist] at hb
    obtain ⟨hle, heq⟩ := eq_of_isWordGeodesic hq (v := v) (by omega)
    exact ⟨_, hle, by rw [← heq, wordDist_self]⟩
  · right
    have e1 : (v⁻¹ * r 0)⁻¹ * (v⁻¹ * p 0) = (r 0)⁻¹ * r c := by rw [hrp]; group
    have e2 : norm (v⁻¹ * r 0) = norm ((r 0)⁻¹ * v) := by
      rw [← norm_inv_eq, mul_inv_rev, inv_inv]
    have e3 : v⁻¹ * p 0 = v⁻¹ * r c := by rw [hrp]
    rw [e1, e2, e3] at h
    have hc := hr 0 (Nat.zero_le _) c le_rfl
    rw [wordDist_range_of] at hc
    simp only [Nat.dist] at hc
    obtain ⟨hle, heq⟩ := eq_of_isWordGeodesic hr (v := v) (by omega)
    exact ⟨_, hle, by rw [← heq, wordDist_self]⟩

/-- Free groups of finite rank are hyperbolic. -/
theorem isHyperbolic (α : Type*) [Finite α] : IsHyperbolic (FreeGroup α) := by
  classical
  have := Fintype.ofFinite α
  have hS : ((Finset.univ.image of : Finset (FreeGroup α)) : Set (FreeGroup α)) =
      Set.range of := by simp
  exact ⟨Finset.univ.image of, by rw [hS, closure_range_of], 0, by
    rw [hS]; exact slimTriangles_range_of⟩

end FreeGroup
