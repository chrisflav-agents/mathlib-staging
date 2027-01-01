/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.GroupTheory.Coxeter.E7.Model
public import Mathlib.GroupTheory.Coxeter.Inversion

/-!
# The reflections of the Coxeter group of type E₇

For an arbitrary Coxeter system `cs` of type `CoxeterMatrix.E₇`, this file describes its 63
reflections `CoxeterMatrix.E₇.refl cs k`, as conjugates `x * s i * x⁻¹` along a tree
(`reflWords`, `reflParent`), and checks the tables of their permutations of the roots (`rpN`)
and of their conjugation (`cjN`), using the faithful permutation representation of
`MathlibStaging.GroupTheory.Coxeter.E7.Model`.

## Main results

* `CoxeterMatrix.E₇.isReflection_iff`: the reflections are the elements `refl cs k`.
* `CoxeterMatrix.E₇.perm_refl`: `rpN k` is the permutation of `refl cs k`.
* `CoxeterMatrix.E₇.refl_cj`: `cjN` is the conjugation of reflections.
-/

@[expose] public section

namespace CoxeterMatrix.E₇

/-- The permutation of the roots given by the reflection `k`, as a row of `rpTab`, so that a
lookup `rpN k i` shifts a number of `882` bits rather than all of `rpTab`. -/
def rpRow (k : ℕ) : ℕ := (rpTab >>> (882 * k)) % 2 ^ 882

/-- The image of the root `i` under the reflection `k`. -/
def rpN (k i : ℕ) : ℕ := (rpRow k >>> (7 * i)) % 128

/-- The conjugates of the reflections by the reflection `a`, as a row of `cjTab`. -/
def cjRow (a : ℕ) : ℕ := (cjTab >>> (378 * a)) % 2 ^ 378

/-- The index of the conjugate of the reflection `b` by the reflection `a`. -/
def cjN (a b : ℕ) : ℕ := (cjRow a >>> (6 * b)) % 64

/-- The check of the tree of reflections: a simple reflection acts as `gvN`, and a reflection
`s j * t k' * s j` as the conjugate of `rpN k'` by `gvN j`. -/
def checkTree : Bool :=
  (List.range 63).all fun k =>
    match reflWords.getD k [] with
    | [] => (List.range 126).all fun y => rpN k y == gvN (reflSimple.getD k 0) y
    | j :: rest =>
      decide (reflParent.getD k 0 < 63) && decide (j < 7) &&
        reflWords.getD (reflParent.getD k 0) [] == rest &&
        reflSimple.getD k 0 == reflSimple.getD (reflParent.getD k 0) 0 &&
        (List.range 126).all fun y => rpN k y == gvN j (rpN (reflParent.getD k 0) (gvN j y))

theorem checkTree_eq : checkTree = true := by decide +kernel

theorem reflSimple_lt : ∀ k < 63, reflSimple.getD k 0 < 7 := by decide +kernel

/-- The check of the conjugation of reflections by simple reflections. -/
def checkCjSimple : Bool :=
  (List.range 7).all fun j => (List.range 63).all fun b =>
    decide (cjN (simpleIdx.getD j 0) b < 63) &&
      (List.range 126).all fun y =>
        rpN (cjN (simpleIdx.getD j 0) b) y == gvN j (rpN b (gvN j y))

theorem checkCjSimple_eq : checkCjSimple = true := by decide +kernel

theorem simpleIdx_spec : ∀ j < 7, simpleIdx.getD j 0 < 63 ∧
    reflWords.getD (simpleIdx.getD j 0) [] = [] ∧ reflSimple.getD (simpleIdx.getD j 0) 0 = j := by
  decide +kernel

/-- The images of the base roots `0, 1, 2, 4` under the reflection `k`. -/
def sig (k : ℕ) : ℕ := rpN k 0 + 126 * (rpN k 1 + 126 * (rpN k 2 + 126 * rpN k 4))

theorem sig_nodup : ((List.range 63).map sig).Nodup := by decide +kernel

/-- The check of the conjugation table of the reflections on the base roots. -/
def checkCj : Bool :=
  (List.range 63).all fun a => (List.range 63).all fun b =>
    decide (cjN a b < 63) &&
      sig (cjN a b) == rpN a (rpN b (rpN a 0)) + 126 * (rpN a (rpN b (rpN a 1)) +
        126 * (rpN a (rpN b (rpN a 2)) + 126 * rpN a (rpN b (rpN a 4))))

theorem checkCj_eq : checkCj = true := by decide +kernel

variable {W : Type*} [Group W] (cs : CoxeterSystem CoxeterMatrix.E₇ W)

/-- The reflection `k` (for `k < 63`). -/
def reflAux (k : ℕ) : W :=
  cs.wordProd ((reflWords.getD k []).map (letter 7)) * cs.simple (letter 7 (reflSimple.getD k 0)) *
    (cs.wordProd ((reflWords.getD k []).map (letter 7)))⁻¹

/-- The `k`-th reflection (indices modulo `63`). -/
def refl (k : ℕ) : W := reflAux cs (k % 63)

theorem refl_eq {k : ℕ} (hk : k < 63) : refl cs k = reflAux cs k := by
  rw [refl, Nat.mod_eq_of_lt hk]

theorem refl_mod (k : ℕ) : refl cs k = refl cs (k % 63) := by
  rw [refl, refl, Nat.mod_mod]

theorem refl_mul_self (k : ℕ) : refl cs k * refl cs k = 1 := by
  simp [refl, reflAux, mul_assoc]

theorem isReflection_refl (k : ℕ) : cs.IsReflection (refl cs k) :=
  ⟨_, _, rfl⟩

/-- The image of the root `y` under `g`, as a natural number. -/
abbrev pv (g : W) (y : ℕ) : ℕ := if h : y < 126 then (perm cs g ⟨y, h⟩ : ℕ) else y

theorem gvN_eq {j : ℕ} (hj : j < 7) {y : ℕ} (hy : y < 126) :
    gvN j y = pv cs (cs.simple (letter 7 j)) y := by
  simp only [pv, hy, dite_true]
  rw [perm_simple]
  exact valid.gv j hj y hy

theorem pv_lt (g : W) {y : ℕ} (hy : y < 126) : pv cs g y < 126 := by
  simp [pv, hy]

theorem pv_mul (g g' : W) {y : ℕ} (hy : y < 126) : pv cs (g * g') y = pv cs g (pv cs g' y) := by
  simp [pv, hy, Equiv.Perm.mul_apply]

omit cs in
theorem gvN_lt {j : ℕ} (hj : j < 7) {y : ℕ} (hy : y < 126) : gvN j y < 126 :=
  lt_of_eq_of_lt (valid.gv j hj y hy) (Fin.isLt _)

theorem reflAux_cons {k j k' : ℕ} {rest : List ℕ} (hw : reflWords.getD k [] = j :: rest)
    (hrest : reflWords.getD k' [] = rest) (hs : reflSimple.getD k 0 = reflSimple.getD k' 0) :
    reflAux cs k = cs.simple (letter 7 j) * reflAux cs k' * cs.simple (letter 7 j) := by
  simp only [reflAux, hw, hrest, hs, List.map_cons, CoxeterSystem.wordProd_cons, mul_inv_rev,
    CoxeterSystem.inv_simple, mul_assoc]

theorem rpN_eq_aux : ∀ m, ∀ k < 63, (reflWords.getD k []).length = m →
    ∀ y < 126, rpN k y = pv cs (reflAux cs k) y := by
  have h := checkTree_eq
  simp only [checkTree, List.all_eq_true, List.mem_range] at h
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro k hk hl y hy
    have hk' := h k hk
    rcases hw : reflWords.getD k [] with _ | ⟨j, rest⟩
    · rw [hw] at hk'
      simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hk'
      rw [hk' y hy, gvN_eq cs (reflSimple_lt k hk) hy, reflAux, hw]
      simp
    · rw [hw] at hk'
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
        List.mem_range] at hk'
      obtain ⟨⟨⟨⟨hp, hj⟩, hrest⟩, hsimple⟩, hy'⟩ := hk'
      rw [hy' y hy, reflAux_cons cs hw hrest hsimple, pv_mul cs _ _ hy,
        pv_mul cs _ _ (pv_lt cs _ hy), ← gvN_eq cs hj hy,
        ← ih rest.length (by rw [← hl, hw]; simp) _ hp (by rw [hrest]) _ (gvN_lt hj hy),
        gvN_eq cs hj]
      rw [ih rest.length (by rw [← hl, hw]; simp) _ hp (by rw [hrest]) _ (gvN_lt hj hy)]
      exact pv_lt cs _ (gvN_lt hj hy)

/-- `rpN k` is the permutation of the roots given by the reflection `k`. -/
theorem rpN_eq {k : ℕ} (hk : k < 63) {y : ℕ} (hy : y < 126) : rpN k y = pv cs (refl cs k) y := by
  rw [refl_eq cs hk]
  exact rpN_eq_aux cs _ k hk rfl y hy

omit cs in
theorem rpN_lt' : ∀ k < 63, ∀ y < 126, rpN k y < 126 := by decide +kernel

omit cs in
theorem rpN_lt {k : ℕ} (hk : k < 63) {y : ℕ} (hy : y < 126) : rpN k y < 126 := rpN_lt' k hk y hy

/-- Elements with the same permutation of the roots are equal. -/
theorem eq_of_pv {g g' : W} (h : ∀ y < 126, pv cs g y = pv cs g' y) : g = g' := by
  refine perm_injective cs (Equiv.ext fun y => Fin.ext ?_)
  have := h y y.isLt
  simpa [pv] using this

theorem refl_simple {j : ℕ} (hj : j < 7) :
    refl cs (simpleIdx.getD j 0) = cs.simple (letter 7 j) := by
  obtain ⟨h1, h2, h3⟩ := simpleIdx_spec j hj
  rw [refl_eq cs h1, reflAux, h2, h3]
  simp

theorem refl_cjSimple {j : ℕ} (hj : j < 7) {b : ℕ} (hb : b < 63) :
    cjN (simpleIdx.getD j 0) b < 63 ∧ refl cs (cjN (simpleIdx.getD j 0) b) =
      cs.simple (letter 7 j) * refl cs b * cs.simple (letter 7 j) := by
  have h := checkCjSimple_eq
  simp only [checkCjSimple, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨hlt, hy⟩ := h j hj b hb
  refine ⟨hlt, eq_of_pv cs fun y hy' => ?_⟩
  rw [← rpN_eq cs hlt hy', hy y hy', pv_mul cs _ _ hy', pv_mul cs _ _ (pv_lt cs _ hy'),
    ← gvN_eq cs hj hy', ← rpN_eq cs hb (gvN_lt hj hy'), ← gvN_eq cs hj (rpN_lt hb (gvN_lt hj hy'))]

/-- The reflections of `cs` are the elements `refl cs k`. -/
theorem isReflection_iff (t : W) : cs.IsReflection t ↔ t ∈ Set.range (refl cs) := by
  refine ⟨?_, fun ⟨k, hk⟩ => hk ▸ isReflection_refl cs k⟩
  rintro ⟨w, i, rfl⟩
  induction w using cs.simple_induction_left with
  | one =>
    refine ⟨simpleIdx.getD i 0, ?_⟩
    rw [refl_simple cs i.isLt, letter_of_lt]
    simp
  | mul_simple_left w j ih =>
    obtain ⟨b, hb⟩ := ih
    have hb' : b % 63 < 63 := Nat.mod_lt _ (by norm_num)
    obtain ⟨-, e⟩ := refl_cjSimple cs j.isLt hb'
    refine ⟨cjN (simpleIdx.getD j 0) (b % 63), ?_⟩
    rw [e, ← refl_mod, hb, letter_of_lt]
    simp only [mul_inv_rev, CoxeterSystem.inv_simple, mul_assoc]

theorem refl_inv (k : ℕ) : (refl cs k)⁻¹ = refl cs k :=
  inv_eq_of_mul_eq_one_right (refl_mul_self cs k)

theorem sig_eq {k : ℕ} (hk : k < 63) :
    sig k = pv cs (refl cs k) 0 + 126 * (pv cs (refl cs k) 1 + 126 * (pv cs (refl cs k) 2 +
      126 * pv cs (refl cs k) 4)) := by
  rw [sig, rpN_eq cs hk (by norm_num), rpN_eq cs hk (by norm_num), rpN_eq cs hk (by norm_num),
    rpN_eq cs hk (by norm_num)]

theorem refl_inj {k k' : ℕ} (hk : k < 63) (hk' : k' < 63) (h : refl cs k = refl cs k') :
    k = k' := by
  have e : sig k = sig k' := by rw [sig_eq cs hk, sig_eq cs hk', h]
  have := sig_nodup
  exact (this.getElem_inj_iff (i := k) (j := k') (hi := by simpa using hk)
    (hj := by simpa using hk')).1 (by simpa using e)

/-- `cjN` is the conjugation of reflections. -/
theorem refl_cj {a b : ℕ} (ha : a < 63) (hb : b < 63) :
    cjN a b < 63 ∧ refl cs (cjN a b) = refl cs a * refl cs b * (refl cs a)⁻¹ := by
  have h := checkCj_eq
  simp only [checkCj, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨hlt, hsig⟩ := h a ha b hb
  refine ⟨hlt, ?_⟩
  obtain ⟨k, hk⟩ := (isReflection_iff cs _).1 ((isReflection_refl cs b).conj (refl cs a))
  rw [refl_mod] at hk
  have hk' : k % 63 < 63 := Nat.mod_lt _ (by norm_num)
  have hpv : ∀ x < 126, pv cs (refl cs a * refl cs b * (refl cs a)⁻¹) x =
      rpN a (rpN b (rpN a x)) := by
    intro x hx
    rw [refl_inv, pv_mul cs _ _ hx, pv_mul cs _ _ (pv_lt cs _ hx), ← rpN_eq cs ha hx,
      ← rpN_eq cs hb (rpN_lt ha hx), ← rpN_eq cs ha (rpN_lt hb (rpN_lt ha hx))]
  have e : sig (k % 63) = sig (cjN a b) := by
    rw [hsig, sig_eq cs hk', hk, hpv 0 (by norm_num), hpv 1 (by norm_num), hpv 2 (by norm_num),
      hpv 4 (by norm_num)]
  have := sig_nodup
  have hkk : k % 63 = cjN a b := (this.getElem_inj_iff (i := k % 63) (j := cjN a b)
    (hi := by simpa using hk') (hj := by simpa using hlt)).1 (by simpa using e)
  rw [← hkk, hk]

end CoxeterMatrix.E₇
