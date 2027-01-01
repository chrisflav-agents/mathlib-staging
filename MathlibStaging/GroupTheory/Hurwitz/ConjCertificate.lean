/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.GroupTheory.Hurwitz.Certificate
public import MathlibStaging.GroupTheory.Hurwitz.Conj

/-!
# Certificates for Lewis's conjecture up to simultaneous conjugation

This file provides a second Boolean checker for Lewis's conjecture (`Hurwitz.LewisConjecture`),
proved correct once, in which the normal forms are only listed up to simultaneous conjugation
(`Hurwitz.lewisConjecture_of_conj_table`). It uses the tables `Hurwitz.Certificate.Tables` of
the group and its subgroups, and in addition a table `cjE` of the conjugation of the elements
of `T` by all elements of the group.

The certificate (`Hurwitz.ConjCertificate.Data`) consists of:

* a list of *representatives* `w`, lists of indices of elements of `T`, each with the index of
  the subgroup it generates;
* for every representative `w` and every `t < n` a braid word taking `w ++ [t]` to a conjugate
  `conj g w'` of a representative followed by pairs of equal elements (`checkRows`);
* for every representative `w`, words `u` in `T` with braid words taking `w` to its conjugate by
  the product `g_u` of `u`, and a list `A` of elements (a transversal) such that the products
  `a * g_{u₁} * ⋯ * g_{uₘ}` with `a ∈ A` cover the group (`cover`, a breadth-first search) and
  only `a = 1` has the invariants of `w`. Then every conjugate of `w` with the invariants of `w`
  is Hurwitz equivalent to `w`, and the invariants of `conj g w` only depend on the coset of `g`;
* a *canonical key* for each representative, the minimum over `g ∈ A` of the invariants of
  `conj g w` encoded as a natural number (`keyOf`); representatives with the same canonical key
  must be *joined*: `w ++ pairs x ∼ₕ conj g w' ++ pairs y` where both sides have the larger class
  counts of `w` and `conj g w'` (`Hurwitz.compatible_of_join`).

The invariants of `conj g w` are encoded by masks (`cjMask`), so that they do not depend on an
ordering of the classes: the mask of the elements of `T` in the generated subgroup, and the mask
of the elements of `T` in classes with an odd number of entries.
-/

@[expose] public section

namespace Hurwitz.ConjCertificate

open Hurwitz.Certificate Tables

/-- The data of a certificate up to conjugation, see the module docstring. -/
structure Data extends Tables where
  /-- `cjE e k` is the index of `elem e * ρ k * (elem e)⁻¹`. -/
  cjE : ℕ → ℕ → ℕ
  /-- The representatives, with the index of the subgroup they generate. -/
  reps : List (List ℕ × ℕ)
  /-- For every representative `w` and `t < n`: (index of the target representative `w'`, the
  index of the conjugator `g`, the list of pair elements, the braid word taking `w ++ [t]` to
  `conj g w' ++ pairs ps`, encoded in base `32` with digits `move + 1`). -/
  table : List (List (ℕ × ℕ × List ℕ × ℕ))
  /-- For every representative: words `u` in `T` and braid words (base `32`) taking it to its
  conjugate by the product of `u`. -/
  stab : List (List (List ℕ × ℕ))
  /-- For every representative: a transversal, starting with `0`. -/
  trans : List (List ℕ)
  /-- The number of iterations of the breadth-first search of `cover`. -/
  sfuel : ℕ
  /-- For every representative: its canonical key, and the index of an element realising it. -/
  canon : List (ℕ × ℕ)
  /-- Joins `(i, j, g, x, y, code)`: `code` takes `w_i ++ pairs x` to `conj g w_j ++ pairs y`. -/
  joins : List (ℕ × ℕ × ℕ × List ℕ × List ℕ × ℕ)

namespace Data

variable (D : Data)

/-- The representative with index `i`. -/
def rep (i : ℕ) : List ℕ × ℕ := D.reps.getD i ([], 0)

/-- Conjugation of a list by the element `e`. -/
def conjW (e : ℕ) (w : List ℕ) : List ℕ := w.map (D.cjE e)

/-- Conjugation of `k` by the product of the word `u`. -/
def conjU (u : List ℕ) (k : ℕ) : ℕ := u.foldr D.cj k

/-- Conjugation of a mask by the element `e`. -/
def cjMask (e m : ℕ) : ℕ := bitsOf ((D.elts m).map (D.cjE e))

/-- The mask of the elements of the classes `cls` with an odd number of entries in `w`. -/
def parMask (cls : List (ℕ × ℕ)) (w : List ℕ) : ℕ :=
  cls.foldr (fun c acc => if w.countP (c.2.testBit ·) % 2 = 1 then acc ||| c.2 else acc) 0

/-- The invariants of the conjugate by `e` of a list `w` with subgroup mask `m` and parity
mask `π`. -/
def keyOf (w : List ℕ) (m π e : ℕ) : ℕ :=
  D.prodIdx (D.conjW e w) + D.N * (D.cjMask e m + 2 ^ D.n * D.cjMask e π)

/-- Visit the products `e * g_u` for `u ∈ gens`, adding the new ones to the mask and to the
frontier. -/
def visit (gens : List (List ℕ)) (acc : ℕ × List ℕ) (e : ℕ) : ℕ × List ℕ :=
  gens.foldl (fun acc u =>
    let f := u.foldl D.rm e
    if acc.1.testBit f then acc else (acc.1 ||| 2 ^ f, f :: acc.2)) acc

/-- One step of the breadth-first search of `cover`: the new mask and frontier. -/
def coverStep (gens : List (List ℕ)) (s : ℕ × List ℕ) : ℕ × List ℕ :=
  s.2.foldl (D.visit gens) (s.1, [])

/-- The products `a * g_{u₁} * ⋯ * g_{uₘ}` with `a ∈ A` and `uᵢ ∈ gens`, as a mask of
elements. -/
def cover (A : List ℕ) (gens : List (List ℕ)) : ℕ := ((D.coverStep gens)^[D.sfuel] (bitsOf A, A)).1

/-- The check of a stabilizer generator of `w`. -/
def checkStabGen (w : List ℕ) (g : List ℕ × ℕ) : Bool :=
  g.1.all (decide <| · < D.n) && D.runBase 32 256 g.2 w == w.map (D.conjU g.1)

/-- The check of the representative with index `i`: it is a normal form as in
`Hurwitz.Certificate.Tables.checkNF`, the stabilizer generators are correct, the transversal
and the generators cover the group, only the first element `0` of the transversal preserves the
key, and the canonical key is the minimum of the keys of the conjugates by the transversal. -/
def checkRep (i : ℕ) : Bool :=
  let x := D.rep i
  let s := D.sub x.2
  let π := parMask s.2.2 x.1
  let gens := D.stab.getD i []
  let A := D.trans.getD i []
  let c := D.canon.getD i (0, 0)
  let k₀ := D.keyOf x.1 s.1 π 0
  D.checkNF x && gens.all (D.checkStabGen x.1) && decide (c.2 < D.N) &&
    D.keyOf x.1 s.1 π c.2 == c.1 &&
    A.all (fun a => decide (a < D.N) && decide (c.1 ≤ D.keyOf x.1 s.1 π a) &&
      (D.keyOf x.1 s.1 π a != k₀ || a == 0)) &&
    D.cover A (gens.map (·.1)) == 2 ^ D.N - 1

/-- The checks of the representatives with indices in `[lo, lo + len)`. -/
def checkReps (lo len : ℕ) : Bool := (List.range' lo len).all D.checkRep

/-- The check of one table entry for the representative `w` and `t`. -/
def checkEntry (w : List ℕ) (t : ℕ) (e : ℕ × ℕ × List ℕ × ℕ) : Bool :=
  let x := D.rep e.1
  decide (e.1 < D.reps.length) && decide (e.2.1 < D.N) &&
    D.runBase 32 256 e.2.2.2 (w ++ [t]) == D.conjW e.2.1 x.1 ++ pairs e.2.2.1 &&
    e.2.2.1.all ((D.cjMask e.2.1 (D.sub x.2).1).testBit ·)

/-- The check of the row of the table for the representative with index `i`. -/
def checkRow (i : ℕ) : Bool :=
  let row := D.table.getD i []
  row.length == D.n &&
    ((List.range D.n).zip row).all fun y => D.checkEntry (D.rep i).1 y.1 y.2

/-- The check of the rows with indices in `[lo, lo + len)`. -/
def checkRows (lo len : ℕ) : Bool := (List.range' lo len).all D.checkRow

/-- The check of a join. -/
def checkJoin (j : ℕ × ℕ × ℕ × List ℕ × List ℕ × ℕ) : Bool :=
  let u := (D.rep j.1).1
  let s := D.sub (D.rep j.1).2
  let v := D.conjW j.2.2.1 (D.rep j.2.1).1
  let xs := j.2.2.2.1
  let ys := j.2.2.2.2.1
  decide (j.1 < D.reps.length) && decide (j.2.1 < D.reps.length) && decide (j.2.2.1 < D.N) &&
    xs.all (s.1.testBit ·) && ys.all (s.1.testBit ·) &&
    ys.all ((D.cjMask j.2.2.1 (D.sub (D.rep j.2.1).2).1).testBit ·) &&
    D.runBase 32 256 j.2.2.2.2.2 (u ++ pairs xs) == v ++ pairs ys &&
    s.2.2.all fun c =>
      let cu := u.countP (c.2.testBit ·)
      let cv := v.countP (c.2.testBit ·)
      cu + 2 * xs.countP (c.2.testBit ·) == max cu cv &&
        cv + 2 * ys.countP (c.2.testBit ·) == max cu cv

/-- Whether the representatives `i` and `j` are joined. -/
def joined (i j : ℕ) : Bool :=
  D.joins.any fun jn => (jn.1 == i && jn.2.1 == j) || (jn.1 == j && jn.2.1 == i)

/-- Representatives with the same canonical key are joined. -/
def canonOK : List (ℕ × ℕ) → Bool
  | [] => true
  | a :: l => l.all (fun b => a.1 != b.1 || D.joined a.2 b.2) && canonOK l

/-- The checks on the joins, on the canonical keys and that `[]` is a representative. -/
def checkJoins : Bool :=
  D.joins.all D.checkJoin && D.canon.length == D.reps.length &&
    D.canonOK ((D.canon.map (·.1)).zip (List.range D.reps.length)) && D.reps.any (·.1 == [])

end Data

/-! ### Soundness of the checker -/

namespace Data

/-- The representative with index `i`, as a list of elements of `G`. -/
abbrev W {G : Type*} (D : Data) (ρ : ℕ → G) (i : ℕ) : List G := (D.rep i).1.map ρ

variable {D : Data} {G : Type*} [Group G]

variable (D) in
/-- The specification of the tables of `D`, see `Hurwitz.Certificate.Tables.IsModel`: in
addition, `elem` is surjective and `cjE` is the conjugation by elements. -/
structure IsModel (elem ρ : ℕ → G) : Prop extends D.toTables.IsModel elem ρ where
  elem_surj : ∀ x : G, ∃ e < D.N, elem e = x
  cjE_lt : ∀ e < D.N, ∀ k < D.n, D.cjE e k < D.n
  ρ_cjE : ∀ e < D.N, ∀ k < D.n, ρ (D.cjE e k) = elem e * ρ k * (elem e)⁻¹

variable {elem ρ : ℕ → G} (hM : D.IsModel elem ρ)
include hM

/-! #### Conjugation -/

theorem map_conjW {e : ℕ} (he : e < D.N) {l : List ℕ} (hl : ∀ k ∈ l, k < D.n) :
    (D.conjW e l).map ρ = conj (elem e) (l.map ρ) := by
  simp only [conjW, conj, List.map_map]
  exact List.map_congr_left fun k hk => hM.ρ_cjE e he k (hl k hk)

theorem conjW_lt {e : ℕ} (he : e < D.N) {l : List ℕ} (hl : ∀ k ∈ l, k < D.n) :
    ∀ k ∈ D.conjW e l, k < D.n := by
  intro k hk
  obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hk
  exact hM.cjE_lt e he k' (hl k' hk')

theorem conjU_spec {u : List ℕ} (hu : ∀ x ∈ u, x < D.n) {k : ℕ} (hk : k < D.n) :
    D.conjU u k < D.n ∧ ρ (D.conjU u k) = (u.map ρ).prod * ρ k * ((u.map ρ).prod)⁻¹ := by
  induction u with
  | nil => simpa [conjU] using hk
  | cons x u ih =>
    have hx := hu x (by simp)
    obtain ⟨h1, h2⟩ := ih fun y hy => hu y (by simp [hy])
    simp only [conjU, List.foldr_cons] at h1 h2 ⊢
    refine ⟨hM.cj_lt x hx _ h1, ?_⟩
    rw [hM.ρ_cj x hx _ h1, h2]
    simp [mul_assoc]

omit hM in
theorem testBit_cjMask {e m k : ℕ} :
    (D.cjMask e m).testBit k = true ↔ ∃ k' < D.n, m.testBit k' = true ∧ D.cjE e k' = k := by
  simp only [cjMask, testBit_bitsOf, List.mem_map, mem_elts]
  exact ⟨fun ⟨a, ⟨h1, h2⟩, h3⟩ => ⟨a, h1, h2, h3⟩, fun ⟨a, h1, h2, h3⟩ => ⟨a, ⟨h1, h2⟩, h3⟩⟩

theorem cjMask_lt {e m : ℕ} (he : e < D.N) : D.cjMask e m < 2 ^ D.n := by
  unfold cjMask
  have : ∀ k ∈ (D.elts m).map (D.cjE e), k < D.n := by
    intro k hk
    obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hk
    exact hM.cjE_lt e he k' (mem_elts.1 hk').1
  generalize (D.elts m).map (D.cjE e) = l at this
  induction l with
  | nil => simp [bitsOf]
  | cons k l ih =>
    simp only [bitsOf, List.foldr_cons] at ih ⊢
    exact Nat.or_lt_two_pow (ih fun k hk => this k (by simp [hk]))
      (Nat.pow_lt_pow_right (by norm_num) (this k (by simp)))

/-- An inverse of the element `e`, as an index. -/
theorem exists_inv (e : ℕ) : ∃ f < D.N, elem f = (elem e)⁻¹ := hM.elem_surj _

theorem cjE_cjE (hb : D.toTables.checkBasic = true) {e f : ℕ} (he : e < D.N) (hf : f < D.N)
    (hef : elem f = (elem e)⁻¹) {k : ℕ} (hk : k < D.n) : D.cjE e (D.cjE f k) = k := by
  refine ρ_injOn hM.toIsModel hb (hM.cjE_lt e he _ (hM.cjE_lt f hf k hk)) hk ?_
  rw [hM.ρ_cjE e he _ (hM.cjE_lt f hf k hk), hM.ρ_cjE f hf k hk, hef]
  group

theorem cjE_cjE' (hb : D.toTables.checkBasic = true) {e f : ℕ} (he : e < D.N) (hf : f < D.N)
    (hef : elem f = (elem e)⁻¹) {k : ℕ} (hk : k < D.n) : D.cjE f (D.cjE e k) = k := by
  refine ρ_injOn hM.toIsModel hb (hM.cjE_lt f hf _ (hM.cjE_lt e he k hk)) hk ?_
  rw [hM.ρ_cjE f hf _ (hM.cjE_lt e he k hk), hM.ρ_cjE e he k hk, hef]
  group

theorem testBit_cjMask_iff (hb : D.toTables.checkBasic = true) {e f : ℕ} (he : e < D.N)
    (hf : f < D.N) (hef : elem f = (elem e)⁻¹) {m k : ℕ} (hk : k < D.n) :
    (D.cjMask e m).testBit k = true ↔ m.testBit (D.cjE f k) = true := by
  rw [testBit_cjMask]
  constructor
  · rintro ⟨k', hk', hm, rfl⟩
    rwa [cjE_cjE' hM hb he hf hef hk']
  · intro h
    exact ⟨_, hM.cjE_lt f hf k hk, h, cjE_cjE hM hb he hf hef hk⟩

/-! #### The keys of conjugates of representatives -/

variable (hb : D.toTables.checkBasic = true) (hs : D.toTables.checkSubs = true)
include hb hs

/-- The mask of the subgroup generated by a conjugate of a normal form. -/
theorem testBit_cjMask_sub {x : List ℕ × ℕ} (hx : D.NFOK x) {e : ℕ} (he : e < D.N) {k : ℕ}
    (hk : k < D.n) : (D.cjMask e (D.sub x.2).1).testBit k = true ↔
      ρ k ∈ closure (conj (elem e) (x.1.map ρ)) := by
  obtain ⟨f, hf, hef⟩ := exists_inv hM e
  rw [testBit_cjMask_iff hM hb he hf hef hk,
    ← mem_closure_iff hM.toIsModel hb hs hx (hM.cjE_lt f hf k hk), hM.ρ_cjE f hf k hk, hef,
    mem_closure_conj, inv_inv]

omit hM hb hs in
theorem testBit_parMask {cls : List (ℕ × ℕ)} {w : List ℕ} {k : ℕ} :
    (parMask cls w).testBit k = true ↔
      ∃ c ∈ cls, w.countP (c.2.testBit ·) % 2 = 1 ∧ c.2.testBit k = true := by
  induction cls with
  | nil => simp [parMask]
  | cons c cls ih =>
    simp only [parMask, List.foldr_cons] at ih ⊢
    split_ifs with h
    · rw [Nat.testBit_or, Bool.or_eq_true, ih]
      constructor
      · rintro (⟨c', hc', h'⟩ | h')
        · exact ⟨c', by simp [hc'], h'⟩
        · exact ⟨c, by simp, h, h'⟩
      · rintro ⟨c', hc', h'⟩
        rcases List.mem_cons.1 hc' with rfl | hc'
        · exact Or.inr h'.2
        · exact Or.inl ⟨c', hc', h'⟩
    · rw [ih]
      constructor
      · rintro ⟨c', hc', h'⟩
        exact ⟨c', by simp [hc'], h'⟩
      · rintro ⟨c', hc', h'⟩
        rcases List.mem_cons.1 hc' with rfl | hc'
        · exact absurd h'.1 h
        · exact ⟨c', hc', h'⟩

omit hM hb hs in
/-- The class of `k` is unique. -/
theorem eq_of_testBit {s : ℕ × ℕ × List (ℕ × ℕ)} (hsub : D.SubOK s) {k : ℕ} (hk : k < D.n)
    (hm : s.1.testBit k = true) {c c' : ℕ × ℕ} (hc : c ∈ s.2.2) (hc' : c' ∈ s.2.2)
    (h : c.2.testBit k = true) (h' : c'.2.testBit k = true) : c = c' := by
  obtain ⟨d, hd⟩ := List.length_eq_one_iff.1 (hsub.unique k hk hm)
  have h1 : c ∈ s.2.2.filter fun c => c.2.testBit k := by simp [hc, h]
  have h2 : c' ∈ s.2.2.filter fun c => c.2.testBit k := by simp [hc', h']
  rw [hd, List.mem_singleton] at h1 h2
  rw [h1, h2]

omit hM hb hs in
theorem exists_class {s : ℕ × ℕ × List (ℕ × ℕ)} (hsub : D.SubOK s) {k : ℕ} (hk : k < D.n)
    (hm : s.1.testBit k = true) : ∃ c ∈ s.2.2, c.2.testBit k = true := by
  have hu := hsub.unique k hk hm
  rcases h' : s.2.2.filter fun c => c.2.testBit k with _ | ⟨c, _⟩
  · simp [h'] at hu
  · have : c ∈ s.2.2.filter fun c => c.2.testBit k := h' ▸ List.mem_cons_self
    simp only [List.mem_filter] at this
    exact ⟨c, this⟩

open scoped Classical in
/-- The parity mask of a conjugate of a normal form. -/
theorem testBit_cjMask_par {x : List ℕ × ℕ} (hx : D.NFOK x) {e : ℕ} (he : e < D.N) {k : ℕ}
    (hk : k < D.n) (hkH : ρ k ∈ closure (conj (elem e) (x.1.map ρ))) {H : Subgroup G}
    (hH : closure (conj (elem e) (x.1.map ρ)) = H) :
    (D.cjMask e (parMask (D.sub x.2).2.2 x.1)).testBit k = true ↔
      (classes H (conj (elem e) (x.1.map ρ))).count (Quotient.mk _ (ρ k)) % 2 = 1 := by
  subst hH
  have hsub := subOK_sub hs hx.lt
  obtain ⟨f, hf, hef⟩ := exists_inv hM e
  set k' := D.cjE f k
  have hk' : k' < D.n := hM.cjE_lt f hf k hk
  have hρ : ρ k' = (elem e)⁻¹ * ρ k * elem e := by
    rw [hM.ρ_cjE f hf k hk, hef, inv_inv]
  have hm : (D.sub x.2).1.testBit k' = true := by
    rw [← mem_closure_iff hM.toIsModel hb hs hx hk', hρ]
    exact mem_closure_conj.1 hkH
  obtain ⟨c, hc, hck⟩ := exists_class hsub hk' hm
  rw [testBit_cjMask_iff hM hb he hf hef hk, count_classes_conj, ← hρ,
    (mk_eq_mk_iff_testBit hM.toIsModel hb hs hx hc hk' hm).2 hck,
    count_classes hM.toIsModel hb hs hx hc, testBit_parMask]
  constructor
  · rintro ⟨c', hc', hodd, hbit⟩
    rwa [eq_of_testBit hsub hk' hm hc hc' hck hbit]
  · intro h
    exact ⟨c, hc, h, hck⟩

omit [Group G] hM hb in
theorem parMask_sub {x : List ℕ × ℕ} (hx : D.NFOK x) {k : ℕ}
    (h : (parMask (D.sub x.2).2.2 x.1).testBit k = true) : (D.sub x.2).1.testBit k = true := by
  obtain ⟨c, hc, -, hk⟩ := testBit_parMask.1 h
  exact (subOK_sub hs hx.lt).cls_sub c hc k hk

open scoped Classical in
/-- **The key of a conjugate of a normal form is determined by its invariants.** -/
theorem keyOf_eq {x y : List ℕ × ℕ} (hx : D.NFOK x) (hy : D.NFOK y) {e f : ℕ} (he : e < D.N)
    (hf : f < D.N) (h : SameInv (conj (elem e) (x.1.map ρ)) (conj (elem f) (y.1.map ρ))) :
    D.keyOf x.1 (D.sub x.2).1 (parMask (D.sub x.2).2.2 x.1) e =
      D.keyOf y.1 (D.sub y.2).1 (parMask (D.sub y.2).2.2 y.1) f := by
  obtain ⟨hprod, hcl, hpar⟩ := h
  have hxn : ∀ k ∈ x.1, k < D.n := fun k hk => lt_of_mem_nf hs hx hk
  have hyn : ∀ k ∈ y.1, k < D.n := fun k hk => lt_of_mem_nf hs hy hk
  have hp : D.prodIdx (D.conjW e x.1) = D.prodIdx (D.conjW f y.1) := by
    unfold prodIdx
    have h1 := prodIdx_spec hM.toIsModel hb (conjW_lt hM he hxn) 0 (N_pos hb)
    have h2 := prodIdx_spec hM.toIsModel hb (conjW_lt hM hf hyn) 0 (N_pos hb)
    rw [hM.elem_zero, one_mul, map_conjW hM he hxn] at h1
    rw [hM.elem_zero, one_mul, map_conjW hM hf hyn] at h2
    exact hM.elem_inj _ h1.1 _ h2.1 (by rw [h1.2, h2.2, hprod])
  have hbits : ∀ {a b : ℕ}, a < 2 ^ D.n → b < 2 ^ D.n →
      (∀ k < D.n, a.testBit k = true ↔ b.testBit k = true) → a = b := by
    intro a b ha hb' h
    refine Nat.eq_of_testBit_eq fun k => ?_
    by_cases hk : k < D.n
    · exact Bool.eq_iff_iff.2 (h k hk)
    · push Not at hk
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right two_pos hk)),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hb' (Nat.pow_le_pow_right two_pos hk))]
  have hm : D.cjMask e (D.sub x.2).1 = D.cjMask f (D.sub y.2).1 :=
    hbits (cjMask_lt hM he) (cjMask_lt hM hf) fun k hk => by
      rw [testBit_cjMask_sub hM hb hs hx he hk, testBit_cjMask_sub hM hb hs hy hf hk, hcl]
  have hπ : D.cjMask e (parMask (D.sub x.2).2.2 x.1) = D.cjMask f (parMask (D.sub y.2).2.2 y.1) :=
    hbits (cjMask_lt hM he) (cjMask_lt hM hf) fun k hk => by
      by_cases hkH : ρ k ∈ closure (conj (elem e) (x.1.map ρ))
      · rw [testBit_cjMask_par hM hb hs hx he hk hkH rfl,
          testBit_cjMask_par hM hb hs hy hf hk (hcl ▸ hkH) hcl.symm,
          ← Nat.odd_iff, ← Nat.odd_iff, ← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd,
          hpar (Quotient.mk _ (ρ k))]
      · have hkH' : ρ k ∉ closure (conj (elem f) (y.1.map ρ)) := hcl ▸ hkH
        have : ∀ {z : List ℕ × ℕ} {g : ℕ}, D.NFOK z → g < D.N →
            ρ k ∉ closure (conj (elem g) (z.1.map ρ)) →
            (D.cjMask g (parMask (D.sub z.2).2.2 z.1)).testBit k = false := by
          intro z g hz hg hkz
          rw [← Bool.not_eq_true]
          intro h'
          obtain ⟨k', hk', hbit, rfl⟩ := testBit_cjMask.1 h'
          exact hkz ((testBit_cjMask_sub hM hb hs hz hg (hM.cjE_lt g hg k' hk')).1
            (testBit_cjMask.2 ⟨k', hk', parMask_sub hs hz hbit, rfl⟩))
        rw [this hx he hkH, this hy hf hkH']
  simp only [keyOf, hp, hm, hπ]

/-! #### The checks -/

omit [Group G] hM hb hs in
theorem cover_induction {A : List ℕ} {gens : List (List ℕ)} (P : ℕ → Prop) (hA : ∀ a ∈ A, P a)
    (hstep : ∀ e, P e → ∀ u ∈ gens, P (u.foldl D.rm e)) :
    ∀ e, (D.cover A gens).testBit e = true → P e := by
  let Inv : ℕ × List ℕ → Prop := fun s => (∀ f, s.1.testBit f = true → P f) ∧ ∀ f ∈ s.2, P f
  have hvisit : ∀ e, P e → ∀ acc, Inv acc → Inv (D.visit gens acc e) := by
    intro e he
    suffices ∀ gs : List (List ℕ), (∀ u ∈ gs, u ∈ gens) → ∀ acc, Inv acc →
        Inv (gs.foldl (fun acc u =>
          if acc.1.testBit (u.foldl D.rm e) then acc
          else (acc.1 ||| 2 ^ (u.foldl D.rm e), u.foldl D.rm e :: acc.2)) acc) from
      this gens (fun _ h => h)
    intro gs
    induction gs with
    | nil => exact fun _ acc h => h
    | cons u gs ih =>
      intro hgs acc hacc
      refine ih (fun v hv => hgs v (by simp [hv])) _ ?_
      have hu := hstep e he u (hgs u (by simp))
      beta_reduce
      split_ifs
      · exact hacc
      · refine ⟨fun f hf => ?_, fun f hf => ?_⟩
        · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hf
          rcases hf with hf | rfl
          · exact hacc.1 f hf
          · exact hu
        · rcases List.mem_cons.1 hf with rfl | hf
          · exact hu
          · exact hacc.2 f hf
  have hstep' : ∀ s, Inv s → Inv (D.coverStep gens s) := by
    intro s hs
    unfold coverStep
    suffices ∀ l : List ℕ, (∀ f ∈ l, P f) → ∀ acc, Inv acc → Inv (l.foldl (D.visit gens) acc) from
      this s.2 hs.2 _ ⟨hs.1, by simp⟩
    intro l
    induction l with
    | nil => exact fun _ acc h => h
    | cons e l ih =>
      intro hl acc hacc
      exact ih (fun f hf => hl f (by simp [hf])) _ (hvisit e (hl e (by simp)) acc hacc)
  have : Inv ((D.coverStep gens)^[D.sfuel] (bitsOf A, A)) := by
    induction D.sfuel with
    | zero => exact ⟨fun f hf => hA f ((testBit_bitsOf A f).1 hf), hA⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hstep' _ ih
  exact this.1

/-- The facts extracted from `checkRep`. -/
theorem checkRep_spec {i : ℕ} (h : D.checkRep i = true) :
    D.NFOK (D.rep i) ∧ (D.canon.getD i (0, 0)).2 < D.N ∧
      D.keyOf (D.rep i).1 (D.sub (D.rep i).2).1 (parMask (D.sub (D.rep i).2).2.2 (D.rep i).1)
        (D.canon.getD i (0, 0)).2 = (D.canon.getD i (0, 0)).1 ∧
      ∀ e < D.N, (D.canon.getD i (0, 0)).1 ≤
        D.keyOf (D.rep i).1 (D.sub (D.rep i).2).1 (parMask (D.sub (D.rep i).2).2.2 (D.rep i).1) e ∧
      (D.keyOf (D.rep i).1 (D.sub (D.rep i).2).1 (parMask (D.sub (D.rep i).2).2.2 (D.rep i).1) e =
        D.keyOf (D.rep i).1 (D.sub (D.rep i).2).1
          (parMask (D.sub (D.rep i).2).2.2 (D.rep i).1) 0 →
        (((D.rep i).1.map ρ) ∼ₕ conj (elem e) ((D.rep i).1.map ρ))) := by
  simp only [checkRep, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨hnf, hgens⟩, hc⟩, hck⟩, hA⟩, hcov⟩ := h
  have hx := nfOK_of_checkNF hnf
  refine ⟨hx, hc, hck, ?_⟩
  have hwn : ∀ k ∈ (D.rep i).1, k < D.n := fun k hk => lt_of_mem_nf hs hx hk
  set W₀ := (D.rep i).1.map ρ
  set key := D.keyOf (D.rep i).1 (D.sub (D.rep i).2).1 (parMask (D.sub (D.rep i).2).2.2 (D.rep i).1)
  -- the stabilizer generators
  have hU : ∀ g ∈ D.stab.getD i [], (∀ x ∈ g.1, x < D.n) ∧ W₀ ∼ₕ conj ((g.1.map ρ).prod) W₀ := by
    intro g hg
    have hg' := hgens g hg
    simp only [checkStabGen, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hg'
    obtain ⟨hun, hrun⟩ := hg'
    refine ⟨hun, ?_⟩
    have hmove := runBase_equiv hM.toIsModel 32 256 g.2 hwn
    rw [hrun, List.map_map] at hmove
    have hconj : ((D.rep i).1.map (ρ ∘ D.conjU g.1)) = conj ((g.1.map ρ).prod) W₀ := by
      simp only [W₀, conj, List.map_map]
      exact List.map_congr_left fun k hk => (conjU_spec hM hun (hwn k hk)).2
    rwa [hconj] at hmove
  -- the cover
  have hP := cover_induction (D := D) (A := D.trans.getD i [])
    (gens := (D.stab.getD i []).map (·.1))
    (fun e => e < D.N ∧ ∃ a ∈ D.trans.getD i [], ∃ g : G, elem e = elem a * g ∧ W₀ ∼ₕ conj g W₀)
    (fun a ha => ⟨(hA a ha).1.1, a, ha, 1, by simp, by simp only [conj_one]; rfl⟩) (by
      rintro e ⟨he, a, ha, g, hg, hW⟩ u hu
      obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hu
      obtain ⟨hun, hW'⟩ := hU g' hg'
      obtain ⟨h1, h2⟩ := prodIdx_spec hM.toIsModel hb hun e he
      refine ⟨h1, a, ha, g * (g'.1.map ρ).prod, by rw [h2, hg, mul_assoc], ?_⟩
      rw [← conj_conj]
      exact hW.trans (hW'.conj g))
  intro e he
  have hbit : (D.cover (D.trans.getD i []) ((D.stab.getD i []).map (·.1))).testBit e = true := by
    rw [hcov, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact he
  obtain ⟨-, a, ha, g, hg, hW⟩ := hP e hbit
  obtain ⟨⟨haN, hca⟩, ha0⟩ := hA a ha
  have hkey : key e = key a := by
    refine keyOf_eq hM hb hs hx hx he haN ?_
    rw [hg, ← conj_conj]
    exact SameInv.of_equiv (hW.symm.conj _)
  refine ⟨hkey ▸ hca, fun h0 => ?_⟩
  have : a = 0 := ha0.resolve_left (not_not.2 (hkey ▸ h0))
  subst this
  rw [hg, hM.elem_zero, one_mul]
  exact hW

/-- Conjugates of a representative with the same invariants are Hurwitz equivalent. -/
theorem equiv_of_sameInv {i : ℕ} (h : D.checkRep i = true) {a : G}
    (ha : SameInv ((D.rep i).1.map ρ) (conj a ((D.rep i).1.map ρ))) :
    (D.rep i).1.map ρ ∼ₕ conj a ((D.rep i).1.map ρ) := by
  obtain ⟨hx, -, -, hall⟩ := checkRep_spec hM hb hs h
  obtain ⟨e, he, rfl⟩ := hM.elem_surj a
  refine (hall e he).2 (keyOf_eq hM hb hs hx hx he (N_pos hb) ?_)
  rw [hM.elem_zero, conj_one]
  exact ha.symm

/-- Representatives with conjugates with the same invariants have the same canonical key. -/
theorem canon_eq {i j : ℕ} (hi : D.checkRep i = true) (hj : D.checkRep j = true) {a : G}
    (ha : SameInv ((D.rep i).1.map ρ) (conj a ((D.rep j).1.map ρ))) :
    (D.canon.getD i (0, 0)).1 = (D.canon.getD j (0, 0)).1 := by
  obtain ⟨hx, hci, hcki, halli⟩ := checkRep_spec hM hb hs hi
  obtain ⟨hy, hcj, hckj, hallj⟩ := checkRep_spec hM hb hs hj
  have le : ∀ {i j : ℕ} {a : G}, D.checkRep i = true → D.checkRep j = true →
      SameInv ((D.rep i).1.map ρ) (conj a ((D.rep j).1.map ρ)) →
      (D.canon.getD j (0, 0)).1 ≤ (D.canon.getD i (0, 0)).1 := by
    intro i j a hi hj ha
    obtain ⟨hx, hci, hcki, -⟩ := checkRep_spec hM hb hs hi
    obtain ⟨hy, -, -, hallj⟩ := checkRep_spec hM hb hs hj
    set e := (D.canon.getD i (0, 0)).2
    obtain ⟨f, hf, hef⟩ := hM.elem_surj (elem e * a)
    rw [← hcki, keyOf_eq hM hb hs hx hy hci hf (by rw [hef, ← conj_conj]; exact ha.conj _)]
    exact (hallj f hf).1
  exact le_antisymm (le hj hi (by simpa using (ha.conj a⁻¹).symm)) (le hi hj ha)

omit [Group G] hM hb hs in
theorem canonOK_iff {l : List (ℕ × ℕ)} :
    D.canonOK l = true ↔ l.Pairwise fun a b => a.1 ≠ b.1 ∨ D.joined a.2 b.2 = true := by
  induction l with
  | nil => simp [canonOK]
  | cons a l ih =>
    simp only [canonOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
      ih, List.pairwise_cons]

omit hb hs in
theorem involutive : ∀ t ∈ Set.range ρ, t * t = 1 := by
  rintro _ ⟨k, rfl⟩
  exact hM.ρ_sq k

omit hs in
theorem conj_mem_range (a : G) : ∀ t ∈ Set.range ρ, a * t * a⁻¹ ∈ Set.range ρ := by
  rintro _ ⟨k, rfl⟩
  obtain ⟨e, he, rfl⟩ := hM.elem_surj a
  have hk : k % D.n < D.n := Nat.mod_lt _ (n_pos hb)
  exact ⟨D.cjE e (k % D.n), by rw [hM.ρ_cjE e he _ hk, ← hM.ρ_mod k]⟩

open scoped Classical in
/-- The facts extracted from `checkJoin`. -/
theorem compatible_of_checkJoin {jn : ℕ × ℕ × ℕ × List ℕ × List ℕ × ℕ}
    (hjn : D.checkJoin jn = true) (hri : D.checkRep jn.1 = true) (hrj : D.checkRep jn.2.1 = true) :
    SameInv (D.W ρ jn.1) (conj (elem jn.2.2.1) (D.W ρ jn.2.1)) ∧
      Compatible (Set.range ρ) (D.W ρ jn.1) (conj (elem jn.2.2.1) (D.W ρ jn.2.1)) := by
  obtain ⟨i, j, g, xs, ys, code⟩ := jn
  simp only [checkJoin, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hjn
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, hg⟩, hxs⟩, hys⟩, hys'⟩, hrun⟩, hcnt⟩ := hjn
  have hx := (checkRep_spec hM hb hs hri).1
  have hy := (checkRep_spec hM hb hs hrj).1
  have hsub := subOK_sub hs hx.lt
  set u := (D.rep i).1
  set v := D.conjW g (D.rep j).1
  have hun : ∀ k ∈ u, k < D.n := fun k hk => lt_of_mem_nf hs hx hk
  have hyn : ∀ k ∈ (D.rep j).1, k < D.n := fun k hk => lt_of_mem_nf hs hy hk
  have hvn : ∀ k ∈ v, k < D.n := conjW_lt hM hg hyn
  have hxsn : ∀ k ∈ xs, k < D.n := fun k hk => lt_of_testBit hsub.lt (hxs k hk)
  have hysn : ∀ k ∈ ys, k < D.n := fun k hk => lt_of_testBit hsub.lt (hys k hk)
  have hv : v.map ρ = conj (elem g) (D.W ρ j) := map_conjW hM hg hyn
  have hequiv : D.W ρ i ++ pairs (xs.map ρ) ∼ₕ conj (elem g) (D.W ρ j) ++ pairs (ys.map ρ) := by
    have hl : ∀ k ∈ u ++ pairs xs, k < D.n := by
      intro k hk
      simp only [List.mem_append, mem_pairs] at hk
      exact hk.elim (hun k) (hxsn k)
    have := runBase_equiv hM.toIsModel 32 256 code hl
    rw [hrun] at this
    simpa only [List.map_append, map_pairs, hv] using this
  have hT := involutive hM
  have hTc := conj_mem_range hM hb
  have hxT : ∀ r ∈ xs.map ρ, r ∈ Set.range ρ ∧ r ∈ closure (D.W ρ i) := by
    intro r hr
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hr
    exact ⟨⟨k, rfl⟩, mem_closure_of_testBit hM.toIsModel hs hx (hxs k hk)⟩
  have hyT : ∀ r ∈ ys.map ρ, r ∈ Set.range ρ ∧ r ∈ closure (D.W ρ i) := by
    intro r hr
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hr
    exact ⟨⟨k, rfl⟩, mem_closure_of_testBit hM.toIsModel hs hx (hys k hk)⟩
  have hyT' : ∀ r ∈ ys.map ρ, r ∈ Set.range ρ ∧ r ∈ closure (conj (elem g) (D.W ρ j)) := by
    intro r hr
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hr
    exact ⟨⟨k, rfl⟩, (testBit_cjMask_sub hM hb hs hy hg (hysn k hk)).1 (hys' k hk)⟩
  have hsame := sameInv_append_pairs hT hxT hyT' hequiv
  refine ⟨hsame, compatible_of_join hT hTc hsame.2.1 hxT hyT (fun q => ?_) hequiv⟩
  -- the class counts
  have hvs : ∀ k ∈ v, k < D.n ∧ (D.sub (D.rep i).2).1.testBit k = true := by
    intro k hk
    refine ⟨hvn k hk, (mem_closure_iff hM.toIsModel hb hs hx (hvn k hk)).1 ?_⟩
    rw [hsame.2.1, ← hv]
    exact Hurwitz.mem_closure (List.mem_map_of_mem hk)
  have hus : ∀ k ∈ u, k < D.n ∧ (D.sub (D.rep i).2).1.testBit k = true :=
    fun k hk => ⟨hun k hk, hx.sub k hk⟩
  have hxss : ∀ k ∈ xs, k < D.n ∧ (D.sub (D.rep i).2).1.testBit k = true :=
    fun k hk => ⟨hxsn k hk, hxs k hk⟩
  have hyss : ∀ k ∈ ys, k < D.n ∧ (D.sub (D.rep i).2).1.testBit k = true :=
    fun k hk => ⟨hysn k hk, hys k hk⟩
  rw [← hv]
  by_cases hq : ∃ k < D.n, (D.sub (D.rep i).2).1.testBit k = true ∧ Quotient.mk _ (ρ k) = q
  · obtain ⟨k, hk, hkm, rfl⟩ := hq
    obtain ⟨c, hc, hck⟩ := exists_class hsub hk hkm
    rw [(mk_eq_mk_iff_testBit hM.toIsModel hb hs hx hc hk hkm).2 hck]
    simp only [W, count_classes hM.toIsModel hb hs hx hc,
      count_classes_of_mem hM.toIsModel hb hs hx hc hvs,
      count_classes_of_mem hM.toIsModel hb hs hx hc hxss,
      count_classes_of_mem hM.toIsModel hb hs hx hc hyss]
    exact ⟨(hcnt c hc).1, (hcnt c hc).2⟩
  · have zero : ∀ {L : List ℕ}, (∀ k ∈ L, k < D.n ∧ (D.sub (D.rep i).2).1.testBit k = true) →
        (classes (closure (D.W ρ i)) (L.map ρ)).count q = 0 := by
      intro L hL
      refine Multiset.count_eq_zero.2 fun hmem => hq ?_
      obtain ⟨k, hk, e⟩ := List.mem_map.1 (by simpa [classes] using hmem)
      exact ⟨k, (hL k hk).1, (hL k hk).2, e⟩
    simp only [W] at zero ⊢
    rw [zero hus, zero hvs, zero hxss, zero hyss]
    simp

/-- The compatibility of conjugates of representatives with the same invariants, given a join
of the two representatives. -/
theorem compatible_of_mem_joins (hr : ∀ i < D.reps.length, D.checkRep i = true)
    (hj : ∀ jn ∈ D.joins, D.checkJoin jn = true) {jn : ℕ × ℕ × ℕ × List ℕ × List ℕ × ℕ}
    (hjn : jn ∈ D.joins) {a : G} (h : SameInv (D.W ρ jn.1) (conj a (D.W ρ jn.2.1))) :
    Compatible (Set.range ρ) (D.W ρ jn.1) (conj a (D.W ρ jn.2.1)) := by
  have hjn' := hj jn hjn
  have hlt : jn.1 < D.reps.length ∧ jn.2.1 < D.reps.length := by
    simp only [checkJoin, Bool.and_eq_true, decide_eq_true_eq] at hjn'
    exact ⟨hjn'.1.1.1.1.1.1.1, hjn'.1.1.1.1.1.1.2⟩
  have hri := hr _ hlt.1
  have hrj := hr _ hlt.2
  obtain ⟨hS, hC⟩ := compatible_of_checkJoin hM hb hs hjn' hri hrj
  set g := elem jn.2.2.1
  have h₁ : SameInv (D.W ρ jn.2.1) (conj (g⁻¹ * a) (D.W ρ jn.2.1)) := by
    have := (hS.symm.trans h).conj g⁻¹
    simpa using this
  have h₂ := (equiv_of_sameInv hM hb hs hrj h₁).conj g
  simp only [conj_conj, mul_inv_cancel_left] at h₂
  exact hC.trans_equiv h₂ hS.2.1.symm

/-- **Compatibility of representatives.** -/
theorem compatible_conj (hr : ∀ i < D.reps.length, D.checkRep i = true)
    (hj : D.checkJoins = true) {i j : ℕ} (hi : i < D.reps.length) (hj' : j < D.reps.length)
    {a : G} (h : SameInv (D.W ρ i) (conj a (D.W ρ j))) :
    Compatible (Set.range ρ) (D.W ρ i) (conj a (D.W ρ j)) := by
  have hT := involutive hM
  by_cases hij : i = j
  · subst hij
    exact compatible_of_equiv hT (equiv_of_sameInv hM hb hs (hr i hi) h)
  simp only [checkJoins, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, canonOK_iff] at hj
  obtain ⟨⟨⟨hjoins, hcl⟩, hcan⟩, -⟩ := hj
  have hc := canon_eq hM hb hs (hr i hi) (hr j hj') h
  -- the two representatives are joined
  have hjoined : D.joined i j = true := by
    have hlen : ((D.canon.map (·.1)).zip (List.range D.reps.length)).length = D.reps.length := by
      simp [hcl]
    have key : ∀ {i j : ℕ}, i < j → j < D.reps.length →
        (D.canon.getD i (0, 0)).1 = (D.canon.getD j (0, 0)).1 → D.joined i j = true := by
      intro i j hij hj' hc
      have := List.pairwise_iff_getElem.1 hcan i j (by omega) (by omega) hij
      simp only [List.getElem_zip, List.getElem_map, List.getElem_range] at this
      refine this.resolve_left fun h' => h' ?_
      rwa [getD_eq (by omega), getD_eq (by omega)] at hc
    rcases Nat.lt_or_gt_of_ne hij with h' | h'
    · exact key h' hj' hc
    · have := key h' hi hc.symm
      simp only [joined, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at this ⊢
      obtain ⟨jn, hjn, h''⟩ := this
      exact ⟨jn, hjn, h''.symm⟩
  simp only [joined, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hjoined
  obtain ⟨jn, hjn, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hjoined
  · exact compatible_of_mem_joins hM hb hs hr hjoins hjn h
  · have h' : SameInv (D.W ρ jn.1) (conj a⁻¹ (D.W ρ jn.2.1)) := by
      have := (h.conj a⁻¹).symm
      simpa using this
    have := (compatible_of_mem_joins hM hb hs hr hjoins hjn h').conj (conj_mem_range hM hb) a
    simp only [conj_conj, mul_inv_cancel, conj_one] at this
    exact this.symm h.2.1.symm

omit [Group G] hM hb hs in
theorem checkReps_mul (lo s k : ℕ) (h : ∀ c < k, D.checkReps (lo + c * s) s = true) :
    D.checkReps lo (k * s) = true := by
  induction k with
  | zero => simp [checkReps]
  | succ k ih =>
    rw [Nat.succ_mul, checkReps, ← List.range'_append_1, List.all_append]
    simp only [Bool.and_eq_true]
    exact ⟨ih fun c hc => h c (by omega), h k (by omega)⟩

omit [Group G] hM hb hs in
theorem checkRows_mul (lo s k : ℕ) (h : ∀ c < k, D.checkRows (lo + c * s) s = true) :
    D.checkRows lo (k * s) = true := by
  induction k with
  | zero => simp [checkRows]
  | succ k ih =>
    rw [Nat.succ_mul, checkRows, ← List.range'_append_1, List.all_append]
    simp only [Bool.and_eq_true]
    exact ⟨ih fun c hc => h c (by omega), h k (by omega)⟩

omit hb hs in
/-- **Soundness of the checker.** If the tables of `D` satisfy their specification for `elem`
and `ρ`, and all checks pass, then Lewis's conjecture holds for the set `Set.range ρ`. -/
theorem lewisConjecture (hb : D.toTables.checkBasic = true) (hs : D.toTables.checkSubs = true)
    (hr : D.checkReps 0 D.reps.length = true) (ht : D.checkRows 0 D.reps.length = true)
    (hj : D.checkJoins = true) : LewisConjecture (Set.range ρ) := by
  have hr' : ∀ i < D.reps.length, D.checkRep i = true := by
    simp only [checkReps, List.all_eq_true, List.mem_range'_1] at hr
    exact fun i hi => hr i ⟨Nat.zero_le _, by simpa using hi⟩
  have hnf : ∀ i < D.reps.length, D.NFOK (D.rep i) := fun i hi =>
    (checkRep_spec hM hb hs (hr' i hi)).1
  refine lewisConjecture_of_conj_table (involutive hM) (conj_mem_range hM hb)
    {v | ∃ i < D.reps.length, v = D.W ρ i} ?_ ?_ ?_
  · simp only [checkJoins, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hj
    obtain ⟨x₀, hx₀, hx₀'⟩ := hj.2
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx₀
    exact ⟨i, hi, by simp only [W, rep, getD_eq hi, hx₀', List.map_nil]⟩
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨k, rfl⟩
    set w₀ := (D.rep i).1
    have hn0 := n_pos hb
    set k' := k % D.n
    have hk' : k' < D.n := Nat.mod_lt _ hn0
    have hrow := ht
    simp only [checkRows, List.all_eq_true, List.mem_range'_1] at hrow
    have hrow := hrow i ⟨Nat.zero_le _, by simpa using hi⟩
    simp only [checkRow, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hrow
    obtain ⟨hrl, hrow⟩ := hrow
    set row := D.table.getD i []
    have hmem : (k', row[k']'(hrl ▸ hk')) ∈ (List.range D.n).zip row := by
      rw [List.mem_iff_getElem]
      exact ⟨k', by simp [hrl, hk'], by simp⟩
    have he := hrow _ hmem
    simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true]
      at he
    obtain ⟨⟨⟨he1, hg⟩, he2⟩, he3⟩ := he
    set e := row[k']'(hrl ▸ hk')
    set x := D.rep e.1
    have hxn : ∀ k ∈ x.1, k < D.n := fun k hk => lt_of_mem_nf hs (hnf e.1 he1) hk
    have hpn : ∀ p ∈ e.2.2.1, p < D.n := fun p hp =>
      lt_of_testBit (cjMask_lt hM hg) (he3 p hp)
    refine ⟨D.W ρ e.1, ⟨e.1, he1, rfl⟩, elem e.2.1, e.2.2.1.map ρ, ?_, ?_⟩
    · intro y hy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
      exact ⟨⟨p, rfl⟩, (testBit_cjMask_sub hM hb hs (hnf e.1 he1) hg (hpn p hp)).1 (he3 p hp)⟩
    · have hl : ∀ y ∈ w₀ ++ [k'], y < D.n := by
        intro y hy
        simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · exact lt_of_mem_nf hs (hnf i hi) hy
        · exact hk'
      have := runBase_equiv hM.toIsModel 32 256 e.2.2.2 hl
      rw [he2] at this
      simp only [List.map_append, map_pairs, map_conjW hM hg hxn] at this
      simpa [hM.ρ_mod k] using this
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj', rfl⟩ a h
    exact compatible_conj hM hb hs hr' hj hi hj' h

end Data

end Hurwitz.ConjCertificate
