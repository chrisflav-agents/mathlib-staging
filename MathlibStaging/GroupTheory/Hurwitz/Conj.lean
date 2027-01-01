/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.GroupTheory.Hurwitz
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Multiset.Basic

/-!
# Normal forms up to simultaneous conjugation

The Hurwitz action commutes with simultaneous conjugation of all entries of a list. This file
uses this to reduce the table of normal forms of `Hurwitz.lewisConjecture_of_table` to one normal
form for each orbit under conjugation.

## Main definitions

* `Hurwitz.conj a l`: the list `l` with every entry conjugated by `a`.
* `Hurwitz.SameInv v v'`: `v` and `v'` have the same product, generate the same subgroup `H` and
  have the same parities of the numbers of entries in each `H`-conjugacy class.
* `Hurwitz.Compatible T v v'`: `v ++ pairs ps ∼ₕ v' ++ pairs ps'` whenever the two sides have the
  same multiset of classes.

## Main results

* `Hurwitz.compatible_of_equiv`, `Hurwitz.compatible_of_join`: two ways of proving `Compatible`;
  the second one handles normal forms with different class counts of the same parities.
* `Hurwitz.lewisConjecture_of_compatible`: Lewis's conjecture from normal forms of all lists such
  that any two normal forms with the same invariants are compatible.
* `Hurwitz.lewisConjecture_of_conj_table`: the same, with the normal forms given as the
  conjugates of a set `R` of representatives.
-/

@[expose] public section

namespace Hurwitz

variable {G : Type*} [Group G]

/-! ### Simultaneous conjugation -/

/-- Simultaneous conjugation of the entries of a list by `a`. -/
def conj (a : G) (l : List G) : List G := l.map fun x => a * x * a⁻¹

@[simp]
theorem conj_nil (a : G) : conj a [] = [] := rfl

@[simp]
theorem conj_cons (a x : G) (l : List G) : conj a (x :: l) = (a * x * a⁻¹) :: conj a l := rfl

@[simp]
theorem conj_append (a : G) (l l' : List G) : conj a (l ++ l') = conj a l ++ conj a l' := by
  simp [conj]

theorem conj_pairs (a : G) (ps : List G) : conj a (pairs ps) = pairs (conj a ps) := map_pairs _ _

theorem mem_conj {a x : G} {l : List G} : x ∈ conj a l ↔ ∃ y ∈ l, a * y * a⁻¹ = x := by
  simp [conj]

@[simp]
theorem conj_conj (a b : G) (l : List G) : conj a (conj b l) = conj (a * b) l := by
  simp only [conj, List.map_map]
  congr 1
  ext x
  simp only [Function.comp_apply, mul_inv_rev, mul_assoc]

@[simp]
theorem conj_one (l : List G) : conj 1 l = l := by simp [conj]

theorem prod_conj (a : G) (l : List G) : (conj a l).prod = a * l.prod * a⁻¹ := by
  have := map_list_prod (MulAut.conj a) l
  simp only [MulAut.conj_apply] at this
  rw [this]
  rfl

theorem closure_conj (a : G) (l : List G) :
    closure (conj a l) = (closure l).map (MulAut.conj a).toMonoidHom := by
  rw [closure, closure, Subgroup.map_closure]
  congr 1
  ext x
  simp [conj]

theorem mem_closure_conj {a x : G} {l : List G} :
    x ∈ closure (conj a l) ↔ a⁻¹ * x * a ∈ closure l := by
  rw [closure_conj, Subgroup.mem_map_equiv, MulAut.conj_symm_apply]

theorem conj_mem_closure_conj {a x : G} {l : List G} :
    a * x * a⁻¹ ∈ closure (conj a l) ↔ x ∈ closure l := by
  rw [mem_closure_conj]
  simp [mul_assoc]

theorem HurwitzEquiv.conj (a : G) {l l' : List G} (h : l ∼ₕ l') :
    Hurwitz.conj a l ∼ₕ Hurwitz.conj a l' := by
  convert h.map (MulAut.conj a).toMonoidHom using 2 <;> simp [Hurwitz.conj, MulAut.conj_apply]

open scoped Classical in
theorem count_classes_conj (a : G) (v l : List G) (x : G) :
    (classes (closure (conj a v)) (conj a l)).count (Quotient.mk _ x) =
      (classes (closure v) l).count (Quotient.mk _ (a⁻¹ * x * a)) := by
  rw [classes, classes, Multiset.coe_count, Multiset.coe_count, List.count, List.count,
    show conj a l = l.map (fun x => a * x * a⁻¹) from rfl, List.countP_map, List.countP_map,
    List.countP_map]
  refine List.countP_congr fun y _ => ?_
  simp only [Function.comp_apply, beq_iff_eq, mk_eq_mk_iff]
  constructor
  · rintro ⟨h, hh, e⟩
    refine ⟨a⁻¹ * h * a, mem_closure_conj.1 hh, ?_⟩
    rw [← e]
    group
  · rintro ⟨h, hh, e⟩
    refine ⟨a * h * a⁻¹, conj_mem_closure_conj.2 hh, ?_⟩
    have : x = a * (h * y * h⁻¹) * a⁻¹ := by rw [e]; group
    rw [this]
    group

open scoped Classical in
theorem classes_conj_eq_iff (a : G) (v l l' : List G) :
    classes (closure (conj a v)) (conj a l) = classes (closure (conj a v)) (conj a l') ↔
      classes (closure v) l = classes (closure v) l' := by
  constructor
  · intro h
    ext q
    induction q using Quotient.inductionOn with
    | h y =>
      have e := congrArg (Multiset.count (Quotient.mk _ (a * y * a⁻¹))) h
      rwa [count_classes_conj, count_classes_conj, show a⁻¹ * (a * y * a⁻¹) * a = y by group] at e
  · intro h
    ext q
    induction q using Quotient.inductionOn with
    | h y => rw [count_classes_conj, count_classes_conj, h]

/-! ### The invariants of normal forms -/

open scoped Classical in
/-- `v` and `v'` have the same product, generate the same subgroup `H` and have the same parities
of the numbers of entries in each `H`-conjugacy class. -/
def SameInv (v v' : List G) : Prop :=
  v.prod = v'.prod ∧ closure v = closure v' ∧
    ∀ c, Even ((classes (closure v) v).count c) ↔ Even ((classes (closure v) v').count c)

theorem SameInv.refl (v : List G) : SameInv v v := ⟨rfl, rfl, fun _ => Iff.rfl⟩

theorem SameInv.of_equiv {v v' : List G} (h : v ∼ₕ v') : SameInv v v' :=
  ⟨h.prod_eq, h.closure_eq, fun c => by rw [h.classes_eq le_rfl]⟩

theorem SameInv.symm {v v' : List G} (h : SameInv v v') : SameInv v' v := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨h₁.symm, h₂.symm, ?_⟩
  rw [← h₂]
  exact fun c => (h₃ c).symm

theorem SameInv.trans {v v' v'' : List G} (h : SameInv v v') (h' : SameInv v' v'') :
    SameInv v v'' := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  obtain ⟨h₁', h₂', h₃'⟩ := h'
  refine ⟨h₁.trans h₁', h₂.trans h₂', ?_⟩
  revert h₃'
  rw [← h₂]
  exact fun h₃' c => (h₃ c).trans (h₃' c)

theorem SameInv.conj (a : G) {v v' : List G} (h : SameInv v v') :
    SameInv (Hurwitz.conj a v) (Hurwitz.conj a v') := by
  classical
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨by rw [prod_conj, prod_conj, h₁], by rw [closure_conj, closure_conj, h₂], fun c => ?_⟩
  induction c using Quotient.inductionOn with
  | h y =>
    have e : closure (Hurwitz.conj a v) = closure (Hurwitz.conj a v') := by
      rw [closure_conj, closure_conj, h₂]
    rw [count_classes_conj, count_classes_conj]
    convert h₃ (Quotient.mk _ (a⁻¹ * y * a)) using 0

theorem sameInv_conj_iff (a : G) {v v' : List G} :
    SameInv (conj a v) (conj a v') ↔ SameInv v v' := by
  refine ⟨fun h => ?_, SameInv.conj a⟩
  simpa using h.conj a⁻¹

/-- The invariants of `v ++ pairs ps`. -/
theorem sameInv_append_pairs {T : Set G} (hT : ∀ t ∈ T, t * t = 1) {v v' ps ps' : List G}
    (hps : ∀ x ∈ ps, x ∈ T ∧ x ∈ closure v) (hps' : ∀ x ∈ ps', x ∈ T ∧ x ∈ closure v')
    (h : v ++ pairs ps ∼ₕ v' ++ pairs ps') : SameInv v v' := by
  classical
  have hcl : closure v = closure v' := by
    rw [← closure_append_pairs fun r hr => (hps r hr).2,
      ← closure_append_pairs fun r hr => (hps' r hr).2, h.closure_eq]
  refine ⟨?_, hcl, fun c => ?_⟩
  · have := h.prod_eq
    rwa [List.prod_append, List.prod_append, prod_pairs fun r hr => hT r (hps r hr).1,
      prod_pairs fun r hr => hT r (hps' r hr).1, mul_one, mul_one] at this
  · have e := h.classes_eq (H := closure v) (by
      rw [closure_append_pairs fun r hr => (hps r hr).2])
    have := congrArg (Multiset.count c) e
    simp only [classes_append, classes_pairs, Multiset.count_add] at this
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k + (classes (closure v) ps).count c - (classes (closure v) ps').count c, by omega⟩
    · rintro ⟨k, hk⟩
      exact ⟨k + (classes (closure v) ps').count c - (classes (closure v) ps).count c, by omega⟩

/-! ### Compatible normal forms -/

/-- `v` and `v'` are compatible if `v ++ pairs ps ∼ₕ v' ++ pairs ps'` whenever `ps` and `ps'`
are lists of elements of `T` in the subgroups generated by `v` and `v'` and the two sides have the
same multiset of classes. -/
def Compatible (T : Set G) (v v' : List G) : Prop :=
  ∀ ps ps' : List G, (∀ x ∈ ps, x ∈ T ∧ x ∈ closure v) → (∀ x ∈ ps', x ∈ T ∧ x ∈ closure v') →
    classes (closure v) (v ++ pairs ps) = classes (closure v) (v' ++ pairs ps') →
    v ++ pairs ps ∼ₕ v' ++ pairs ps'

variable {T : Set G}

open scoped Classical in
theorem classes_eq_of_two_mul {H : Subgroup G} {a b c d : List G}
    (h : classes H (a ++ pairs c) = classes H (b ++ pairs d)) (hab : classes H a = classes H b) :
    classes H c = classes H d := by
  ext q
  have := congrArg (Multiset.count q) h
  simp only [classes_append, classes_pairs, Multiset.count_add, hab] at this
  omega

/-- Hurwitz equivalent lists are compatible. -/
theorem compatible_of_equiv (hT : ∀ t ∈ T, t * t = 1) {v v' : List G} (h : v ∼ₕ v') :
    Compatible T v v' := by
  intro ps ps' hps hps' hc
  have hcl := h.closure_eq
  have hps₂ := classes_eq_of_two_mul hc (h.classes_eq le_rfl)
  exact (h.append_right _).trans (equiv_append_pairs_of_classes_eq v' hcl.le
    (fun r hr => hT r (hps r hr).1) (fun r hr => hT r (hps' r hr).1) hps₂)

theorem Compatible.symm {v v' : List G} (h : Compatible T v v') (hcl : closure v = closure v') :
    Compatible T v' v := by
  intro ps ps' hps hps' hc
  rw [← hcl] at hc
  exact (h ps' ps (hcl ▸ hps') (hcl ▸ hps) hc.symm).symm

theorem Compatible.trans_equiv {v v' v'' : List G} (h : Compatible T v v') (h' : v' ∼ₕ v'')
    (hcl : closure v' = closure v) : Compatible T v v'' := by
  intro ps ps'' hps hps'' hc
  have e := h'.closure_eq
  have hps' : ∀ x ∈ ps'', x ∈ T ∧ x ∈ closure v' := fun x hx => ⟨(hps'' x hx).1, e ▸ (hps'' x hx).2⟩
  have : classes (closure v) (v' ++ pairs ps'') = classes (closure v) (v'' ++ pairs ps'') :=
    (h'.append_right _).classes_eq (by rw [closure_append_pairs fun r hr => (hps' r hr).2, hcl])
  exact (h ps ps'' hps hps' (hc.trans this.symm)).trans (h'.append_right _)

theorem Compatible.conj (hTc : ∀ a : G, ∀ t ∈ T, a * t * a⁻¹ ∈ T) {v v' : List G}
    (h : Compatible T v v') (a : G) : Compatible T (Hurwitz.conj a v) (Hurwitz.conj a v') := by
  intro ps ps' hps hps' hc
  have back : ∀ {ps : List G} {v : List G}, (∀ x ∈ ps, x ∈ T ∧ x ∈ closure (Hurwitz.conj a v)) →
      ps = Hurwitz.conj a (Hurwitz.conj a⁻¹ ps) ∧
        ∀ x ∈ Hurwitz.conj a⁻¹ ps, x ∈ T ∧ x ∈ closure v := by
    intro ps v hps
    refine ⟨by simp, fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := mem_conj.1 hx
    refine ⟨hTc _ y (hps y hy).1, ?_⟩
    have := mem_closure_conj.1 (hps y hy).2
    simpa using this
  obtain ⟨-, hq⟩ := back hps
  obtain ⟨-, hq'⟩ := back hps'
  have E : ∀ w ps : List G, Hurwitz.conj a w ++ pairs ps =
      Hurwitz.conj a (w ++ pairs (Hurwitz.conj a⁻¹ ps)) := fun w ps => by simp [conj_pairs]
  rw [E, E, classes_conj_eq_iff] at hc
  rw [E, E]
  exact (h _ _ hq hq' hc).conj a

open scoped Classical in
/-- **Joining normal forms.** Let `u` and `u'` generate the same subgroup `H`, and let
`u ++ pairs x ∼ₕ u' ++ pairs y`, where both sides have, in every `H`-class, the larger of the
numbers of entries of `u` and `u'` in it. Then `u` and `u'` are compatible. -/
theorem compatible_of_join (hT : ∀ t ∈ T, t * t = 1) (hTc : ∀ a : G, ∀ t ∈ T, a * t * a⁻¹ ∈ T)
    {u u' x y : List G} (hcl : closure u = closure u')
    (hx : ∀ r ∈ x, r ∈ T ∧ r ∈ closure u) (hy : ∀ r ∈ y, r ∈ T ∧ r ∈ closure u)
    (hsup : ∀ c, (classes (closure u) u).count c + 2 * (classes (closure u) x).count c =
        max ((classes (closure u) u).count c) ((classes (closure u) u').count c) ∧
      (classes (closure u) u').count c + 2 * (classes (closure u) y).count c =
        max ((classes (closure u) u).count c) ((classes (closure u) u').count c))
    (hj : u ++ pairs x ∼ₕ u' ++ pairs y) : Compatible T u u' := by
  intro ps ps' hps hps' hc
  set H := closure u
  have hcount : ∀ c, (classes H u).count c + 2 * (classes H ps).count c =
      (classes H u').count c + 2 * (classes H ps').count c := by
    intro c
    have := congrArg (Multiset.count c) hc
    simpa only [classes_append, classes_pairs, Multiset.count_add, two_mul, add_assoc] using this
  have hxle : classes H x ≤ classes H ps := Multiset.le_iff_count.2 fun c => by
    have := hsup c; have := hcount c; omega
  have hyle : classes H y ≤ classes H ps' := Multiset.le_iff_count.2 fun c => by
    have := hsup c; have := hcount c; omega
  have hsub : classes H ps - classes H x = classes H ps' - classes H y := by
    ext c
    simp only [Multiset.count_sub]
    have := hsup c; have := hcount c; omega
  -- the remaining pairs, as representatives of the classes
  set rest : List G := (classes H ps - classes H x).toList.map Quotient.out
  have hrest : classes H rest = classes H ps - classes H x := by
    simp only [rest, classes, List.map_map]
    have : (Quotient.mk (conjSetoid H) ∘ Quotient.out) = id := funext fun q => q.out_eq
    rw [this, List.map_id, Multiset.coe_toList]
  have hrestT : ∀ r ∈ rest, r ∈ T ∧ r ∈ H := by
    intro r hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
    have hq' : q ∈ classes H ps :=
      Multiset.mem_of_le (Multiset.sub_le_self _ _) (Multiset.mem_toList.1 hq)
    obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 (by simpa [classes] using hq')
    obtain ⟨h, hh, e⟩ := mk_eq_mk_iff.1 (Quotient.out_eq (Quotient.mk (conjSetoid H) r₀)).symm
    rw [← e]
    exact ⟨hTc h r₀ (hps r₀ hr₀).1, H.mul_mem (H.mul_mem hh (hps r₀ hr₀).2) (H.inv_mem hh)⟩
  have inv : ∀ {l : List G}, (∀ r ∈ l, r ∈ T ∧ r ∈ H) → ∀ r ∈ l, r * r = 1 :=
    fun h r hr => hT r (h r hr).1
  have hxr : ∀ r ∈ x ++ rest, r ∈ T ∧ r ∈ H := by
    intro r hr
    simp only [List.mem_append] at hr
    exact hr.elim (hx r) (hrestT r)
  have hyr : ∀ r ∈ y ++ rest, r ∈ T ∧ r ∈ H := by
    intro r hr
    simp only [List.mem_append] at hr
    exact hr.elim (hy r) (hrestT r)
  have hps'H : ∀ r ∈ ps', r ∈ T ∧ r ∈ H := fun r hr => ⟨(hps' r hr).1, hcl ▸ (hps' r hr).2⟩
  calc u ++ pairs ps ∼ₕ u ++ pairs (x ++ rest) :=
        equiv_append_pairs_of_classes_eq u le_rfl (inv hps) (inv hxr)
          (by rw [classes_append, hrest, add_tsub_cancel_of_le hxle])
    _ = (u ++ pairs x) ++ pairs rest := by simp
    _ ∼ₕ (u' ++ pairs y) ++ pairs rest := hj.append_right _
    _ = u' ++ pairs (y ++ rest) := by simp
    _ ∼ₕ u' ++ pairs ps' :=
        equiv_append_pairs_of_classes_eq u' hcl.le (inv hyr) (inv hps'H)
          (by rw [classes_append, hrest, hsub, add_tsub_cancel_of_le hyle])

/-! ### Lewis's conjecture from compatible normal forms -/

open scoped Classical in
/-- **Lewis's conjecture from compatible normal forms.** Let `𝒲` be a set of lists as in
`Hurwitz.exists_equiv_of_table`, such that any two elements of `𝒲` with the same invariants
(`Hurwitz.SameInv`) are compatible. Then Lewis's conjecture holds for `T`. -/
theorem lewisConjecture_of_compatible (hT : ∀ t ∈ T, t * t = 1) (𝒲 : Set (List G))
    (h𝒲 : [] ∈ 𝒲) (step : ∀ w ∈ 𝒲, ∀ t ∈ T, ∃ w' ∈ 𝒲, ∃ ps : List G,
      (∀ x ∈ ps, x ∈ T ∧ x ∈ closure w') ∧ HurwitzEquiv (w ++ [t]) (w' ++ pairs ps))
    (compat : ∀ w ∈ 𝒲, ∀ w' ∈ 𝒲, SameInv w w' → Compatible T w w') :
    LewisConjecture T := by
  intro l l' hl hl'
  refine ⟨fun h => ⟨h.prod_eq, h.closure_eq, h.classes_eq le_rfl⟩, ?_⟩
  rintro ⟨hprod, hcl, hclasses⟩
  obtain ⟨w, hw, ps, hps, hlw⟩ := exists_equiv_of_table hT 𝒲 h𝒲 step l hl
  obtain ⟨w', hw', ps', hps', hlw'⟩ := exists_equiv_of_table hT 𝒲 h𝒲 step l' hl'
  have hclw : closure l = closure w :=
    hlw.closure_eq.trans (closure_append_pairs fun r hr => (hps r hr).2)
  have hclw' : closure l' = closure w' :=
    hlw'.closure_eq.trans (closure_append_pairs fun r hr => (hps' r hr).2)
  have h₁ : classes (closure w) (w ++ pairs ps) = classes (closure w) (w' ++ pairs ps') := by
    have e1 := hlw.classes_eq (H := closure w) hclw.le
    have e2 := hlw'.classes_eq (H := closure w) (hcl.symm.trans hclw).le
    rw [← e1, ← e2, ← hclw]
    exact hclasses
  have hsame : SameInv w w' := by
    classical
    refine ⟨?_, hclw.symm.trans (hcl.trans hclw'), fun c => ?_⟩
    · have hpw : l.prod = w.prod := by
        rw [hlw.prod_eq, List.prod_append, prod_pairs fun r hr => hT r (hps r hr).1, mul_one]
      have hpw' : l'.prod = w'.prod := by
        rw [hlw'.prod_eq, List.prod_append, prod_pairs fun r hr => hT r (hps' r hr).1, mul_one]
      rw [← hpw, ← hpw', hprod]
    · have := congrArg (Multiset.count c) h₁
      simp only [classes_append, classes_pairs, Multiset.count_add] at this
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨k + (classes (closure w) ps).count c - (classes (closure w) ps').count c, by omega⟩
      · rintro ⟨k, hk⟩
        exact ⟨k + (classes (closure w) ps').count c - (classes (closure w) ps).count c, by omega⟩
  exact hlw.trans ((compat w hw w' hw' hsame ps ps' hps hps' h₁).trans hlw'.symm)

open scoped Classical in
/-- **Lewis's conjecture from normal forms up to conjugation.** Let `T` be a set of involutions,
closed under conjugation, and `R` a set of lists containing `[]`. Suppose that for `w ∈ R` and
`t ∈ T`, the list `w ++ [t]` is Hurwitz equivalent to `conj a w' ++ pairs ps` with `w' ∈ R`, and
that `w` and `conj a w'` are compatible whenever they have the same invariants. Then Lewis's
conjecture holds for `T`. -/
theorem lewisConjecture_of_conj_table (hT : ∀ t ∈ T, t * t = 1)
    (hTc : ∀ a : G, ∀ t ∈ T, a * t * a⁻¹ ∈ T) (R : Set (List G)) (hR : [] ∈ R)
    (step : ∀ w ∈ R, ∀ t ∈ T, ∃ w' ∈ R, ∃ a : G, ∃ ps : List G,
      (∀ x ∈ ps, x ∈ T ∧ x ∈ closure (conj a w')) ∧ w ++ [t] ∼ₕ conj a w' ++ pairs ps)
    (compat : ∀ w ∈ R, ∀ w' ∈ R, ∀ a : G, SameInv w (conj a w') → Compatible T w (conj a w')) :
    LewisConjecture T := by
  refine lewisConjecture_of_compatible hT {v | ∃ a : G, ∃ w ∈ R, v = conj a w}
    ⟨1, [], hR, rfl⟩ ?_ ?_
  · rintro _ ⟨a, w, hw, rfl⟩ t ht
    obtain ⟨w', hw', b, ps, hps, h⟩ := step w hw (a⁻¹ * t * a) (by simpa using hTc a⁻¹ t ht)
    refine ⟨conj (a * b) w', ⟨a * b, w', hw', rfl⟩, conj a ps, fun x hx => ?_, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := mem_conj.1 hx
      refine ⟨hTc a y (hps y hy).1, ?_⟩
      rw [← conj_conj, conj_mem_closure_conj]
      exact (hps y hy).2
    · have := h.conj a
      simpa [conj_pairs, show a * (a⁻¹ * t * a) * a⁻¹ = t by group] using this
  · rintro _ ⟨a, w, hw, rfl⟩ _ ⟨b, w', hw', rfl⟩ hs
    have hs' : SameInv w (conj (a⁻¹ * b) w') := by
      have := hs.conj a⁻¹
      simpa using this
    have := (compat w hw w' hw' _ hs').conj hTc a
    simpa using this

end Hurwitz
