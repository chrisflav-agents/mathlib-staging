/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.GroupTheory.Coxeter.InvolutionClasses.Basic

/-!
# Central subsets of size at most three

We describe explicitly, in terms of the labels, which subsets of at most three generators are
vertices of the higher rank odd graphs (`CoxeterMatrix.isCentral_pair_iff`,
`CoxeterMatrix.isCentral_triple_iff`), and give a necessary condition for an irreducible diagram
on four generators to be of central type (`CoxeterMatrix.IsCentral.four_le_card_three`).
-/

@[expose] public section

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

/-! ### Components -/

theorem component_eq_of {J S : Set B} {i : B} (hi : i ∈ S)
    (hclosed : ∀ x y, x ∈ S → M.AdjIn J x y → y ∈ S)
    (hreach : ∀ y ∈ S, Relation.ReflTransGen (M.AdjIn J) i y) : M.component J i = S := by
  ext y
  refine ⟨fun h => ?_, hreach y⟩
  induction h with
  | refl => exact hi
  | tail _ hxy ih => exact hclosed _ _ ih hxy

theorem component_eq_singleton {J : Set B} {i : B} (h : ∀ y ∈ J, y ≠ i → M i y = 2) :
    M.component J i = {i} := by
  refine M.component_eq_of rfl (fun x y hx hxy => ?_) fun y hy => hy ▸ .refl
  rw [Set.mem_singleton_iff] at hx
  subst hx
  obtain ⟨-, hy, hne, h2⟩ := hxy
  exact absurd (h y hy hne.symm) h2

theorem component_eq_pair {J : Set B} {a b : B} (ha : a ∈ J) (hb : b ∈ J) (hab : a ≠ b)
    (h : M a b ≠ 2) (hy : ∀ y ∈ J, y ≠ a → y ≠ b → M a y = 2 ∧ M b y = 2) :
    M.component J a = {a, b} := by
  refine M.component_eq_of (by simp) (fun x y hx hxy => ?_) fun y hy => ?_
  · obtain ⟨-, hyJ, hne, h2⟩ := hxy
    by_contra hy'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy' hx
    rcases hx with rfl | rfl
    · exact h2 (hy y hyJ hy'.1 hy'.2).1
    · exact h2 (hy y hyJ hy'.1 hy'.2).2
  · rcases hy with rfl | rfl
    · exact .refl
    · exact .single ⟨ha, hb, hab, h⟩

/-- If `x` is joined to both `y` and `z`, then `{x, y, z}` is connected. -/
theorem component_eq_triple {x y z i : B} (hxy : x ≠ y) (hxz : x ≠ z) (hy : M x y ≠ 2)
    (hz : M x z ≠ 2) (hi : i ∈ ({x, y, z} : Set B)) :
    M.component {x, y, z} i = {x, y, z} := by
  have hJx : x ∈ ({x, y, z} : Set B) := by simp
  have hJy : y ∈ ({x, y, z} : Set B) := by simp
  have hJz : z ∈ ({x, y, z} : Set B) := by simp
  have rxy : Relation.ReflTransGen (M.AdjIn {x, y, z}) x y := .single ⟨hJx, hJy, hxy, hy⟩
  have rxz : Relation.ReflTransGen (M.AdjIn {x, y, z}) x z := .single ⟨hJx, hJz, hxz, hz⟩
  have ryx : Relation.ReflTransGen (M.AdjIn {x, y, z}) y x :=
    .single ⟨hJy, hJx, hxy.symm, by rwa [M.symmetric]⟩
  have rzx : Relation.ReflTransGen (M.AdjIn {x, y, z}) z x :=
    .single ⟨hJz, hJx, hxz.symm, by rwa [M.symmetric]⟩
  have hix : Relation.ReflTransGen (M.AdjIn {x, y, z}) i x := by
    rcases hi with rfl | rfl | rfl
    · exact .refl
    · exact ryx
    · exact rzx
  refine M.component_eq_of hi (fun _ _ _ h => h.2.1) fun w hw => ?_
  rcases hw with rfl | rfl | rfl
  · exact hix
  · exact hix.trans rxy
  · exact hix.trans rxz

/-! ### Types of small sets -/

theorem IsIso.ncard_eq {r : ℕ} {T : CoxeterMatrix (Fin r)} {C : Set B} (h : M.IsIso T C) :
    C.ncard = r := by
  obtain ⟨e, he, rfl, -⟩ := h
  rw [← Set.image_univ, Set.ncard_image_of_injective _ he, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

theorem isCentralType_singleton (i : B) : M.IsCentralType {i} := Or.inl ⟨i, rfl⟩

/-- The rank-`≥ 3` part of `IsCentralType`, as a function of the size of the set. -/
theorem isCentralType_iff_of_three_le {C : Set B} (hC : 3 ≤ C.ncard) :
    M.IsCentralType C ↔ (∃ r, 3 ≤ r ∧ M.IsIso (CoxeterMatrix.B r) C) ∨
      (∃ r, 2 ≤ r ∧ M.IsIso (CoxeterMatrix.D (2 * r)) C) ∨
      M.IsIso E₇ C ∨ M.IsIso E₈ C ∨ M.IsIso F₄ C ∨ M.IsIso H₃ C ∨ M.IsIso H₄ C := by
  refine ⟨fun h => ?_, fun h => Or.inr (Or.inr h)⟩
  rcases h with ⟨i, rfl⟩ | ⟨i, j, -, rfl, -⟩ | h
  · simp at hC
  · have := (Set.ncard_insert_le i {j}).trans_eq (by rw [Set.ncard_singleton])
    omega
  · exact h

theorem isCentralType_pair_iff {a b : B} (hab : a ≠ b) :
    M.IsCentralType {a, b} ↔ M a b ≠ 0 ∧ M a b ≠ 2 ∧ Even (M a b) := by
  have h2 : ({a, b} : Set B).ncard = 2 := Set.ncard_pair hab
  constructor
  · rintro (⟨i, hi⟩ | ⟨i, j, hij, hC, h⟩ | ⟨r, hr, h⟩ | ⟨r, hr, h⟩ | h | h | h | h | h)
    · rw [hi, Set.ncard_singleton] at h2
      omega
    · rcases (Set.pair_eq_pair_iff.1 hC) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · rwa [M.symmetric]
    all_goals
      have := h.ncard_eq
      omega
  · exact fun h => Or.inr (Or.inl ⟨a, b, hab, rfl, h⟩)

theorem isCentralType_triple_iff {a b c : B} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    M.IsCentralType {a, b, c} ↔
      M.IsIso (CoxeterMatrix.B 3) {a, b, c} ∨ M.IsIso H₃ {a, b, c} := by
  have h3 : ({a, b, c} : Set B).ncard = 3 := Set.ncard_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩
  rw [M.isCentralType_iff_of_three_le h3.ge]
  constructor
  · rintro (⟨r, hr, h⟩ | ⟨r, hr, h⟩ | h | h | h | h | h)
    · obtain rfl : r = 3 := by have := h.ncard_eq; omega
      exact Or.inl h
    · have := h.ncard_eq; omega
    · have := h.ncard_eq; omega
    · have := h.ncard_eq; omega
    · have := h.ncard_eq; omega
    · exact Or.inr h
    · have := h.ncard_eq; omega
  · rintro (h | h)
    · exact Or.inl ⟨3, le_rfl, h⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))

/-- The edge labels `(p, q, r)` of a triangle are a permutation of `(x, y, z)`. -/
def IsPerm3 (p q r x y z : ℕ) : Prop :=
  (p = x ∧ q = y ∧ r = z) ∨ (p = x ∧ q = z ∧ r = y) ∨ (p = y ∧ q = x ∧ r = z) ∨
  (p = y ∧ q = z ∧ r = x) ∨ (p = z ∧ q = x ∧ r = y) ∨ (p = z ∧ q = y ∧ r = x)

instance (p q r x y z : ℕ) : Decidable (IsPerm3 p q r x y z) := by
  unfold IsPerm3; infer_instance

/-- A diagram on three generators is isomorphic to `T` if and only if the labels of its three
edges are a permutation of those of `T`. -/
theorem isIso_triple_iff (T : CoxeterMatrix (Fin 3)) {a b c : B} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    M.IsIso T {a, b, c} ↔ IsPerm3 (M a b) (M a c) (M b c) (T 0 1) (T 0 2) (T 1 2) := by
  have hT : ∀ i j, T i j = T j i := T.symmetric
  constructor
  · rintro ⟨e, he, hr, hl⟩
    have hm : ∀ i, e i ∈ ({a, b, c} : Set B) := fun i => hr ▸ Set.mem_range_self i
    have hs : ∀ x ∈ ({a, b, c} : Set B), ∃ i, e i = x := fun x hx => by rw [← hr] at hx; exact hx
    obtain ⟨i, hi⟩ := hs a (by simp)
    obtain ⟨j, hj⟩ := hs b (by simp)
    obtain ⟨k, hk⟩ := hs c (by simp)
    subst hi hj hk
    have hij : i ≠ j := fun h => hab (h ▸ rfl)
    have hik : i ≠ k := fun h => hac (h ▸ rfl)
    have hjk : j ≠ k := fun h => hbc (h ▸ rfl)
    simp only [IsPerm3, hl]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [hT 1 0, hT 2 0, hT 2 1]
  · intro h
    have hM : ∀ i j, M i j = M j i := M.symmetric
    have key : ∀ x y z : B, x ≠ y → x ≠ z → y ≠ z → ({x, y, z} : Set B) = {a, b, c} →
        M x y = T 0 1 → M x z = T 0 2 → M y z = T 1 2 → M.IsIso T {a, b, c} := by
      intro x y z hxy hxz hyz hS h1 h2 h3
      refine ⟨![x, y, z], ?_, ?_, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
      · rw [← hS]
        ext w
        constructor
        · rintro ⟨i, rfl⟩
          fin_cases i <;> simp
        · rintro (rfl | rfl | rfl)
          exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
      · have h1' : M y x = T 1 0 := by rw [hM, hT]; exact h1
        have h2' : M z x = T 2 0 := by rw [hM, hT]; exact h2
        have h3' : M z y = T 2 1 := by rw [hM, hT]; exact h3
        intro i j
        fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, h1', h2', h3']
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩
    · exact key a b c hab hac hbc rfl h1 h2 h3
    · exact key b a c hab.symm hbc hac (by ext; simp; tauto) (by rw [hM]; exact h1) h3 h2
    · exact key a c b hac hab hbc.symm (by ext; simp; tauto) h2 h1 (by rw [hM]; exact h3)
    · exact key b c a hbc hab.symm hac.symm (by ext; simp; tauto) h3 (by rw [hM]; exact h1)
        (by rw [hM]; exact h2)
    · exact key c a b hac.symm hbc.symm hab (by ext; simp; tauto) (by rw [hM]; exact h2)
        (by rw [hM]; exact h3) h1
    · exact key c b a hbc.symm hac.symm hab.symm (by ext; simp; tauto) (by rw [hM]; exact h3)
        (by rw [hM]; exact h2) (by rw [hM]; exact h1)

/-! ### Central subsets with at most three elements -/

theorem isCentral_singleton (i : B) : M.IsCentral {i} := by
  intro j hj
  rw [Set.mem_singleton_iff] at hj
  subst hj
  rw [M.component_eq_singleton (by simp)]
  exact M.isCentralType_singleton j

theorem isCentral_iff_of_connected {J : Set B} {i : B} (hi : i ∈ J)
    (h : ∀ j ∈ J, M.component J j = J) : M.IsCentral J ↔ M.IsCentralType J :=
  ⟨fun hc => h i hi ▸ hc i hi, fun hc j hj => (h j hj).symm ▸ hc⟩

/-- A pair `{a, b}` is central iff it is of type `A₁ × A₁` or `I₂(2m)`. -/
theorem isCentral_pair_iff {a b : B} (hab : a ≠ b) :
    M.IsCentral {a, b} ↔ M a b = 2 ∨ (M a b ≠ 0 ∧ Even (M a b)) := by
  by_cases h : M a b = 2
  · simp only [h, true_or, iff_true]
    intro i hi
    rcases hi with rfl | rfl
    · rw [M.component_eq_singleton (by simp [h])]
      exact M.isCentralType_singleton _
    · rw [M.component_eq_singleton (by simpa [M.symmetric i a] using fun _ => h)]
      exact M.isCentralType_singleton _
  · have hc : ∀ j ∈ ({a, b} : Set B), M.component {a, b} j = {a, b} := by
      rintro j (rfl | rfl)
      · exact M.component_eq_pair (by simp) (by simp) hab h (by simp)
      · rw [Set.pair_comm]
        exact M.component_eq_pair (by simp) (by simp) hab.symm (by rwa [M.symmetric]) (by simp)
    rw [M.isCentral_iff_of_connected (i := a) (by simp) hc, M.isCentralType_pair_iff hab]
    simp [h]

/-- The condition on the labels `p = m(a, b)`, `q = m(a, c)`, `r = m(b, c)` for `{a, b, c}` to be
central: of type `A₁³`, `A₁ × I₂(2m)`, `B₃` or `H₃`. -/
def Central3 (p q r : ℕ) : Prop :=
  (q = 2 ∧ r = 2 ∧ (p = 2 ∨ (p ≠ 0 ∧ Even p))) ∨ (p = 2 ∧ r = 2 ∧ q ≠ 2 ∧ q ≠ 0 ∧ Even q) ∨
  (p = 2 ∧ q = 2 ∧ r ≠ 2 ∧ r ≠ 0 ∧ Even r) ∨ IsPerm3 p q r 3 2 4 ∨ IsPerm3 p q r 3 2 5

instance (p q r : ℕ) : Decidable (Central3 p q r) := by unfold Central3; infer_instance

/-- The case of a triple with a single edge `a — b`. -/
theorem isCentral_triple_of_single {a b c : B} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hp : M a b ≠ 2) (hq : M a c = 2) (hr : M b c = 2) :
    M.IsCentral {a, b, c} ↔ M a b ≠ 0 ∧ Even (M a b) := by
  have hca : M c a = 2 := by rw [M.symmetric]; exact hq
  have hcb : M c b = 2 := by rw [M.symmetric]; exact hr
  have hcomp_a : M.component {a, b, c} a = {a, b} :=
    M.component_eq_pair (J := {a, b, c}) (by simp) (by simp) hab hp fun y hy h1 h2 => by
      rcases hy with rfl | rfl | rfl
      exacts [absurd rfl h1, absurd rfl h2, ⟨hq, hr⟩]
  have hcomp_b : M.component {a, b, c} b = {a, b} := by
    rw [Set.pair_comm a b]
    exact M.component_eq_pair (J := {a, b, c}) (by simp) (by simp) hab.symm
      (by rwa [M.symmetric]) fun y hy h1 h2 => by
        rcases hy with rfl | rfl | rfl
        exacts [absurd rfl h2, absurd rfl h1, ⟨hr, hq⟩]
  have hcomp_c : M.component {a, b, c} c = {c} :=
    M.component_eq_singleton (J := {a, b, c}) fun y hy h1 => by
      rcases hy with rfl | rfl | rfl
      exacts [hca, hcb, absurd rfl h1]
  constructor
  · intro h
    have := h a (by simp)
    rw [hcomp_a, M.isCentralType_pair_iff hab] at this
    exact ⟨this.1, this.2.2⟩
  · rintro ⟨h0, he⟩ i (rfl | rfl | rfl)
    · rw [hcomp_a, M.isCentralType_pair_iff hab]; exact ⟨h0, hp, he⟩
    · rw [hcomp_b, M.isCentralType_pair_iff hab]; exact ⟨h0, hp, he⟩
    · rw [hcomp_c]; exact M.isCentralType_singleton _

/-- The case of a connected triple. -/
theorem isCentral_triple_of_connected {a b c : B} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : (M a b ≠ 2 ∧ M a c ≠ 2) ∨ (M a b ≠ 2 ∧ M b c ≠ 2) ∨ (M a c ≠ 2 ∧ M b c ≠ 2)) :
    M.IsCentral {a, b, c} ↔
      IsPerm3 (M a b) (M a c) (M b c) 3 2 4 ∨ IsPerm3 (M a b) (M a c) (M b c) 3 2 5 := by
  have hc : ∀ j ∈ ({a, b, c} : Set B), M.component {a, b, c} j = {a, b, c} := by
    intro j hj
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact M.component_eq_triple hab hac h1 h2 hj
    · have e : ({a, b, c} : Set B) = {b, a, c} := Set.insert_comm _ _ _
      rw [e] at hj ⊢
      exact M.component_eq_triple hab.symm hbc (by rwa [M.symmetric]) h2 hj
    · have e : ({a, b, c} : Set B) = {c, a, b} := by ext; simp; tauto
      rw [e] at hj ⊢
      exact M.component_eq_triple hac.symm hbc.symm (by rwa [M.symmetric])
        (by rwa [M.symmetric]) hj
  rw [M.isCentral_iff_of_connected (i := a) (by simp) hc, M.isCentralType_triple_iff hab hac hbc,
    M.isIso_triple_iff _ hab hac hbc, M.isIso_triple_iff _ hab hac hbc]
  rfl

/-- A triple `{a, b, c}` of distinct generators is central iff its labels satisfy `Central3`. -/
theorem isCentral_triple_iff {a b c : B} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    M.IsCentral {a, b, c} ↔ Central3 (M a b) (M a c) (M b c) := by
  by_cases hp : M a b = 2 <;> by_cases hq : M a c = 2 <;> by_cases hr : M b c = 2
  · simp only [Central3, hp, hq, hr, true_or, true_and, iff_true]
    have hba : M b a = 2 := by rw [M.symmetric]; exact hp
    have hca : M c a = 2 := by rw [M.symmetric]; exact hq
    have hcb : M c b = 2 := by rw [M.symmetric]; exact hr
    rintro i (rfl | rfl | rfl) <;>
    · rw [M.component_eq_singleton]
      · exact M.isCentralType_singleton _
      · rintro y (rfl | rfl | rfl) hne <;> first | exact absurd rfl hne | assumption
  · have e : ({a, b, c} : Set B) = {b, c, a} := by ext; simp; tauto
    rw [e, M.isCentral_triple_of_single hbc hab.symm hac.symm hr (by rwa [M.symmetric])
      (by rwa [M.symmetric])]
    simp [Central3, IsPerm3, hp, hq, hr]
  · have e : ({a, b, c} : Set B) = {a, c, b} := by ext; simp; tauto
    rw [e, M.isCentral_triple_of_single hac hab hbc.symm hq hp (by rwa [M.symmetric])]
    simp [Central3, IsPerm3, hp, hq, hr]
  · rw [M.isCentral_triple_of_connected hab hac hbc (by tauto)]
    simp [Central3, IsPerm3, hp, hq, hr]
  · rw [M.isCentral_triple_of_single hab hac hbc hp hq hr]
    simp [Central3, IsPerm3, hp, hq, hr]
  · rw [M.isCentral_triple_of_connected hab hac hbc (by tauto)]
    simp [Central3, IsPerm3, hp, hq, hr]
  · rw [M.isCentral_triple_of_connected hab hac hbc (by tauto)]
    simp [Central3, IsPerm3, hp, hq, hr]
  · rw [M.isCentral_triple_of_connected hab hac hbc (by tauto)]
    simp [Central3, IsPerm3, hp, hq, hr]

/-! ### Four generators -/

/-- The number of ordered pairs of generators with label `3`. -/
def countThree [Fintype B] : ℕ := (Finset.univ.filter fun p : B × B => M p.1 p.2 = 3).card

theorem IsIso.countThree_eq [Fintype B] {r : ℕ} {T : CoxeterMatrix (Fin r)}
    (h : M.IsIso T Set.univ) : M.countThree = T.countThree := by
  obtain ⟨e, he, hr, hl⟩ := h
  have hs : Function.Surjective e := fun x => by
    have : x ∈ Set.range e := hr ▸ Set.mem_univ x
    exact this
  symm
  refine Finset.card_bij (fun p _ => (e p.1, e p.2)) (fun p hp => ?_) (fun p _ q _ h => ?_)
    fun q hq => ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [hl, hp]
  · simp only [Prod.mk.injEq] at h
    exact Prod.ext (he h.1) (he h.2)
  · obtain ⟨a, ha⟩ := hs q.1
    obtain ⟨b, hb⟩ := hs q.2
    refine ⟨(a, b), ?_, by simp [ha, hb]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    rw [← hl, ha, hb, hq]

theorem IsIrreducible.component_univ (h : M.IsIrreducible) (i : B) :
    M.component Set.univ i = Set.univ :=
  Set.eq_univ_of_forall fun j => h i j

set_option maxRecDepth 2000 in
/-- If an irreducible diagram on four generators is of central type (`B₄`, `D₄`, `F₄` or `H₄`),
then at least two of its edges have label `3`. -/
theorem IsCentral.four_le_countThree [Fintype B] (hB : Fintype.card B = 4)
    (hirr : M.IsIrreducible) (h : M.IsCentral Set.univ) : 4 ≤ M.countThree := by
  have : Nonempty B := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨i⟩ := this
  have hc := h i (Set.mem_univ i)
  rw [hirr.component_univ] at hc
  have h4 : (Set.univ : Set B).ncard = 4 := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, hB]
  rw [M.isCentralType_iff_of_three_le (by omega)] at hc
  rcases hc with ⟨r, hr, hc⟩ | ⟨r, hr, hc⟩ | hc | hc | hc | hc | hc
  · obtain rfl : r = 4 := by have := hc.ncard_eq; omega
    rw [hc.countThree_eq]; decide
  · obtain rfl : r = 2 := by have := hc.ncard_eq; omega
    rw [hc.countThree_eq]; decide
  · have := hc.ncard_eq; omega
  · have := hc.ncard_eq; omega
  · rw [hc.countThree_eq]; decide
  · have := hc.ncard_eq; omega
  · rw [hc.countThree_eq]; decide

set_option maxRecDepth 2000 in
/-- If an irreducible diagram on four generators is spherical (`A₄`, `B₄`, `D₄`, `F₄` or `H₄`),
then at least two of its edges have label `3`. -/
theorem IsSpherical.four_le_countThree [Fintype B] (hB : Fintype.card B = 4)
    (hirr : M.IsIrreducible) (h : M.IsSpherical Set.univ) : 4 ≤ M.countThree := by
  have : Nonempty B := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨i⟩ := this
  have hc := h i (Set.mem_univ i)
  rw [hirr.component_univ] at hc
  have h4 : (Set.univ : Set B).ncard = 4 := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, hB]
  rcases hc with ⟨j, hj⟩ | ⟨j, k, -, hjk, -⟩ | ⟨r, hr, hc | hc⟩ | ⟨r, hr, hc⟩ | hc | hc | hc | hc |
    hc | hc
  · rw [hj, Set.ncard_singleton] at h4; omega
  · have := (Set.ncard_insert_le j {k}).trans_eq (by rw [Set.ncard_singleton])
    rw [← hjk] at this; omega
  · obtain rfl : r = 4 := by have := hc.ncard_eq; omega
    rw [hc.countThree_eq]; decide
  · obtain rfl : r = 4 := by have := hc.ncard_eq; omega
    rw [hc.countThree_eq]; decide
  · obtain rfl : r = 4 := by have := hc.ncard_eq; omega
    rw [hc.countThree_eq]; decide
  · have := hc.ncard_eq; omega
  · have := hc.ncard_eq; omega
  · have := hc.ncard_eq; omega
  · rw [hc.countThree_eq]; decide
  · have := hc.ncard_eq; omega
  · rw [hc.countThree_eq]; decide

end CoxeterMatrix
