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

end CoxeterMatrix
