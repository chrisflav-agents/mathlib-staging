/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Set.Finite.Lemmas

/-!
# Bounds on the number of connected components

Two elementary bounds on the number of connected components of a finite graph, in the form used by
the certificates for the higher rank odd graphs:

* `SimpleGraph.card_connectedComponent_le`: given an injective `r : V → ℕ`, there are at most as
  many components as vertices without a neighbour of smaller `r` (the `r`-minimal vertex of each
  component is such a vertex);
* `SimpleGraph.card_range_le_card_connectedComponent`: a function that is constant along edges
  takes at most as many values as there are components.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

theorem card_connectedComponent_le [Finite V] (r : V → ℕ) (hr : Function.Injective r) :
    Nat.card G.ConnectedComponent ≤ Nat.card {v // ∀ w, G.Adj w v → r v < r w} := by
  have hmin : ∀ C : G.ConnectedComponent, ∃ v ∈ C.supp, ∀ w ∈ C.supp, r v ≤ r w :=
    fun C => Set.exists_min_image C.supp r (Set.toFinite _) C.nonempty_supp
  choose f hf hle using hmin
  refine Nat.card_le_card_of_injective (fun C => ⟨f C, fun w hw => ?_⟩) fun C D h => ?_
  · have hwC : w ∈ C.supp := by
      have hC : G.connectedComponentMk (f C) = C := (ConnectedComponent.mem_supp_iff _ _).1 (hf C)
      rw [ConnectedComponent.mem_supp_iff, ← hC]
      exact ConnectedComponent.connectedComponentMk_eq_of_adj hw
    exact lt_of_le_of_ne (hle C w hwC) fun h => hw.ne (hr h).symm
  · have h' : f C = f D := congrArg Subtype.val h
    have hC : G.connectedComponentMk (f C) = C := (ConnectedComponent.mem_supp_iff _ _).1 (hf C)
    have hD : G.connectedComponentMk (f D) = D := (ConnectedComponent.mem_supp_iff _ _).1 (hf D)
    rw [← hC, ← hD, h']

theorem card_range_le_card_connectedComponent [Finite V] {α : Type*} (c : V → α)
    (h : ∀ v w, G.Adj v w → c v = c w) :
    Nat.card (Set.range c) ≤ Nat.card G.ConnectedComponent := by
  have hw : ∀ (v w : V) (p : G.Walk v w), c v = c w := by
    intro v w p
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (h _ _ hadj).trans ih
  refine Nat.card_le_card_of_surjective
    (fun C => ⟨C.lift c fun v w p _ => hw v w p, C.ind fun v => ⟨v, rfl⟩⟩) ?_
  rintro ⟨_, v, rfl⟩
  exact ⟨G.connectedComponentMk v, rfl⟩

theorem card_connectedComponent_eq_of_forall_not_adj [Finite V] (h : ∀ v w, ¬G.Adj v w) :
    Nat.card G.ConnectedComponent = Nat.card V := by
  refine le_antisymm (Nat.card_le_card_of_surjective _ fun C => C.exists_rep.imp fun _ h => h) ?_
  have := G.card_range_le_card_connectedComponent id fun v w hvw => absurd hvw (h v w)
  rwa [Set.range_id, Nat.card_univ] at this

end SimpleGraph
