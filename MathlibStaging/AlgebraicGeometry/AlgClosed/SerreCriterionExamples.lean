/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.AlgClosed.SerreCriterion

/-!
# Examples: Serre's criterion

Usage examples (tests) for `MathlibStaging.AlgebraicGeometry.AlgClosed.SerreCriterion`.
-/

open CategoryTheory AlgebraicGeometry InvariantDifferential

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]

/-- **Serre's criterion**: isogeny-maximal morphisms from varieties satisfying Serre's condition
pull back invariant differentials injectively. -/
example {X : Over (Spec (.of k))} [GeometricallyIntegral X.hom] [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] {C : Over (Spec (.of k))} [GrpObj C] [IsAbelianVariety C] {γ : X ⟶ C}
    (hγ : Over.IsIsogenyMaximal γ) (hX : Over.IsPowClosed X p) :
    Function.Injective (pullbackAt γ (genericPoint X.left)) :=
  injective_pullbackAt_of_isIsogenyMaximal p hγ hX

/-- A morphism killing all invariant differentials has functions killed by all derivations. -/
example {X G : Over (Spec (.of k))} [IsIntegral X.left] [GrpObj G] [IsAbelianVariety G]
    (φ : X ⟶ G) (hφ : ∀ ω : invariant G, pullbackAt φ (genericPoint X.left) ω = 0)
    (V : G.left.Opens) (s : Γ(G.left, V)) :
    φ.left.app V s ∈ HeightOneQuotient.subring (Over.frobeniusField X) (φ.left ⁻¹ᵁ V) :=
  InvariantDerivation.app_mem_subring_frobeniusField φ hφ V s

/-- Invariant differentials pull back to invariant differentials along homomorphisms. -/
example {A G : Over (Spec (.of k))} [GrpObj A] [IsAbelianVariety A] [GrpObj G]
    [IsAbelianVariety G] (φ : A ⟶ G) [IsMonHom φ] (ω : invariant G) :
    pullbackAt φ (genericPoint A.left) ω ∈ invariant A :=
  pullbackAt_genericPoint_mem_invariant φ ω
