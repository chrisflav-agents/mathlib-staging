/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.RingTheory.Kaehler.JacobiZariski
public import Mathlib.RingTheory.Smooth.Basic

/-!
-/

@[expose] public section

open TensorProduct

namespace KaehlerDifferential

variable (R S T : Type*) [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
  [Algebra S T] [IsScalarTower R S T]

/-- If `H₁(L_{T/S})` vanishes, then `T ⊗[S] Ω[S⁄R] → Ω[T⁄R]` is injective: this is the
Jacobi–Zariski sequence `H₁(L_{T/S}) → T ⊗[S] Ω[S⁄R] → Ω[T⁄R]`. -/
theorem mapBaseChange_injective_of_subsingleton [Subsingleton (Algebra.H1Cotangent S T)] :
    Function.Injective (mapBaseChange R S T) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange R S T x).mp hx
  rw [Subsingleton.elim y 0, map_zero]

/-- If `T` is formally smooth over `S`, then `T ⊗[S] Ω[S⁄R] → Ω[T⁄R]` is injective. -/
theorem mapBaseChange_injective_of_formallySmooth [Algebra.FormallySmooth S T] :
    Function.Injective (mapBaseChange R S T) :=
  mapBaseChange_injective_of_subsingleton R S T

/-- If `T` is formally smooth over `S`, and `Ω[S⁄R] → T ⊗[S] Ω[S⁄R]` is injective (e.g. if `T`
is faithful over `S` and `Ω[S⁄R]` is flat, as for field extensions), then the map
`Ω[S⁄R] → Ω[T⁄R]` is injective. For example, differentials of a field `K` over `k` pull back
injectively to a separably generated extension `L` of `K`, in particular to any finitely
generated extension in characteristic zero. -/
theorem map_injective_of_formallySmooth [Algebra.FormallySmooth S T] [FaithfulSMul S T]
    [Module.Flat S Ω[S⁄R]] : Function.Injective (map R R S T) := by
  have e : (map R R S T : Ω[S⁄R] → Ω[T⁄R]) =
      mapBaseChange R S T ∘ TensorProduct.mk S T Ω[S⁄R] 1 := by
    ext x
    simp [mapBaseChange_tmul]
  rw [e]
  exact (mapBaseChange_injective_of_formallySmooth R S T).comp
    (Module.Flat.tensorProduct_mk_injective (R := S) (S := T) (M := Ω[S⁄R]))

end KaehlerDifferential
