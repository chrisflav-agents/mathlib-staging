/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.Group.GaloisDescent

/-!
# Examples: Galois descent of group schemes

Usage examples (tests) for `MathlibStaging.AlgebraicGeometry.Group.GaloisDescent`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  AlgebraicGeometry.Over Scheme.SemilinearAction
open scoped CategoryTheory.Obj

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  {A : Over (Spec (.of L))} [GrpObj A] (ρ : A.left.SemilinearAction Gal(L/K) A.hom)
  [ρ.HasStableAffineCover] [IsHomAction ρ]

/-- The base change of the descent is `A`, as a group scheme. -/
example : IsMonHom (ρ.baseChangeIso K).hom := inferInstance

/-- Points of the descent are multiplied in coordinates. -/
example {Z : Over (Spec (.of K))} (p q : Z ⟶ ρ.overDescent K) :
    ρ.coord (p * q) = ρ.coord p * ρ.coord q :=
  ρ.coord_mul p q

/-- The descent of an abelian variety is an abelian variety. -/
example [IsAbelianVariety A] : IsAbelianVariety (ρ.overDescent K) := inferInstance

/-- Abelian varieties are separated, and separatedness descends along `Spec L ⟶ Spec K`. -/
example [IsAbelianVariety A] : IsSeparated (ρ.descentToSpec K) :=
  ρ.descentToSpec_of_descendsAlong K isSeparated (inferInstanceAs (IsSeparated A.hom))

end
