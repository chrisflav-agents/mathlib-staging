/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.AlgClosed.AbelianVariety
public import MathlibStaging.AlgebraicGeometry.Degree

/-!
# Isogenies of degree one

TODO
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace AlgebraicGeometry.IsAbelianVariety

universe u

variable {K : Type u} [Field K] [IsAlgClosed K] {A C : Over (Spec (.of K))} [GrpObj A] [GrpObj C]
  [IsAbelianVariety A] [IsAbelianVariety C]

theorem isIso_of_degree_eq_one (q : C ⟶ A) [IsMonHom q] [IsDominant q.left]
    (h : q.left.degree = 1) : IsIso q := sorry

end AlgebraicGeometry.IsAbelianVariety
