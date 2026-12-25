/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.AlgebraicGeometry.Group.Abelian
public import Mathlib.AlgebraicGeometry.Group.Smooth
public import Mathlib.AlgebraicGeometry.Birational.RationalMap

/-!
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace AlgebraicGeometry

universe u

variable {K : Type u} [Field K]

/-- An abelian variety over a field `K`: a group scheme over `Spec K` whose structure morphism is
proper and geometrically integral. Such a group scheme is automatically commutative
(`AlgebraicGeometry.isCommMonObj_of_isProper_of_geometricallyIntegral`) and smooth
(`AlgebraicGeometry.smooth_of_grpObj`). -/
class IsAbelianVariety (G : Over (Spec (.of K))) [GrpObj G] : Prop where
  isProper : IsProper G.hom := by infer_instance
  geometricallyIntegral : GeometricallyIntegral G.hom := by infer_instance

namespace IsAbelianVariety

attribute [instance] isProper geometricallyIntegral

variable (G : Over (Spec (.of K))) [GrpObj G] [IsAbelianVariety G]

/-- An abelian variety is commutative. -/
instance isCommMonObj : IsCommMonObj G :=
  isCommMonObj_of_isProper_of_geometricallyIntegral G

/-- An abelian variety is smooth over its base field. -/
instance smooth : Smooth G.hom :=
  -- `smooth_of_grpObj` asks for a group structure on `Over.mk G.hom`, which is definitionally
  -- equal to `G` (by eta for structures), so the instance on `G` can be reused as is.
  have : GrpObj (Over.mk G.hom) := ‹GrpObj G›
  smooth_of_grpObj G.hom

/-- The underlying scheme of an abelian variety is integral. -/
instance isIntegral : IsIntegral G.left :=
  GeometricallyIntegral.isIntegral_of_subsingleton G.hom

/-- The underlying scheme of an abelian variety is separated. -/
instance isSeparated : G.left.IsSeparated where
  isSeparated_terminal_from := by
    rw [terminal.hom_ext (terminal.from _) (G.hom ≫ terminal.from _)]
    infer_instance

/-- The base change of an abelian variety along a morphism `Spec L ⟶ Spec K` of spectra of fields
is an abelian variety. -/
lemma pullback {L : Type u} [Field L] (f : Spec (.of L) ⟶ Spec (.of K)) :
    letI : GrpObj ((Over.pullback f).obj G) := Functor.grpObjObj
    IsAbelianVariety ((Over.pullback f).obj G) := by
  let : GrpObj ((Over.pullback f).obj G) := Functor.grpObjObj
  exact { isProper := by dsimp; infer_instance
          geometricallyIntegral := by dsimp; infer_instance }

end IsAbelianVariety

section Albanese

open MonObj

variable {A B : Over (Spec (.of K))} [GrpObj A] [GrpObj B]

/-- A morphism `h : A ⟶ B` of group schemes over `K` is a *translated homomorphism* if it is a
homomorphism of group schemes followed by a translation by a `K`-point of `B`, i.e.
`h = φ * b` in the group `A ⟶ B` for a homomorphism `φ` and a constant morphism `b`.
These are the morphisms with respect to which the Albanese map is universal. -/
def IsTranslatedHom (h : A ⟶ B) : Prop :=
  ∃ (φ : A ⟶ B) (_ : IsMonHom φ) (b : 𝟙_ (Over (Spec (.of K))) ⟶ B), h = φ * (toUnit A ≫ b)

lemma IsTranslatedHom.of_isMonHom (φ : A ⟶ B) [IsMonHom φ] : IsTranslatedHom φ :=
  ⟨φ, inferInstance, η[B], (mul_one φ).symm⟩

/-- A rational map `α : X ⤏ A` from a `K`-scheme `X` to `A` is an *Albanese map* if `A` is an
abelian variety, `α` is a `K`-rational map, and every `K`-rational map `g : X ⤏ B` to an abelian
variety `B` factors as `g = h ∘ α` for a unique translated homomorphism `h : A ⟶ B`
(Serre, *Morphismes universels et variétés d'Albanese*, exposé 10, §1 and §3).

This is the right notion only over an algebraically closed field `K`, or more generally when `X`
has a `K`-point. Over a general field the universal object is a torsor under the Albanese variety
(`Alb¹`): for example, a genus one curve without rational points has no Albanese map in this
sense. The existence theorem should therefore be stated with `[IsAlgClosed K]`. -/
structure IsAlbaneseMap (X A : Over (Spec (.of K))) [GrpObj A] (α : X.left.RationalMap A.left) :
    Prop where
  isAbelianVariety : IsAbelianVariety A
  isOver : α.IsOver X.hom A.hom
  existsUnique (B : Over (Spec (.of K))) [GrpObj B] [IsAbelianVariety B]
    (g : X.left.RationalMap B.left) [g.IsOver X.hom B.hom] :
    ∃! h : A ⟶ B, IsTranslatedHom h ∧ α.compHom h.left = g

end Albanese

end AlgebraicGeometry
