/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.Group.HeightOneQuotient

/-!
# Examples: the height one quotient of an abelian variety

Usage examples (tests) for `MathlibStaging.AlgebraicGeometry.Group.HeightOneQuotient`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry InvariantDerivation Module

attribute [local instance] Over.stalkAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {A : Over (Spec (.of k))} [GrpObj A] [IsAbelianVariety A] (n : Submodule k (invariant A))

/-- The `k(A)`-span of `n` in `Der_k(k(A))` has dimension `dim_k n`. -/
example : finrank (A.left.presheaf.stalk (genericPoint A.left)) (functionFieldSpan A n) =
    finrank k n :=
  finrank_functionFieldSpan n

/-- An invariant derivation in the `k(A)`-span of `n` lies in `n`. -/
example (D : invariant A) : D.val ∈ functionFieldSpan A n ↔ D ∈ n :=
  val_mem_functionFieldSpan_iff

/-- The constants `k(A)^n` contain the `p`-th powers and are translation-invariant. -/
example (x : A.left.presheaf.stalk (genericPoint A.left)) (g : 𝟙_ (Over (Spec (.of k))) ⟶ A)
    (hx : x ∈ constantsField A n) :
    x ^ p ∈ constantsField A n ∧ InvariantDifferential.translationFun g x ∈ constantsField A n :=
  ⟨pow_mem_constantsField p n x, translationFun_mem_constantsField hx g⟩

variable {n} (hn : ∀ D ∈ n, pMap A p D ∈ n)

include hn

/-- Jacobson's correspondence for `n`: `[k(A) : k(A)^n] = p ^ dim_k n` and
`Der_{k(A)^n}(k(A)) = k(A)·n`. -/
example : finrank (constantsField A n) (A.left.presheaf.stalk (genericPoint A.left)) =
      p ^ finrank k n ∧
    IntermediateField.derivations (constantsField A n) = functionFieldSpan A n :=
  ⟨finrank_constantsField p hn, derivations_constantsField p hn⟩

/-- The constants determine `n`. -/
example {m : Submodule k (invariant A)} (hm : ∀ D ∈ m, pMap A p D ∈ m)
    (h : constantsField A n = constantsField A m) : n = m :=
  constantsField_injective p hn hm h

/-- **The height one quotient** `A ⟶ A / n` is a morphism over `k` of degree `p ^ dim_k n`. -/
example : (toHeightOneQuotient n p).left.degree = p ^ finrank k n :=
  degree_toHeightOneQuotient n p hn

omit hn

/-- The height one quotient is integral and of finite type over `k`, and the quotient morphism is
a finite homeomorphism. -/
example : IsIntegral (heightOneQuotient A n p).left ∧
    LocallyOfFiniteType (heightOneQuotient A n p).hom ∧
    IsFinite (toHeightOneQuotient n p).left ∧ IsHomeomorph (toHeightOneQuotient n p).left :=
  ⟨inferInstance, inferInstance, inferInstance, isHomeomorph_toHeightOneQuotient n p⟩

/-- The height one quotient is proper over `k`. -/
example : IsProper (heightOneQuotient A n p).hom :=
  inferInstance

/-- **The universal property.** A morphism over `k` from `A` whose functions have germs in
`k(A)^n` factors uniquely through `A ⟶ A / n`. -/
example {Y : Over (Spec (.of k))} (g : A ⟶ Y)
    (hg : ∀ (V : Y.left.Opens) (s : Γ(Y.left, V)),
      g.left.app V s ∈ HeightOneQuotient.subring (constantsField A n).toSubfield (g.left ⁻¹ᵁ V))
    (f : heightOneQuotient A n p ⟶ Y) (hf : toHeightOneQuotient n p ≫ f = g) :
    toHeightOneQuotient n p ≫ lift n p g hg = g ∧ f = lift n p g hg :=
  ⟨toHeightOneQuotient_lift n p g hg,
    hom_ext n p (hf.trans (toHeightOneQuotient_lift n p g hg).symm)⟩

/-- A scheme that is separated over a separated scheme is separated. -/
example {X Y : Scheme.{u}} (f : X ⟶ Y) [IsSeparated f] [Y.IsSeparated] : X.IsSeparated :=
  Scheme.isSeparated_of_isSeparated f
