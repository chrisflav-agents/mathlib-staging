/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.GroupTheory.Coxeter.E7.Subs
public import MathlibStaging.GroupTheory.Coxeter.E7.Global
%IMPORTS%
/-!
# Lewis's conjecture for the Coxeter group of type E₇

Lewis's conjecture (Douvropoulos–Lewis, arXiv 2209.00774, Conjecture 1; P. Wegener,
arXiv 2609.27060, Conjecture 1.1) says that in a finite Coxeter group `W` two reflection
factorizations of the same element are Hurwitz equivalent if and only if they generate the same
subgroup `H` of `W` and have the same multiset of `H`-conjugacy classes. Here we prove it for the
type E₇ (the Weyl group of E₇, of order 2903040), for every Coxeter system of that type, all
reflection subgroups at once and factorizations of every length.

The proof checks the certificate `CoxeterMatrix.E₇.data` of
`MathlibStaging.GroupTheory.Coxeter.E7.Certificate` with the verified checker by stabilizer
chains `Hurwitz.ChainCertificate.Data.lewisConjecture`, using the nested coset model of
`MathlibStaging.GroupTheory.Coxeter.E7.Model` and the reflections of
`MathlibStaging.GroupTheory.Coxeter.E7.Basic`. All computations are checked by the kernel.

## Main results

* `CoxeterMatrix.E₇.lewisConjecture`: Lewis's conjecture for every Coxeter system of type E₇.
* `CoxeterMatrix.E₇.hurwitzEquiv_iff`: the same statement, spelled out.
-/

@[expose] public section

namespace CoxeterMatrix.E₇

open Hurwitz Hurwitz.ChainCertificate Hurwitz.ChainCertificate.Data

/-! ### The checks -/

theorem reps_length : data.orb.reps.length = %NREPS% := by decide +kernel

%CHECKS%
variable {W : Type*} [Group W] (cs : CoxeterSystem CoxeterMatrix.E₇ W)

/-! ### Lewis's conjecture -/

/-- **Lewis's conjecture for E₇.** In a Coxeter group of type E₇, two lists of reflections are
Hurwitz equivalent if and only if they have the same product, generate the same subgroup `H` and
have the same multiset of `H`-conjugacy classes. -/
theorem lewisConjecture : LewisConjecture {t | cs.IsReflection t} := by
  have : {t | cs.IsReflection t} = Set.range (refl cs) := Set.ext (isReflection_iff cs)
  rw [this]
  exact Hurwitz.ChainCertificate.Data.lewisConjecture (isModel cs) (perm_injective cs)
    (fun _ _ => Nat.mod_lt _ (by norm_num)) checkSubs_eq checkGlobal_eq checkReps_all
    checkRows_all

/-- **Lewis's conjecture for E₇**, spelled out: two reflection factorizations `l` and `l'` in a
Coxeter group of type E₇ are Hurwitz equivalent if and only if they are factorizations of the
same element, generate the same subgroup `H` and have the same multiset of `H`-conjugacy
classes. -/
theorem hurwitzEquiv_iff {l l' : List W} (hl : ∀ t ∈ l, cs.IsReflection t)
    (hl' : ∀ t ∈ l', cs.IsReflection t) :
    Hurwitz.HurwitzEquiv l l' ↔ l.prod = l'.prod ∧ Hurwitz.closure l = Hurwitz.closure l' ∧
      Hurwitz.classes (Hurwitz.closure l) l = Hurwitz.classes (Hurwitz.closure l) l' :=
  lewisConjecture cs l l' hl hl'

end CoxeterMatrix.E₇
