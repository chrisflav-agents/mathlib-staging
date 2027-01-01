/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.GroupTheory.Coxeter.FiniteModel
public import MathlibStaging.GroupTheory.Coxeter.F4.BasicData

/-!
# The finite model of the Coxeter group of type F₄

The data of `MathlibStaging.GroupTheory.Coxeter.F4.BasicData` as a
`CoxeterMatrix.FiniteModel` (`CoxeterMatrix.F₄.model`), the check of the Coxeter relations of the
four permutations of the short roots (`CoxeterMatrix.F₄.isLiftable_genPerm`) and the check of the
4608 rewriting certificates, in 8 chunks. The other checks are in
`MathlibStaging.GroupTheory.Coxeter.F4.Basic`.
-/

@[expose] public section

-- The kernel checks below use several GB of memory each; check them one at a time.
set_option Elab.async false

namespace CoxeterMatrix.F₄

/-! ### The finite model -/

/-- The index of the product of the element `e` and the simple reflection `g`. -/
def smul (e g : ℕ) : ℕ := (smulTab >>> (11 * (4 * e + g % 4))) % 2048

/-- The permutation of the short roots given by the simple reflection `0`. -/
def gen0 : Equiv.Perm (Fin 24) := Function.Involutive.toPerm gen0Fun fun x => by revert x; decide

/-- The permutation of the short roots given by the simple reflection `1`. -/
def gen1 : Equiv.Perm (Fin 24) := Function.Involutive.toPerm gen1Fun fun x => by revert x; decide

/-- The permutation of the short roots given by the simple reflection `2`. -/
def gen2 : Equiv.Perm (Fin 24) := Function.Involutive.toPerm gen2Fun fun x => by revert x; decide

/-- The permutation of the short roots given by the simple reflection `3`. -/
def gen3 : Equiv.Perm (Fin 24) := Function.Involutive.toPerm gen3Fun fun x => by revert x; decide

/-- The permutations of the short roots given by the simple reflections. -/
def genPerm (i : Fin 4) : Equiv.Perm (Fin 24) := ![gen0, gen1, gen2, gen3] i

theorem isLiftable_genPerm : CoxeterMatrix.F₄.IsLiftable genPerm := by
  unfold CoxeterMatrix.IsLiftable
  decide +kernel

/-- The finite model of the Coxeter groups of type F₄. -/
def model : CoxeterMatrix.F₄.FiniteModel where
  mTab i j := ([[1, 3, 2, 2], [3, 1, 4, 2], [2, 4, 1, 3], [2, 2, 3, 1]].getD i []).getD j 0
  N := 1152
  words := words
  smul := smul
  certs := CoxeterMatrix.FiniteModel.chunksOf 4 1152 certs
  d := 24
  genPerm := genPerm
  liftable := isLiftable_genPerm
  genCodes := genCodes
  codes := codes
  nr := 24
  reflIdx := reflIdx
  reflConj := reflConj

theorem checkCerts_0 : model.checkCerts 0 144 = true := by decide +kernel

theorem checkCerts_1 : model.checkCerts 144 144 = true := by decide +kernel

theorem checkCerts_2 : model.checkCerts 288 144 = true := by decide +kernel

theorem checkCerts_3 : model.checkCerts 432 144 = true := by decide +kernel

theorem checkCerts_4 : model.checkCerts 576 144 = true := by decide +kernel

theorem checkCerts_5 : model.checkCerts 720 144 = true := by decide +kernel

theorem checkCerts_6 : model.checkCerts 864 144 = true := by decide +kernel

theorem checkCerts_7 : model.checkCerts 1008 144 = true := by decide +kernel

end CoxeterMatrix.F₄
