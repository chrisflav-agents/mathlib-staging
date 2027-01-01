/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.GroupTheory.Braid.Jeong7Tables1
public import MathlibStaging.GroupTheory.Braid.Jeong7Tables2
public import MathlibStaging.GroupTheory.Braid.Jeong7Search0
public import MathlibStaging.GroupTheory.Braid.Jeong7Search1
public import MathlibStaging.GroupTheory.Braid.Jeong7Search2
public import MathlibStaging.GroupTheory.Braid.Jeong7Search3
public import MathlibStaging.GroupTheory.Braid.Jeong7Search4
public import MathlibStaging.GroupTheory.Braid.Jeong7Search5
public import MathlibStaging.GroupTheory.Braid.Jeong7Search6

/-!
# Jeong's criterion for `n = 7`

We check the certificate of `MathlibStaging.GroupTheory.Braid.Jeong7Data` in the kernel and
obtain Jeong's Theorem 5 (S. G. Jeong, *The seven-strand braid group is CAT(0)*,
arXiv:2009.09350v1): no chain `F` of `𝒩𝒞𝒫₇` such that `F` and `F*` both satisfy Conditions I–IV
exists. Jeong checked this "by inspection". Here all 85099 chains of `𝒩𝒞𝒫₇` are checked, split
over the files `MathlibStaging.GroupTheory.Braid.Jeong7Search0`–`Jeong7Search6`.

## Main results

* `Braid.Jeong.criterion_seven`: `Braid.Jeong.Criterion 7`.
-/

set_option Elab.async false

@[expose] public section

namespace Braid.Jeong.Check.Data7

open Braid.NCP

/-- All tables of the certificate are correct. -/
theorem valid : data.Valid = true := by
  simp only [Data.Valid, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨ncInner_eq, by decide +kernel⟩, infoValid⟩, orderValid⟩, rankValid⟩, crossTabValid⟩

/-- The chains with one element pass the check. -/
theorem checkTops : data.checkTops = true := by decide +kernel

/-- All slices of pairs pass the check. -/
theorem sliceChecks : SliceChecks data.allPairs data.checkPair 0
      [21, 130, 151, 260, 348, 402, 514, 607, 768, 850, 932, 1107, 1218, 1343, 1649, 1700, 1913,
      2068, 2220, 2352, 2447, 2915, 3192, 3248, 3575, 3850, 4092, 4236, 4336, 4409, 4465, 4740,
      5215, 5852] :=
  ⟨slice_0, slice_1, slice_2, slice_3, slice_4, slice_5, slice_6, slice_7, slice_8, slice_9,
    slice_10, slice_11, slice_12, slice_13, slice_14, slice_15, slice_16, slice_17, slice_18,
    slice_19, slice_20, slice_21, slice_22, slice_23, slice_24, slice_25, slice_26, slice_27,
    slice_28, slice_29, slice_30, slice_31, slice_32, slice_33, slice_34⟩

end Braid.Jeong.Check.Data7

namespace Braid.Jeong

/-- **Jeong's Theorem 5** (arXiv:2009.09350v1): there is no chain `F` of `𝒩𝒞𝒫₇` such that both
`F` and its dual `F*` satisfy Conditions I–IV. -/
theorem criterion_seven : Criterion 7 :=
  Check.Data.criterion_of_slices Check.Data7.valid Check.Data7.checkTops _ Check.Data7.sliceChecks

end Braid.Jeong
