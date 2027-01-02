/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.GroupTheory.Braid.Jeong7

/-!
# From Jeong's criterion to CAT(0) braid groups

Mathlib has no CAT(κ) spaces, so the geometric part of the argument that the braid group `Bₙ` is
CAT(0) cannot be stated, let alone proved, here. We record it as an explicit hypothesis:
`Braid.CATZeroRoute` bundles two predicates, which are meant to be read as

* `LinkCATOne n`: the diagonal link `lk(e₀₁, |NCPₙ|)` of the Brady–McCammond orthoscheme complex
  of `NCPₙ` is CAT(1);
* `CATZero n`: the braid group `Bₙ` acts properly and cocompactly by isometries on a complete
  CAT(0) space;

together with the cited statements connecting them. Nothing about the predicates is assumed
beyond these fields, so a `Braid.CATZeroRoute` is exactly the list of citations; the theorems
below only combine them with the kernel-checked `Braid.Jeong.criterion_seven`.

The cited statements are:

* `jeong`: S. G. Jeong, *The seven-strand braid group is CAT(0)*, arXiv:2009.09350v1,
  Theorem 12, in contrapositive form: if the links for all `3 ≤ m < n` are CAT(1) and Jeong's
  criterion holds for `n`, then the link for `n` is CAT(1). (Jeong's proof uses HKS, Lemmas 3.12,
  3.15, 3.29 and 3.35–3.37, Bowditch's shortening criterion and the CAT(1)-ness of the spherical
  building of `𝔽ⁿ`.)
* `small`: T. Haettel, D. Kielak, P. Schwer, *The 6-strand braid group is CAT(0)*, Geom. Dedicata
  182 (2016), arXiv:1304.5990, for `3 ≤ m ≤ 6` (the cases `m ≤ 5` are due to T. Brady and
  J. McCammond, *Braids, posets and orthoschemes*, AGT 10 (2010)).
* `catZero_of_link`: Brady–McCammond, *loc. cit.*, Proposition 8.3 and the discussion in Jeong,
  §2.4: if the diagonal link is CAT(1), then the Brady complex `Kₙ/Bₙ` is locally CAT(0), so `Bₙ`
  is CAT(0).

## Main results

* `Braid.CATZeroRoute.linkCATOne_seven`, `Braid.CATZeroRoute.catZero_seven`: given the cited
  statements, the diagonal link for `n = 7` is CAT(1) and `B₇` is CAT(0) (Jeong's Corollary 12).

Jeong's criterion fails for `n = 8` (`Braid.Jeong.not_criterion_eight`), so this route does not
reach `B₈`.
-/

@[expose] public section

namespace Braid

/-- The cited geometric statements of the route "Jeong's criterion ⇒ `Bₙ` is CAT(0)", for
uninterpreted predicates `LinkCATOne` and `CATZero` (see the module docstring). -/
structure CATZeroRoute where
  /-- The diagonal link of the orthoscheme complex of `NCPₙ` is CAT(1). -/
  LinkCATOne : ℕ → Prop
  /-- The braid group `Bₙ` is CAT(0). -/
  CATZero : ℕ → Prop
  /-- Jeong, arXiv:2009.09350v1, Theorem 12 (contrapositive). This field assumes only
  `3 ≤ m < n` for the smaller links, whereas Jeong assumes `m < n`. Jeong's Theorem 11/12 is
  only a sketch, relying on HKS Lemma 3.37. -/
  jeong : ∀ n, (∀ m, 3 ≤ m → m < n → LinkCATOne m) → Jeong.Criterion n → LinkCATOne n
  /-- Brady–McCammond (`m ≤ 5`) and Haettel–Kielak–Schwer (`m = 6`). -/
  small : ∀ m, 3 ≤ m → m ≤ 6 → LinkCATOne m
  /-- Brady–McCammond, Proposition 8.3: a CAT(1) diagonal link makes `Bₙ` CAT(0). -/
  catZero_of_link : ∀ n, LinkCATOne n → CATZero n

namespace CATZeroRoute

variable (R : CATZeroRoute)

/-- Given the cited statements, the diagonal link for `n = 7` is CAT(1). -/
theorem linkCATOne_seven : R.LinkCATOne 7 :=
  R.jeong 7 (fun m h₃ h₇ => R.small m h₃ (by omega)) Jeong.criterion_seven

/-- **Jeong's Corollary 12**, given the cited statements: `B₇` is CAT(0). -/
theorem catZero_seven : R.CATZero 7 := R.catZero_of_link 7 R.linkCATOne_seven

end CATZeroRoute

end Braid
