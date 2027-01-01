/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.GroupTheory.Braid.Jeong7Data

/-!
# Jeong's criterion for `n = 7`: the tables, part 1

Kernel checks of part of the tables of the certificate
`MathlibStaging.GroupTheory.Braid.Jeong7Data` (see `Braid.Jeong.Check.Data.Valid`). The checks
are split over several files to keep the memory use of the kernel low.
-/

set_option Elab.async false

@[expose] public section

namespace Braid.Jeong.Check.Data7

open Braid.NCP

/-- The elements listed in the certificate are exactly the elements of `𝒩𝒞𝒫₇`. -/
theorem ncInner_eq : (ncInner 7 == elems) = true := by decide +kernel

/-- The per-element data of the certificate is correct. -/
theorem infoValid : data.infoValid = true := by decide +kernel

end Braid.Jeong.Check.Data7
