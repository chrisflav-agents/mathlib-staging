/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import MathlibStaging.GroupTheory.HyperbolicRF.CayleyGraph
public import MathlibStaging.GroupTheory.HyperbolicRF.NonRF.Main

/-!
# Not every hyperbolic group is residually finite

We connect the ported OpenAI formalization (`MathlibStaging.GroupTheory.HyperbolicRF.NonRF`) to
the statements of this development: the OpenAI theorem `OAI.Release075.main` is literally the
statement `Group.Cayley.NonRFStatement` (the definitions `OAI.Release075.TorsionFree` and
`OAI.Release075.WordHyperbolic` agree verbatim with `Group.Cayley.TorsionFree` and
`Group.Cayley.WordHyperbolic`), so Gromov's question whether every hyperbolic group is residually
finite has a negative answer.

## Main results

* `Group.Cayley.nonRFStatement`: the statement of the OpenAI theorem holds.
* `Group.not_hyperbolicRF`: not every hyperbolic group is residually finite (stated for groups
  in `Type`, i.e. universe `0`, since the group of the OpenAI theorem lives in `Type`).
-/

@[expose] public section

namespace Group

namespace Cayley

/-- The statement of the OpenAI theorem holds: there is a torsion-free word-hyperbolic group that
is not residually finite. -/
theorem nonRFStatement : NonRFStatement := by
  obtain ⟨G, _, h₁, h₂, h₃⟩ := OAI.Release075.main
  exact ⟨G, inferInstance, h₁, h₂, h₃⟩

end Cayley

/-- Not every hyperbolic group is residually finite. This is stated for groups in `Type`
(universe `0`), the universe of the group constructed in `OAI.Release075.main`. -/
theorem not_hyperbolicRF : ¬ Group.HyperbolicRF.{0} :=
  Group.Cayley.not_hyperbolicRF Group.Cayley.nonRFStatement

end Group
