/-
Copyright (c) 2026 OpenAI. Ported and modified for this repository; see NOTICE.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibStaging.Init
public import Mathlib
public import MathlibStaging.GroupTheory.HyperbolicRF.NonRF.Hyperbolicity

/-!
# A torsion-free hyperbolic group that is not residually finite

This file proves the main theorem `OAI.Release075.main`: there is a torsion-free word hyperbolic
group that is not residually finite. Ported from `lean/OAI/GroupTheory/Hyperbolic/Main.lean` of
github.com/openai/math (Apache-2.0), formalizing OpenAI, *A torsion-free hyperbolic group that is
not residually finite* (preprint, 23 September 2026); changes: none beyond the module header.
-/

@[expose] public section

namespace OAI

namespace Release075

theorem main : ∃ (G : Type) (_ : Group G),
    TorsionFree G ∧ WordHyperbolic G ∧ ¬ Group.ResiduallyFinite G := by
  obtain ⟨q,r,hq,hr,hrq,hrb,⟨d⟩⟩ := exists_markedLineData
  let : Fact q.Prime := ⟨hq⟩
  have hq200 : 200 ≤ q := by
    have hb : 200 ≤ 100*100^20 := by norm_num
    omega
  exact ⟨(d.presentation hr).GroupType, inferInstance,
    d.presentation_torsionFree hr, d.presentation_wordHyperbolic hr,
    d.actual_presentation_not_residuallyFinite hr hrq hq200⟩

end Release075

end OAI
