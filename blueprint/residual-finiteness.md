# Blueprint: are all hyperbolic groups residually finite? (Gromov's question)

Goal set by the owner: prove in Lean that every (word-)hyperbolic group is residually finite.

**Outcome (2027-01-01): the statement is false.** It was refuted in September 2026 by a preprint of
OpenAI, *A torsion-free hyperbolic group that is not residually finite*, which comes with a Lean
formalization (`OAI.Release075.main` in `github.com/openai/math`). We found this during the
literature check (§1.0), before any attempt at a proof. The positive statement therefore cannot
be proved. This blueprint records:

* the landscape and the known equivalences (§1);
* the negative answer and how it was checked here (§2);
* the Lean development in this repository (§3): definitions, the Kapovich–Wise reduction,
  the bridge to the OpenAI statement, and a port of the OpenAI formalization giving the
  unconditional Lean theorem `Group.not_hyperbolicRF : ¬ Group.HyperbolicRF`;
* the attack record (§4): strategies for the positive direction and why each fails; all of them
  must fail, since the statement is false;
* a status table for every step (§5) and the next steps (§6).

Status labels: **Lean** (proved in this repository, sorry-free, standard axioms, declaration
name given); **Lean (external)** (proved in Lean outside this repository and rebuilt here);
**paper** (proved on paper, reference given); **cited hypothesis** (a published theorem that enters
a Lean statement as an explicit `Prop` hypothesis); **conjectural**; **known to fail** (reason
given).

---

## 0. The statement

A group `G` is *residually finite* (RF) if every `g ≠ 1` survives in some finite quotient.
Equivalently, the *finite residual* `R(G)`, the intersection of all finite-index subgroups, is
trivial. A finitely generated group is *(word-)hyperbolic* if, for some (equivalently, every)
finite generating set `S`, geodesic triangles in the Cayley graph `Cay(G, S)` are `δ`-slim for
some `δ`.

**Gromov's question** (Gromov, *Hyperbolic groups*, 1987, §5.3.B, where he suggests the answer
is negative for "generic" groups; Caprace, arXiv:1709.05949, §5): is every hyperbolic
group residually finite?

In Lean (`MathlibStaging/GroupTheory/HyperbolicRF/`):

* `Group.wordDist S g h`, `Group.IsWordGeodesic S p n`, `Group.SlimTriangles S δ`,
  `Group.IsHyperbolic G` (Hyperbolic.lean). `IsHyperbolic G` means: there are a finite
  generating set `S` and `δ : ℕ` such that discrete geodesic triangles (vertex sequences of
  edge-path geodesics of `Cay(G, S)`) are `δ`-slim at vertices.
* `Group.ResiduallyFinite` is Mathlib's (`Mathlib/GroupTheory/ResiduallyFinite.lean`).
* `Group.HyperbolicRF : Prop := ∀ G, IsHyperbolic G → ResiduallyFinite G` (KapovichWise.lean).

**Choices in the definition, and why they are safe.**

1. *Some* finite generating set rather than *every* one. Hyperbolicity of geodesic spaces is a
   quasi-isometry invariant (Bridson–Haefliger, *Metric spaces of non-positive curvature*,
   III.H.1.9), so both choices give the same class of groups. That theorem is **paper**, not
   formalized. The existential choice gives the largest class, so a Lean proof of `HyperbolicRF`
   would have implied the usual statement, and a counterexample to the usual statement is one
   here.
2. Vertex triangles rather than triangles of the metric graph. A vertex-slim Cayley graph is
   hyperbolic and conversely, with `δ` changed by a bounded amount. Points on edges are within
   `1/2` of a vertex, and the slim-triangle, insize and four-point conditions are equivalent up
   to constants (Bridson–Haefliger III.H.1.17 and 1.22; Ghys–de la Harpe, ch. 2). **paper**,
   constants not tracked. The OpenAI formalization uses the same vertex condition, for walks in
   `SimpleGraph.mulCayley S` (§3.3).

**Sanity checks in Lean.** The class is neither empty nor trivially everything:
`Group.isHyperbolic_of_finite` (finite groups, `S = G`, `δ = 1`);
`Int.isHyperbolic_multiplicative` (`ℤ` with `S = {1}`, `δ = 0`: geodesics are monotone and
triangles are degenerate); `FreeGroup.isHyperbolic` (free groups of finite rank with the free
basis, `δ = 0`, tripods; FreeGroup.lean). That some groups are *not* hyperbolic (e.g. `ℤ²`)
needs the "every generating set" direction, hence quasi-isometry invariance. It is not
formalized.

---

## 1. Landscape

References were retrieved on 2027-01-01 from arXiv, Crossref, the journal pages and
`github.com/openai/math`. Items marked *(secondary)* were verified only through a citing source.

### 1.0 The question is now answered negatively

* **OpenAI**, *A torsion-free hyperbolic group that is not residually finite*, preprint,
  23 Sept 2026 (OpenAI "family 252"), `github.com/openai/math/preprints/a-torsion-free-hyperbolic-
  group-that-is-not-residually-finite-September-23-2026/paper.pdf`. Not on arXiv, not refereed.
  Theorem 1.1: *there exists a torsion-free word-hyperbolic group that is not residually finite*.
  The group is `π₁` of a finite Euclidean triangle complex, and some member of a fixed finite
  family of nontrivial "rectangular words" lies in the finite residual; the argument does not
  say which member. Corollary 1.2: `R(G) ⊆ ker ρ` for every `ρ : G → GL_n(K)` over every
  commutative field (via Mal'cev), so `G` is not linear.
  Lean: `OAI.Release075.main : ∃ (G : Type) (_ : Group G), TorsionFree G ∧ WordHyperbolic G ∧
  ¬ Group.ResiduallyFinite G` (`lean/OAI/GroupTheory/Hyperbolic/`, 29 files, about 10.7k
  lines, Lean v4.34.1, only `import Mathlib`), with a comparator challenge file that fixes the
  statement and allows only `propext`, `Quot.sound`, `Classical.choice`.
* **H. Sandhu, A. Thom**, *An example of a non-sofic hyperbolic group*, arXiv:2610.24836
  (Oct 2026). They give a self-contained proof of a strengthening: a torsion-free, 2-dimensional,
  locally CAT(−1) hyperbolic group that is not sofic (hence not RF). They build on and simplify
  the OpenAI construction: marked lines in `F_q⁵` from the Lazebnik–Ustimenko graph `D(5, q)`,
  a rank estimate of Alon–Hall–Knauer–Pinchasi–Yuster, and finite-field interpolation. They
  describe their paper as a commentary on OpenAI 252, and mention an independent AI-assisted
  proof by Douglas–Mghirbi (not checked here). Corollary B: some nontrivial torsion-free
  hyperbolic group has no nontrivial sofic quotient, via Kapovich–Wise Thm 3.4 and
  Elek–Szabó.
* **W. Lee, A. Miasnikov**, arXiv:2612.02155 and arXiv:2612.27504 (Dec 2026). A new random model
  gives torsion-free non-elementary hyperbolic groups that are neither sofic nor RF. Part II
  adds property (FA), and property (T) for odd `p`. Per the abstract of arXiv:2612.02155, OpenAI
  is cited as the source of the zero-divisor counterexample that their model generalizes; we do
  not record further attribution claims.

Consequences for the class (using Kapovich–Wise, below): some nontrivial hyperbolic group has no
nontrivial finite quotient, and some hyperbolic group is not virtually torsion-free.

### 1.1 Equivalent and related formulations

* **Kapovich–Wise**, *The equivalence of some residual properties of word-hyperbolic groups*,
  J. Algebra 223 (2000) 562–583, doi:10.1006/jabr.1999.8104 *(secondary: statements via the
  OpenAI paper, Niblo–Williams and Sandhu–Thom; the J. Algebra text was not accessible)*.
  - Thm 1.2: all hyperbolic groups are RF ⇔ every nontrivial hyperbolic group has a nontrivial
    finite quotient. Equivalently (elementary groups are virtually cyclic, hence RF): every
    non-elementary hyperbolic group has a proper finite-index subgroup. This is the form proved
    in Lean here (§3.2).
  - Thm 5.1: all hyperbolic groups are RF ⇔ all hyperbolic groups are virtually torsion-free.
  - Thm 3.4: a version for other classes of quotients (used by Sandhu–Thom for sofic groups).
* **Olshanskii**, *On residualing homomorphisms and G-subgroups of hyperbolic groups*, IJAC 3
  (1993) 365–409, Theorem 2, in the form stated by Caprace (arXiv:1709.05949, §5, citing also
  Olshanskii, J. Algebra 226 (2000), Lemma 5.1). Let `G` be a non-elementary hyperbolic group and
  `H₁, …, H_k` non-elementary subgroups with `E_G(G) = E_G(H_i) = 1`. Then `G` has a
  non-elementary hyperbolic quotient `φ : G ↠ G̃` with `φ(H_i) = G̃` for all `i`. Here `E_G(H)`
  is the largest finite subgroup normalized by `H` (Olshanskii 1993, Prop. 1). Corollary: any
  two non-elementary hyperbolic groups have a common non-elementary hyperbolic quotient
  (Caprace, §5). Olshanskii (2000) also observed the Kapovich–Wise equivalence
  independently.
* **Agol–Groves–Manning**, *Residual finiteness, QCERF and fillings of hyperbolic groups*,
  Geom. Topol. 13 (2009) 1043–1073, arXiv:0802.0709: if all hyperbolic groups are RF, then every
  quasiconvex subgroup of every hyperbolic group is separable. The proof uses hyperbolic Dehn
  filling, which needs RF of the *quotients*, hence the universal hypothesis.
* **Caprace** (arXiv:1709.05949, *Groups St Andrews 2017*, LMS Lecture Notes 455, 2019), §5:
  if all hyperbolic groups were RF, every non-elementary hyperbolic group would have finite
  simple quotients containing `Alt(n)`, for every `n ≥ 5`. Lubotzky: cocompact lattices in
  `Sp(n,1)` and `F₄⁽⁻²⁰⁾` would fail the congruence subgroup property.
* **Caprace–Conder–Kaluba–Witzel**, arXiv:2011.09276 (JLMS 106, 2022): reformulations through
  finite simple quotients and representation varieties of hyperbolic quotients of `PSL₂(ℤ)`.
  Some hyperbolic Kazhdan groups have finite simple quotients of arbitrarily large rank.
* **Wilton–Sisto**, arXiv:2410.00556: consequences of RF for all hyperbolic groups, including the
  congruence subgroup property for mapping class groups. **X. Tang**, arXiv:2305.15650: if a
  non-RF hyperbolic group exists, a rigid one exists. **Coulon–Osin**, arXiv:1804.09432: a non-RF
  group acting uniformly properly on a hyperbolic space (not hyperbolic itself).
* **Niblo–Williams**, *Engulfing in word-hyperbolic groups*, AGT 2 (2002) 743–755,
  arXiv:math/0209185. If `G` engulfs every finitely generated free subgroup whose limit set is a
  proper subset of `∂G`, then `R(G)` is finite; if `G` is also torsion-free, then `G` is RF.

### 1.2 Classes known to be RF (why each known approach stops short)

* **Linear groups** (Mal'cev 1940). Hyperbolic lattices, hyperbolic Coxeter groups. *Stops
  short:* there are nonlinear hyperbolic groups. M. Kapovich, *Representations of polygons of
  finite groups*, Geom. Topol. 9 (2005), arXiv:math/0310001, Thm 8.1: an infinite hyperbolic
  group all of whose finite-dimensional representations, over any field, have finite image.
  Tholozan–Tsouvalas, arXiv:2207.14356: RF nonlinear hyperbolic groups.
* **Cubulated hyperbolic groups.** Agol, *The virtual Haken conjecture*, Doc. Math. 18 (2013),
  arXiv:1204.2810, with an appendix by Agol–Groves–Manning: hyperbolic groups acting properly and
  cocompactly on CAT(0) cube complexes are virtually special. Haglund–Wise, GAFA 17 (2008):
  virtually special groups are linear over `ℤ` *(secondary)*, hence RF. This covers C′(1/6)
  small cancellation groups (Wise, GAFA 14 (2004) *(secondary)*), random groups at density
  `< 1/6` (Ollivier–Wise, TAMS 363 (2011)), hyperbolic free-by-cyclic groups, and groups with a
  quasiconvex hierarchy (Wise, *The structure of groups with a quasiconvex hierarchy*, Ann. Math.
  Studies 209, 2021). *Stops short:* Kazhdan groups have a global fixed point on every CAT(0)
  cube complex (Niblo–Reeves), and infinite hyperbolic Kazhdan groups exist: lattices in
  `Sp(n,1)`, random groups at density `> 1/3` (Żuk, GAFA 13 (2003); Kotowski–Kotowski, JLMS 88
  (2013), arXiv:1106.2242), and Caprace's 16-relator group (arXiv:1708.09772).
* **Random groups (Gromov density model).** Cubulated for `d < 1/6`. Nontrivial cubical actions
  for `d < 5/24` (Mackay–Przytycki, arXiv:1407.0332) and `d < 3/14` (Montee, arXiv:2106.14931).
  No (T) for `d < 1/4` (Ashcroft, arXiv:2206.14616). Square model: RF for `d < 3/10`
  (Odrzygóźdź, arXiv:1610.03376). Not n-cubulated (Munro, arXiv:2403.08522). RF in the density
  model for `d ∈ (1/6, 1/2)`: no result found (negative search).
* **One-relator groups.** With torsion: virtually special (Wise 2021, Cor. 19.2 *(secondary)*)
  and virtually free-by-cyclic (Kielak–Linton, arXiv:2302.11500). With negative immersions:
  hyperbolic and virtually special (Linton, *One-relator hierarchies*, arXiv:2202.11324; Louder–
  Wilton, Duke 171 (2022)). All hyperbolic one-relator groups: claimed virtually compact special
  by OpenAI (preprint, Sept 2026), not refereed.
* **Hopf property** (implied by RF for finitely generated groups, by Mal'cev). Sela, Topology 38
  (1999): torsion-free hyperbolic groups are Hopfian. This is consistent evidence only; it does
  not imply RF.

### 1.3 Non-RF groups in non-positive curvature (hostile-referee benchmarks)

Any proposed key lemma must fail for these, or use hyperbolicity in an essential way.

* **Wise**, *Complete square complexes*, Comment. Math. Helv. 82 (2007), and his 1996 thesis:
  compact non-positively curved square complexes with non-RF `π₁`, one of which has no finite
  quotients; the universal covers are products of trees.
* **Burger–Mozes**, *Lattices in product of trees*, Publ. IHÉS 92 (2000): infinite finitely
  presented simple groups acting freely and cocompactly on products of trees.
* These are CAT(0) but not hyperbolic, because they contain `ℤ²`.

---

## 2. The negative answer and how it was checked here

### 2.1 The construction, in outline (from the OpenAI introduction and Sandhu–Thom)

Fix a large `r` and a large prime field `F_q`. Choose many affine lines, each with a marked
point; a point is incident to a line when it lies on the line away from the mark. Deleting labels
on short cycles gives an incidence graph of large girth. The triangle complex has three vertices
`V, W, O`; each line label gives an `r × r` array of edges `V → W`, completed to triangles
through `O` according to Cartesian-product coordinates. Two rows and two columns of an array give
a four-edge loop, whose group element is a *rectangular word*.

* **Geometry:** link bounds make the complex satisfy an angular criterion. Reduced planar
  fillings and angular Gauss–Bonnet show that the rectangular words are nontrivial and the group
  is torsion-free; an inradius bound gives thin triangles.
* **Algebra:** if every rectangular word survived in some finite quotient, the regular
  permutation representation of a product of such quotients would make each edge array a block
  matrix of large rank. Product Lagrange interpolation at the marked points gives a tensor
  identity whose two sides have incompatible ranks, uniformly in the order of the quotient. So
  some rectangular word lies in `R(G)`.

### 2.2 Verification in this repository

* **Independent rebuild with the pinned toolchain** (Lean v4.34.1, Mathlib `d13f23b`, the
  versions of `openai/math`). The 29 files were fetched from GitHub (the `lean/` directory,
  2026-12-31 state), then compiled module by module and `#print axioms OAI.Release075.main` was
  run. Result: all 29 modules compile without errors, warnings or `sorry`, and the axioms are
  `[propext, Classical.choice, Quot.sound]` (§5, row V1).
* **Statement check.** The definitions `TorsionFree`, `Geodesic`, `SideThin`, `WordHyperbolic`
  in `OAI/GroupTheory/Hyperbolic/Model.lean` coincide verbatim with the comparator challenge file.
  They are copied, again verbatim, to `Group.Cayley.*` in CayleyGraph.lean. We prove in Lean
  that `WordHyperbolic G → IsHyperbolic G` (`Group.Cayley.isHyperbolic_of_wordHyperbolic`), and
  hence `Group.Cayley.not_hyperbolicRF : NonRFStatement → ¬ HyperbolicRF`.
* **Port to this repository's toolchain** (Lean v4.38.0-rc2, Mathlib `8fb93f0`), in
  `NonRF/` (29 files, about 11.9k lines). The changes are adaptations to Mathlib API drift only:
  - `Matrix.rank` is now defined through `cRank`;
  - `CategoryTheory.End` is now a structure;
  - `Nat.iterate` unfolds differently;
  - deprecated names were replaced.

  The repository's linters required a few more changes: `change` was replaced by
  `refine (?_ : T)`, docstrings and line breaks were added, and unused `Fintype` hypotheses were
  replaced by `Finite`. Each file's docstring lists its changes. `linter.staging.proofLength` is
  disabled for two long proofs (`TriangleFilling.wedge`, `FullFilling.wedge`); no other linter is
  disabled. This gives the unconditional `Group.not_hyperbolicRF` (Counterexample.lean).
* **Hostile referee on the counterexample.** The claim is consistent with the constraints of §1:
  - by Agol and Haglund–Wise the group cannot be cubulated, and it is not: it is a 2-complex
    group with a rank obstruction;
  - it is not linear (Corollary 1.2), which is compatible with Kapovich's nonlinear examples;
  - Sela's Hopf property is not contradicted (non-RF groups can be Hopfian).

  Two independent written proofs of closely related statements exist: Sandhu–Thom
  (non-sofic), and Lee–Miasnikov (random model generalizing the OpenAI zero-divisor counterexample). The main risk is not a gap in the mathematics but a mismatch between the formal
  definitions and the intended ones; the statement check above addresses that.

---

## 3. The Lean development

All files are in `MathlibStaging/GroupTheory/HyperbolicRF/`. The axioms of every main theorem
are pinned by `#guard_msgs in #print axioms` in `Examples.lean`: only `propext`,
`Classical.choice`, `Quot.sound`. No `sorry` and no `native_decide`.

### 3.1 Foundations

| node | content | status |
|---|---|---|
| F1 | word distance, discrete geodesics, slim triangles, `IsHyperbolic` | Lean (Hyperbolic.lean) |
| F2 | finite groups are hyperbolic | Lean `Group.isHyperbolic_of_finite` |
| F3 | `ℤ` is hyperbolic (`wordDist = |b − a|`, triangles 0-slim) | Lean `Int.isHyperbolic_multiplicative` |
| F4 | free groups of finite rank are hyperbolic (0-slim) | Lean `FreeGroup.isHyperbolic` |
| F5 | finite residual `R(G)`: normal, `RF ↔ R(G) = ⊥`, functorial | Lean `Group.finiteResidual`, `Group.map_finiteResidual_le` (FiniteResidual.lean) |
| F6 | RF + not virtually cyclic ⇒ proper finite-index subgroup | Lean `Group.exists_finiteIndex_ne_top_of_residuallyFinite` |
| F7 | finite-index RF subgroup ⇒ RF; cyclic and virtually cyclic groups are RF | Lean `Group.residuallyFinite_of_finiteIndex`, `IsCyclic.residuallyFinite`, `IsVirtuallyCyclic.residuallyFinite` |
| F8 | virtually cyclic groups are finitely generated | Lean `IsVirtuallyCyclic.isMulFG` |
| F9 | independence of the generating set | paper (QI invariance), not formalized; avoided by the existential definition (§0) |
| F10 | `IsHyperbolic` ⇔ usual hyperbolicity of `Cay(G,S)` | paper (§0, item 2), not formalized |
| F11 | word distance = graph distance in `mulCayley S`; Cayley-graph definition ⇒ `IsHyperbolic` | Lean `Group.Cayley.wordDist_eq_dist`, `Group.Cayley.isHyperbolic_of_wordHyperbolic` |

### 3.2 The Kapovich–Wise reduction (KapovichWise.lean)

Statements: `Group.HyperbolicRF`, `Group.NonelementaryHasProperFiniteIndex` (every non-virtually-
cyclic hyperbolic group has a proper finite-index subgroup).

Cited hypotheses, as named `Prop`s (never axioms):

* `Group.FreeProductIntHyperbolic`: `G` hyperbolic ⇒ `G ∗ ℤ` hyperbolic (Mathlib's
  `Monoid.Coprod`). **Paper**: free products of hyperbolic groups are hyperbolic (Gromov 1987;
  e.g. Bridson–Haefliger, or via the combination theorem). Not formalized here.
* `Group.OlshanskiiNormalQuotient`: if `G` is hyperbolic and `N ⊴ G` is not virtually cyclic,
  then there are a hyperbolic, non-virtually-cyclic `Q` and `φ : G → Q` with `φ(N) = Q`.
  *Derivation from Olshanskii's Thm 2 (paper).* Let `E = E_G(G)` be the largest finite normal
  subgroup; it exists because hyperbolic groups have finitely many conjugacy classes of finite
  subgroups. `Ḡ = G/E` is hyperbolic (finite kernel), and `E_Ḡ(Ḡ) = 1` (the preimage of a finite
  normal subgroup is finite normal). `N̄ = NE/E` is normal and not virtually cyclic:
  finite-by-virtually-cyclic groups are virtually cyclic. For non-elementary `N̄`, `E_Ḡ(N̄)` is
  the largest finite subgroup normalized by `N̄` (Olshanskii, Prop. 1). It is normal in `Ḡ`,
  because its conjugates are normalized by `N̄`, so it lies in `E_Ḡ(Ḡ) = 1`. Theorem 2 with
  `k = 1` gives `Ḡ ↠ Q` with `N̄ ↦ Q`; compose with `G ↠ Ḡ`.

Lean results:

| node | content | status |
|---|---|---|
| K1 | if `1 ≠ k ∈ R(G)`, then `R(G ∗ ℤ)` is not virtually cyclic | Lean `Group.not_isVirtuallyCyclic_finiteResidual_coprod` |
| K2 | easy direction `HyperbolicRF → NonelementaryHasProperFiniteIndex` | Lean `Group.HyperbolicRF.nonelementaryHasProperFiniteIndex` |
| K3 | hard direction, from the two cited hypotheses | Lean `Group.NonelementaryHasProperFiniteIndex.hyperbolicRF` |
| K4 | the equivalence | Lean `Group.hyperbolicRF_iff` |
| K5 | given Olshanskii's common quotient theorem (`Group.OlshanskiiCommonQuotient`), it suffices to treat the non-elementary hyperbolic quotients of one fixed non-elementary hyperbolic group `H` (e.g. `Δ(2,3,7)`, `A₅ ∗ A₅`) | Lean `Group.nonelementaryHasProperFiniteIndex_iff_quotients` |
| K6 | given Mal'cev's theorem (`Group.MalcevTheorem`), one nontrivial finite-dimensional linear representation of each non-elementary hyperbolic group suffices | Lean `Group.nonelementaryHasProperFiniteIndex_of_linear` |

*K1 replaces a case distinction in Kapovich–Wise.* If `R(G)` is finite, no quotient can be
surjected onto by `R(G)`, so one passes to `G' = G ∗ ℤ`. The conjugates `tⁿ k t⁻ⁿ` lie in
`R(G')`, because `R(G) ⊆ R(G')` and `R(G')` is normal. Under the homomorphism
`G ∗ ℤ → (ℤ → G) ⋊ ℤ` (`Group.wreathHom`), the conjugate `tⁿ k t⁻ⁿ` maps to `k` placed in
position `n` (`Group.wreathHom_conj`). The subgroup these images generate is not finitely
generated, by a support argument (`Group.not_isMulFG_closure_mulSingle`). But a subgroup of an
image of a virtually cyclic group would be finitely generated.

*K3 in one line:* `R(G') ↦ Q` and `Q ⊋ L` of finite index give `R(G') ⊆ φ⁻¹(L)`, so
`Q = φ(R(G')) ⊆ L`, a contradiction (`Group.eq_top_of_map_finiteResidual_eq_top`).

### 3.3 Bridge to the OpenAI formalization (CayleyGraph.lean)

| node | content | status |
|---|---|---|
| B1 | verbatim copies `Group.Cayley.TorsionFree`, `Geodesic`, `SideThin`, `WordHyperbolic`, and the statement `Group.Cayley.NonRFStatement` of `OAI.Release075.main` | Lean (definitions) |
| B2 | `WordHyperbolic G → IsHyperbolic G` | Lean `Group.Cayley.isHyperbolic_of_wordHyperbolic` |
| B3 | `NonRFStatement → ¬ HyperbolicRF` | Lean `Group.Cayley.not_hyperbolicRF` |
| B4 | with K4: a non-elementary hyperbolic group with no proper finite-index subgroup | Lean `Group.Cayley.exists_no_properFiniteIndex` (hypotheses: `NonRFStatement`, `FreeProductIntHyperbolic`, `OlshanskiiNormalQuotient`) |

### 3.4 The counterexample itself

| node | content | status |
|---|---|---|
| C1 | `OAI.Release075.main` with the pinned toolchain | Lean (external), rebuilt here: §5 V1 |
| C2 | port to this repository (`NonRF/`, `OAI.Release075.main`) | Lean (ported; authors OpenAI, Apache-2.0) |
| C3 | `Group.Cayley.nonRFStatement`, `Group.not_hyperbolicRF : ¬ HyperbolicRF` | Lean (Counterexample.lean) |

---

## 4. Attack record

We record the plans for the positive direction and why each fails. The negative answer became
known during the literature check (§1.0). Since `HyperbolicRF` is false, any key lemma that would
prove it is false too. For each one we give the concrete reason.

**A1. Linear representations (K6).** Key lemma: *every non-elementary hyperbolic group has a
nontrivial finite-dimensional linear representation.* **Known to fail.**

* Benchmark: Burger–Mozes simple groups have no nontrivial linear representations, because a
  finitely generated linear group is RF. So the lemma would have to use hyperbolicity
  essentially.
* Kapovich's group (Thm 8.1) has only finite-image representations. That is not yet a
  counterexample, because finite image may be nontrivial.
* Failure: by B4 there is a non-elementary hyperbolic `Q` with no proper finite-index subgroup,
  and by Mal'cev every linear representation of `Q` is trivial (its image is finitely generated,
  linear, hence RF, and has no finite quotients). This uses the cited hypotheses of K4.

**A2. Cubulating a quotient.** Key lemma: *every non-elementary hyperbolic group has a
non-elementary virtually special (e.g. cubulated hyperbolic) quotient.* With Agol and
Haglund–Wise this would give proper finite-index subgroups. **Known to fail.**

* Property (T) passes to quotients, and infinite cubulated groups do not have (T). So the lemma
  is false for every infinite hyperbolic Kazhdan group, e.g. lattices in `Sp(n,1)`, even though
  these are RF.
* The cubulation route can therefore never cover Kazhdan groups, and Lee–Miasnikov's non-RF
  examples with (T) show this is exactly where counterexamples live.

**A3. Reduction to one group and finite simple quotients (K5).** Key lemma: *every
non-elementary hyperbolic quotient of `Δ(2,3,7)` has a Hurwitz (finite simple) quotient.* This
is equivalent to the conjecture given Olshanskii's common quotient theorem (K5). **Known to
fail:** by B4 and K5 some such quotient has no finite quotient at all.

**A4. First-moment heuristic for random quotients** (a test of the negative direction, done
before the literature check). `|Hom(Δ(2,3,7), S_n)| = (n!)^{1 + 1/42 + o(1)}` (Liebeck–Shalev,
Müller–Puchta; `−χ^{orb}(Δ) = 1/42`). A random long relator `r` is killed by a transitive action
with image `A_n` with probability about `2/n!`, and by an action through a finite quotient `F`
of `Δ` with probability about `1/|F|` when `r` equidistributes in `F`. The expected number of
finite quotients of `Δ/⟨⟨r⟩⟩` is then at most
`Σ_n (n!)^{1/42 − 1} + Σ_F 1/|F| + (contribution of F with |F| ≳ e^{cℓ})`.

* The first two sums are small constants. This suggests that a positive proportion of random
  one-relator quotients have no finite quotients of moderate size, in line with Gromov's remark.
* The last term is not controlled: for huge `F`, `r` does not equidistribute and
  `P(r ∈ ker) ≥ ρ(Δ)^ℓ`, where `ρ(Δ)` is the spectral radius of the simple random walk on `Δ`.
  There are infinitely many such `F` with injectivity radius at most `ℓ`.

Status: **heuristic, inconclusive**. It cannot prove either direction. The actual
counterexamples (§2.1) avoid probability: a uniform rank obstruction handles all finite
quotients at once.

**A5. Engulfing (Niblo–Williams).** Key lemma: *every hyperbolic group engulfs its free
subgroups with proper limit set.* This gives `R(G)` finite, and RF in the torsion-free case.
**Known to fail** for the torsion-free OpenAI group, which is not RF. So the engulfing
hypothesis fails for it.

---

## 5. Status of the argument

| row | claim | status |
|---|---|---|
| S1 | `∀ G hyperbolic, ResiduallyFinite G` (`Group.HyperbolicRF`) | **known to fail**: OpenAI (Sept 2026); in Lean here as `Group.not_hyperbolicRF : ¬ Group.HyperbolicRF` (unconditional, standard axioms) |
| S2 | Kapovich–Wise equivalence | Lean `Group.hyperbolicRF_iff`, from 2 cited hypotheses |
| S3 | free products with `ℤ` preserve hyperbolicity | cited hypothesis (paper) |
| S4 | Olshanskii's normal-subgroup quotient theorem | cited hypothesis (paper; derivation in §3.2) |
| S5 | the definition `IsHyperbolic` is the usual one | paper (§0); Lean sanity checks F2–F4, F11 |
| S6 | there is a non-elementary hyperbolic group without proper finite-index subgroups | Lean `Group.Cayley.exists_no_properFiniteIndex`, from S3 and S4 (and `NonRFStatement`, now proved as `Group.Cayley.nonRFStatement`) |
| V1 | `OAI.Release075.main` rebuilt with Lean v4.34.1 / Mathlib `d13f23b`; axioms | **Lean (external), rebuilt 2027-01-01**: all 29 modules compile with no errors, warnings or `sorry`; `#print axioms OAI.Release075.main` = `[propext, Classical.choice, Quot.sound]`; the definitions in `Model.lean` coincide with the challenge file |
| V2 | port to Lean v4.38.0-rc2 / Mathlib `8fb93f0`, unconditional `Group.not_hyperbolicRF` | **Lean**: builds with `--wfail`, `lake lint` and `mirror_imports` pass, axioms `[propext, Classical.choice, Quot.sound]` |
| A1–A5 | positive strategies | known to fail / heuristic (§4) |

---

## 6. Next steps

1. Bring the two long proofs of `NonRF/` under the proof-length limit, and trim
   `public import Mathlib` to specific imports.
2. Formalize the cited hypotheses S3 and S4, or at least S3. With S3 and S4 formalized,
   `Group.Cayley.exists_no_properFiniteIndex` becomes unconditional: a hyperbolic group with no
   nontrivial finite quotient.
3. Formalize the independence of the generating set (F9), so that `¬ HyperbolicRF` is literally
   the negation of the textbook statement for every generating set.
4. Still-open residual questions that the counterexample leaves: residual finiteness of
   hyperbolic groups in specific classes, e.g. random groups in the density model with
   `d ∈ (1/6, 1/2)`; quasiconvex subgroup separability of particular Kazhdan hyperbolic groups;
   whether Caprace's 16-relator Kazhdan group has non-abelian finite simple quotients
   (Caprace, §5).
