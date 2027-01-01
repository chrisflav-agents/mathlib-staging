# Blueprint: the mathematics of Petra Schwer, open problems, and Lean-tractable targets

Goal of this document: survey the research of **Petra Schwer** (Heidelberg; earlier Magdeburg and
KIT; her early papers are published under **Petra Hitzelberger**). Collect the open problems stated
in her papers and in the closely related literature, and rank them by how likely a strong agent is
to make progress in weeks with every claimed result machine-checked in Lean. This is the survey and
problem-selection stage. It contains no Lean code. The top three problems get node-by-node attack
plans in the style of `blueprint/albanese.md`.

Compiled 2027-01-01.

**How this was checked.**
- **Publication list.** It was built from three sources: the arXiv API (`au:Schwer_P`,
  `au:Hitzelberger`, full-name searches), Crossref (author queries) and OpenAlex (author records
  `A5000577055` "Petra Schwer", 53 works, and `A5042917802` "Petra Hitzelberger", 10 works).
  Every entry below has an arXiv id or DOI that was retrieved from one of them.
- **Not reachable.** Her homepage (`mathi.uni-heidelberg.de/~schwer/`) returned HTTP 403 from
  this sandbox. zbMATH was behind a bot check, and MathSciNet is not reachable. So items that only
  appear on her homepage or in MathSciNet, such as non-arXiv proceedings or items without a DOI,
  may be missing.
- **Quotations.** Statements of open problems were copied from the arXiv LaTeX sources, which were
  downloaded and read. Theorem and question numbers marked *(num?)* were reconstructed from the
  LaTeX theorem counters, not read off a compiled PDF; where other authors cite the same numbers,
  they agree. Section names are as in the arXiv versions, and journal versions may be numbered
  differently.
- **State of the art.** This comes from OpenAlex lists of citing works (`filter=cites:`) and
  targeted arXiv searches, retrieved 2027-01-01. It is not exhaustive. "No resolution found" means
  exactly that; it does not mean "open".
- **Preprints.** Several results of 2026 cited here (Fioravanti, Wegener, Masters, Gobet) are
  recent arXiv preprints and, as far as we know, not refereed.

Status legend in the plans: **mathlib** (declaration name given), **staging** (this repository),
**partly**, **missing**. Size estimates are lines of Lean for the missing part against the pinned
Mathlib (`8fb93f0`, Lean `v4.38.0-rc2`).

---

## 0. Overview of her research

Schwer's work sits where buildings, Coxeter groups and their combinatorics meet geometric group
theory and arithmetic geometry. It falls into five themes:

- **A. Affine and non-discrete buildings.** Λ-buildings, their axioms, Kostant convexity, base
  change, structure theorems and compactifications. This is her thesis line, 2005–2023.
- **B. Nonpositive curvature.** CAT(0) braid groups, systolic complexes and triangle groups, and
  CAT(0) cube complexes (a Springer LNM book).
- **C. Coxeter-group combinatorics.** Reflection length in affine Coxeter groups, shadows, the
  "galaxy" of Coxeter systems, involutions, non-crossing partitions inside buildings, and Bruhat
  intervals in affine Weyl groups.
- **D. Folded galleries and affine Deligne–Lusztig varieties (ADLVs).** Her long collaboration with
  E. Milićević and A. Thomas: labelled folded alcove walks, root operators, chimney retractions,
  and dimensions and nonemptiness of ADLVs.
- **E. Conjugation in Euclidean isometry groups.** Mod-sets, conjugacy classes, and conjugator
  length in affine Coxeter and crystallographic groups.

There are also an applied paper (TriCCo, climate-model grids), expository and educational writing,
and Oberwolfach workshop organisation.

Her frequent coauthors are E. Milićević, A. Thomas, Y. Santos Rêgo, K. Struyve and L. Kramer.

---

## 1. Publications, verified, grouped by theme

Format: authors, *title*, venue (year), identifiers, then a summary.

### A. Affine, non-discrete and Λ-buildings

**A1.** P. Hitzelberger, A. Lytchak, *Spaces with many affine functions*, Proc. AMS 135 (2007).
DOI 10.1090/s0002-9939-07-08728-x, arXiv math/0511583.
- Main theorem: a geodesic metric space has affine functions that separate points if and only if it
  is isometric to a convex subset of a normed space with strictly convex norm.
- A bicombing version is also proved.
- No open problems are stated.

**A2.** P. Hitzelberger, *Kostant convexity for affine buildings*, Forum Math. 22 (2010).
DOI 10.1515/forum.2010.051, arXiv math/0701094.
- Setting: a thick simplicial affine building, with r the retraction centred at an alcove and ρ the
  retraction from a chamber at infinity.
- Result: for a special vertex x, ρ(r⁻¹(W.x)) = conv(W.x) ∩ (x + coroot lattice).
- The proof reduces to Coxeter-complex combinatorics and a character formula.
- Application: characterises when U t′ K ∩ K t K ≠ ∅ for groups with an affine BN-pair.

**A3.** P. Hitzelberger, L. Kramer, R. M. Weiss, *Non-discrete Euclidean buildings for the Ree and
Suzuki groups*, Amer. J. Math. 132 (2010). DOI 10.1353/ajm.0.0133, arXiv 0810.2725.
- Classifies the non-discrete Euclidean buildings ("Bruhat–Tits spaces") whose building at
  infinity is the fixed-point set of a polarity of a B₂, F₄ or G₂ building of Suzuki or Ree type.
- In the F₄ case the Weyl group is non-crystallographic.
- These spaces embed in the Bruhat–Tits space of the ambient building.

**A4.** P. Hitzelberger (Schwer), *Generalized affine buildings*, PhD thesis, Münster (2008/09),
arXiv 0902.1107. Title-page title: "Automorphisms, affine Suzuki–Ree buildings and convexity".
Unpublished as a journal paper.
- An extension theorem for isomorphisms of buildings at infinity.
- An algebraic existence proof for affine Suzuki–Ree buildings.
- Kostant convexity for simplicial buildings and for Λ-buildings.
- States the open problems S1–S3 below. S3, the (FC) conjecture, is proved in the thesis appendix.

**A5.** P. Hitzelberger, *Non-discrete affine buildings and convexity*, Adv. Math. 227 (2011).
DOI 10.1016/j.aim.2011.01.019, arXiv 0906.4925.
- Proves Kostant convexity for thick non-discrete Λ-buildings, thick with respect to the full
  affine Weyl group W ⋉ Λⁿ, by metric methods.
- Along the way: segments lie in apartments, and the retractions are distance-diminishing.
- The section "Loose ends" states the general convexity conjecture (problem S1).

**A6.** P. Schwer, *Axioms of affine buildings*, arXiv 0909.2967 (2009). No journal version found;
it appears to be superseded by A8.
- Proves that several axiom systems for affine buildings are equivalent.
- Gives a combinatorial proof that the spherical building at infinity exists.
- Shows that being an affine building does not depend on the metric.

**A7.** P. Schwer, K. Struyve, *Λ-buildings and base change functors*, Geom. Dedicata 157 (2012;
online 2011). DOI 10.1007/s10711-011-9611-2, arXiv 0910.1482.
- Constructs a base-change functor for Λ-buildings along morphisms of ordered abelian groups
  Λ → Λ′, analogous to the one for Λ-trees.
- Consequences: Λ-buildings are closed under ultracones and asymptotic cones, admit
  complex-of-groups decompositions, and satisfy fixed-point theorems.

**A8.** C. D. Bennett, P. Schwer, K. Struyve, *On axiomatic definitions of non-discrete affine
buildings*, Adv. Geom. 14 (2014). DOI 10.1515/advgeom-2014-0017, arXiv 1003.3050.
- Proves that the metric, exchange and atlas axiom systems for Λ-buildings are equivalent.
- The definition depends only on the topological class of the metric on the model space.
- Shows that certain metric axioms are sharp, correcting an implicit assumption in Ronan's book.
- States the open problem S4.

**A9.** P. Schwer, K. Struyve, *Epimorphisms of pseudo-quadratic polar spaces*, J. Algebra 430
(2015). DOI 10.1016/j.jalgebra.2015.01.028, arXiv 1210.8356.
- Classifies type-preserving epimorphisms of the buildings of pseudo-quadratic form type
  BC_l(K, K₀, σ, L, q₀), l ≥ 2.
- This completes the classification of epimorphisms of irreducible spherical Moufang buildings of
  rank ≥ 2.

**A10.** P. Schwer, D. Weniger, *A structure theorem for euclidean buildings*, J. Geom. 110 (2019).
DOI 10.1007/s00022-019-0473-3, arXiv 1801.10394.
- An affine analogue of Scharlau's reduction theorem: X ≅ X̄ × ℝᵏ, where ∂X̄ is the thick reduction
  of ∂X.
- Embeddings of thick spherical buildings at infinity extend to embeddings of the Euclidean
  buildings.

**A11.** C. Ciobotaru, L. Kramer, P. Schwer, *Polyhedral compactifications, I*, Adv. Geom. 23
(2023). DOI 10.1515/advgeom-2023-0018, arXiv 2002.12422.
- Describes horofunction compactifications of metric spaces, and of finite-dimensional vector spaces
  with asymmetric polyhedral norms, using ultrapowers.
- The strata are indexed by the dual faces of the unit ball.
- No "Part II" was found.

**A12.** L. Kramer, Y. Santos Rêgo, P. Schwer, *Similarities between Euclidean buildings and
Riemannian symmetric spaces of non-compact type*, in *Geometry at Infinity*, Springer (2026),
263–281. DOI 10.1007/978-3-032-29776-1_10.
- Probably a survey chapter.
- **Content not verified**: there is no arXiv version, and Crossref has no abstract.

### B. Nonpositive curvature: CAT(0), systolic, cubical

**B1.** T. Haettel, D. Kielak, P. Schwer, *The 6-strand braid group is CAT(0)*, Geom. Dedicata 182
(2016). DOI 10.1007/s10711-015-0138-9, arXiv 1304.5990.
- Shows, without a computer, that the diagonal link of the orthoscheme complex of the
  non-crossing partition lattice NC_n is CAT(1) for n ≤ 6. Hence the braid group B_n is CAT(0) for
  n ≤ 6 (Brady–McCammond had n ≤ 5).
- The method embeds the link in a type-A spherical building and kills short loops through
  "universal" vertices.
- Also proves that the orthoscheme complex of any bounded graded *complemented modular* lattice is
  CAT(0).

**B2.** P. Przytycki, P. Schwer, *Systolizing buildings*, Groups Geom. Dyn. 10 (2016).
DOI 10.4171/ggd/349, arXiv 1310.5525.
- Thm A: buildings of every triangle Coxeter type with finite exponents other than (2,4,4),
  (2,4,5), (2,5,5) admit a systolisation. So these Coxeter groups, and groups acting geometrically
  on such buildings, are systolic.
- Thm B: (2,4,4) is not systolic.
- Thm C: certain rank-4 Coxeter groups are systolic.
- The paper ends with Januszkiewicz's question (problem S5).

**B3.** A. Karrer, P. Schwer, K. Struyve, *The triangle groups (2,4,5) and (2,5,5) are not
systolic*, Graphs Combin. 36 (2020). DOI 10.1007/s00373-020-02209-1, arXiv 1812.08567.
- A fixed-point theorem for actions on systolic complexes.
- Together with B2, this completes the classification: a triangle Coxeter group with finite
  exponents is systolic if and only if it is not (2,4,4), (2,4,5) or (2,5,5).
- A. Wilks independently treated (2,4,5) in arXiv 1706.08019.

**B4.** P. Schwer, *Lecture notes on CAT(0) cube complexes*, arXiv 1910.06815 (2019), expanded into
the book *CAT(0) Cube Complexes: An Introduction*, Lecture Notes in Math., Springer (2023),
DOI 10.1007/978-3-031-43622-2.
- An elementary introduction: Gromov's link condition, hyperplanes, Sageev's construction,
  cubulating Coxeter groups, and the Tits alternative.
- Only the arXiv notes were read, not the book.

**B5.** A. Voigt, P. Schwer, N. von Rotberg, N. Knopf, *TriCCo v1.1.0 – a cubulation-based method
for computing connected components on triangular grids*, Geosci. Model Dev. 15 (2022).
DOI 10.5194/gmd-15-7489-2022, arXiv 2111.13761. There is also a discussion-paper version,
DOI 10.5194/gmd-2021-349.
- Applied work: maps the ICON climate-model triangular grid to a cubic grid, so that standard
  connected-component labelling applies.

### C. Coxeter-group combinatorics

**C1.** J. B. Lewis, J. McCammond, T. K. Petersen, P. Schwer, *Computing reflection length in an
affine Coxeter group*, Trans. AMS 371 (2019). DOI 10.1090/tran/7472, arXiv 1710.06920.
- Thm A: for an affine Coxeter group, ℓ_R(w) = 2·dim(w) − dim(p(w)) = 2d + e, where p is the
  projection to the spherical Weyl group.
- Thm B: every element has a translation–elliptic factorization realising this length.
- Gives a combinatorial formula for the affine symmetric group S̃_n.
- Computing the differential part is SUBSET-SUM-hard in type A.
- Studies "local" generating functions.

**C2.** M. Graeber, P. Schwer, *Shadows in Coxeter groups*, Ann. Comb. 24 (2020).
DOI 10.1007/s00026-019-00485-0, arXiv 1807.08605.
- The φ-shadow of x is the set of end-chambers of φ-positively folded galleries of reduced type x.
  For the trivial orientation the shadow is the Bruhat interval [1, x].
- Recursions for regular and partial shadows (Thms 6.1, 6.3) give polynomial-time algorithms.
- No explicit open problems: the "open questions" section is commented out in the source.

**C3.** Y. Santos Rêgo, P. Schwer, *The galaxy of Coxeter groups*, J. Algebra 656 (2024).
DOI 10.1016/j.jalgebra.2023.12.006, arXiv 2211.17038.
- The Coxeter galaxy is a simplicial complex. Its vertices are Coxeter systems up to diagram
  isomorphism, and its simplices are sets of systems with isomorphic groups.
- It is locally finite and infinite-dimensional, with finite simplicial components. The component
  of a rank-n vertex lies in layers ≤ 2n−1, and this bound is sharp.
- In rank ≤ 3 the isomorphism problem is decidable, and triangle groups are profinitely rigid
  within the class.
- Poses about 13 questions and conjectures.

**C4.** A. Reimann (née Michael), Y. Santos Rêgo, P. Schwer, O. Varghese, *Involutions in Coxeter
groups*, Algebr. Represent. Theory 28 (2025). DOI 10.1007/s10468-025-10332-x, arXiv 2404.03283.
- Thm 1.1: the number of conjugacy classes of involutions is cc₂(W_Γ) = Σ_k |π₀(Γ^k)|, summed over
  the "k-odd graphs" Γ^k on the rank-k spherical parabolics with central longest element.
- Bounds: cc₂ ≤ 2ⁿ−1 for finite W, and cc₂ ≤ 2ⁿ−2 for infinite W, attained, for rank ≥ 3, only by triangle groups
  Δ(2p,2q,2r) (the infinite dihedral group also reaches 2ⁿ−2).
- Explicit values for many families.

**C5.** J. Heller, P. Schwer, *Generalized non-crossing partitions and buildings*, Electron. J.
Combin. 25 (2018). DOI 10.37236/7200, arXiv 1706.00529.
- The order complex of NC(W) = [1,c]_T is a chamber subcomplex of a type-A_{n−1} spherical building.
- Supersolvability: NC(A_n) is supersolvable, and NC(B_n) only for n ≤ 3.
- Bounds on the radius of the Hurwitz graph.
- Caveat: their Hurwitz graph (Def. 5.1) has more edges than Adin–Roichman's outside type A. So
  their "disproof" of the Adin–Roichman B₃ radius conjecture may be about a different graph
  *(needs checking)*.

**C6.** E. Milićević, P. Schwer, A. Thomas, *Intervals in affine Bruhat order*, arXiv 2611.19137
(2026), preprint.
- Introduces an Iwahori order on the coweight lattice.
- Describes lower and upper Bruhat intervals via explicit "corners" built from the quantum Bruhat
  graph, and splits them into a core and a crust.
- Proves versions of the Castillo–de la Fuente–Libedinsky–Plaza "paper boat" conjectures
  (arXiv 2504.04489) for super-regular λ in all types.
- States Questions 1–5 and Conjectures 4.46 and 4.69 *(num?)*.

### D. Folded galleries and affine Deligne–Lusztig varieties

**D1.** E. Milićević, P. Schwer, A. Thomas, *Dimensions of affine Deligne–Lusztig varieties: a new
approach via labeled folded alcove walks and root operators*, Mem. AMS 261 (2019), no. 1260.
DOI 10.1090/memo/1260, arXiv 1504.07076.
- Nonemptiness and dimension of X_x(b) for pure translations b = t^μ, via Parkinson–Ram–C. Schwer
  alcove walks and Gaussent–Littelmann root operators.
- Sharpens GHKR Conj. 9.5.1 in the shrunken dominant chamber for pure translations.
- Applications to class polynomials and to reflection length; the reflection-length application
  is superseded by C1.
- States Questions 1 and 2 (problems P-D1, P-D2).

**D2.** P. Schwer, *Root operators, root groups and retractions*, J. Comb. Algebra 2 (2018).
DOI 10.4171/jca/2-3-1, arXiv 1509.03146.
- Expresses the Gaussent–Littelmann root operators on galleries through retractions of the building
  and through root groups at infinity.
- Only thickness is used.
- Suggests extending the results to masures (Kac–Moody buildings), which she has not carried out.

**D3.** E. Milićević, Y. Naqvi, P. Schwer, A. Thomas, *A gallery model for affine flag varieties via
chimney retractions*, Transform. Groups 29 (2024), 773–821 (online 2022). DOI 10.1007/s00031-022-09726-8,
arXiv 1912.09911.
- Defines chimney retractions r_{J,y}, interpolating between retractions from alcoves and from
  chambers at infinity.
- Gives a recursive formula for the shadows.
- Gives bijections between the points of double-coset intersections such as IxI ∩ (I_P)^y zI and
  chimney-positively folded labelled galleries.
- Poses the "shadows with multiplicities" problem.

**D4.** E. Milićević, P. Schwer, A. Thomas, *Affine Deligne–Lusztig varieties and folded galleries
governed by chimneys*, Ann. Inst. Fourier 73 (2023). DOI 10.5802/aif.3578, arXiv 2006.16288.
- Thm 1.1: nonemptiness and dimension of X_x(b) for *all* σ-conjugacy classes [b], characterised
  by chimney-positive galleries.
- Thm 1.2: explicit nonemptiness for x = t^λ w₀ in the shrunken dominant chamber when the parabolic
  P_ν has rank 0, 1 or full rank.

**D5.** E. Milićević, P. Schwer, A. Thomas, *Chimney retractions in affine buildings encode orbits in
affine flag varieties*, Innov. Incidence Geom. 20 (2023). DOI 10.2140/iig.2023.20.395,
arXiv 2207.12923.
- Labelled folded galleries for any thick, panel-regular affine building.
- The bijections of D3 and D4 hold for every group with an affine Tits system, hence over all local
  fields, including ℚ_p.

**D6.** P. Schwer, *Shadows in the wild – folded galleries and their applications*, Jahresber.
Dtsch. Math.-Ver. (2021). DOI 10.1365/s13291-021-00244-2, arXiv 2109.02293.
- A survey of orientations, folded galleries, shadows, Kostant convexity and ADLVs.
- §7.2 "What's next?" lists 9 open problems, reproduced in §2.D.

### E. Conjugation in Euclidean isometry groups

**E1.** E. Milićević, P. Schwer, A. Thomas, *The geometry of conjugation in Euclidean isometry
groups*, Enseign. Math. (2025). DOI 10.4171/lem/1100, arXiv 2407.08078.
- Setting: split subgroups H = T_H ⋊ H₀ of Isom(𝔼ⁿ).
- Conjugacy classes are described by the mod-set Mod_H(h) = (h − Id)L_H. Coconjugation sets are
  also described.
- Sketches, but does not implement, an algorithm for the conjugacy problem.

**E2.** E. Milićević, P. Schwer, A. Thomas, *The geometry of conjugation in affine Coxeter groups*,
Int. J. Algebra Comput. (2025). DOI 10.1142/s0218196725500109, arXiv 2407.08080.
- rank Mod(w) = dim Mov(w) = ℓ_R(w).
- Type-by-type Smith normal forms of Id − w on the coroot lattice, with filling criteria.
- The type-B_n proof is "left to the reader".

**E3.** Y. Santos Rêgo, P. Schwer, *Conjugator length of locally compact groups of Euclidean
isometries*, arXiv 2507.01268 (2025), preprint.
- For split locally compact H = T_H ⋊ H₀ ≤ Isom(𝔼ⁿ), the conjugator length function is zero if
  T_H and H₀ commute. Otherwise it is linear if the "essential part" of H₀ is discrete, and
  unbounded if it is not.
- So affine Coxeter groups have linear conjugator length.

### F. Expository, educational and other items (with DOI or arXiv id)

- P. Schwer, *The meaning of doing mathematics*, Mitt. DMV (2026), DOI 10.1515/dmvm-2026-0008,
  arXiv 2509.15998. An essay on AI and what mathematics is.
- P. Schwer, *How to read Mathematics? A study guide*, arXiv 2607.24136 (2026).
- T. Kahle, P. Schwer, *Pi ist genau 3*, Mitt. DMV (2021), DOI 10.1515/dmvm-2021-0011.
- G. Fourier, V. Mackscheidt, P. Schwer, *Aspekte der Mathematik*, Springer (2025),
  DOI 10.1007/978-3-662-70923-8. A textbook for beginning students.
- Oberwolfach Reports as co-organiser: *Geometric Structures in Group Theory*
  (DOI 10.4171/owr/2020/16), with Bridson, Druţu, Kramer and Rémy; *Nonpositively Curved
  Complexes* (DOI 10.4171/owr/2021/8), with Osajda and Przytycki.

Not her: the arXiv/Crossref hits for "Patrik Hitzelberger" (computer science, Luxembourg) and for
Christoph Schwer (alcove walks with Parkinson and Ram) are different people.

---

## 2. Open problems by theme, with state of the art

Every item has three parts:
- **Quote**: verbatim, or "paraphrase" where marked.
- **Where**: the location in the source.
- **State**: the state of the art as far as we found.

The assessment of each item is collected in the ranking table of §4.

### 2.A Buildings

**S1. Kostant convexity for a proper translation group.**
- Where: A5 §"Loose ends" and A4, `Conj_convexityGeneral`.
- Quote: "assume that $X$ is thick with respect to $\WT$. For any special vertex $x$ in $A$ we have
  that $\rho(r^{-1}(\sW.x)) =\dconv(\sW.x)\cap (x+T)$."
- State:
  - Known in the classical case (A2) and for Λ-trees.
  - None of the 11 OpenAlex citers of A5 claims the general case.
  - Related but different: Kostant convexity for split real Kac–Moody groups (Zellhofer–Köhl,
    DOI 10.4171/ggd/955).

**S2. Kostant convexity for alcoves.**
- Where: A4, "An open problem".
- Quote: "the set $\rho(r^{-1}(\sW.c))$ does not cover the convex hull of the orbit $\sW.c$ and has a
  structure that is hard to describe."
- State: this became her "shadows" programme (C2, D3, D5, D6). There are recursive descriptions,
  but no closed form in general; see D-Sh1.

**S3. (FC) for all generalised affine buildings.**
- Where: A4, Remark `Rem_FC`.
- State: **solved**, by the author herself in the thesis appendix.

**S4. Axioms of Λ-buildings.**
- Where: A8, Remark `Rem_history`.
- Quote: "Anne Parreau shows that in case of $\R$-buildings the conditions of Theorem [MainThmB] are
  also equivalent to (A1)--(A4) and (LA). It is not clear to us whether this may hold in the general
  setting. One might also ask whether for $\R$-buildings the weaker assumption (A4) and (aLA) might
  suffice."
- State: no resolution found among the 24 citers.
- Related: R. Appenzeller, *(In)dependence of the axioms of Λ-trees*, Anal. Geom. Metr. Spaces
  (2024), DOI 10.1515/agms-2023-0106, arXiv 2112.02704, settles the *tree* analogue, except for
  Λ with Λ = 2Λ that is not an ordered field. It asks:
  > "Question 1. Let $\Lambda$ be a non-trivial ordered abelian group. Is axiom (2) independent of
  > the axioms (1) and (3)?"
  - Its explicit open test case is Λ = ℤ[1/2]. Appenzeller's paper says part of this is already
    formalised in Lean, so check that development first.

**S-AFJ. Morphisms of Λ-buildings.**
- Where: R. Appenzeller, X. Flamm, V. Jaeck, *Morphisms of generalized affine buildings*,
  arXiv 2601.04130. This continues A7.
- Quote: "Can the symmetric building be seen as a functor from some category of semisimple algebraic
  groups to the category of affine buildings?"
- State: open; not finitary.

### 2.B Nonpositive curvature

**S5. Januszkiewicz's quotient construction.**
- Where: B2, §7, `quest:TJan`.
- Quote: "Is the fundamental group of $\mathcal Y'$ systolic?" The authors say it reduces to the
  developability of "locally 6-large orbi-complexes of groups".
- State: no resolution found among the 7 citers.

**S6. Systolicity of (2,4,5) and (2,5,5).**
- Where: B2, introduction.
- State: **solved** by B3.

**S7. Rank-4 Coxeter groups outside Theorem C of B2.**
- Where: B2, "Discussion of assumptions".
- Quote: "The complication in the problem comes from the exponents $2$, and that is why we study the
  simplest case, that is the case where there is at most one exponent $2$."
- State: systolicity with ≥ 2 exponents equal to 2, or with mixed finite and infinite rank-3
  special subgroups, is open. No resolution found.

**S8. Braid groups B_n are CAT(0) for all n.**
- Where: Brady–McCammond, *Braids, posets and orthoschemes*, AGT 10 (2010), arXiv 0909.4778,
  Conj. 8.4, cited in B1.
- Quote: "For every $n$, the orthoscheme complex of the noncrossing partition lattice $NC_n$ is
  $\cat(0)$ and as a consequence, the braid groups are $\cat(0)$ groups."
- State:
  - Known for n ≤ 5 (Brady–McCammond, n = 5 with a computer) and n ≤ 6 (B1).
  - n = 7: S. G. Jeong, *The seven-strand braid group is CAT(0)*, manuscripta math. 171 (2023),
    DOI 10.1007/s00229-022-01387-x, arXiv 2009.09350.
  - **n = 8 is the first open case.** None of the 15 OpenAlex citers of Jeong claims it.
  - Weaker nonpositive-curvature results hold for all n:
    - braid groups are Helly (Huang–Osajda, DOI 10.1007/s00222-021-01030-8);
    - the dual braid complex with the ℓ^∞ orthoscheme metric is injective (Haettel,
      arXiv 2109.07891).
  - The companion conjecture of Brady–McCammond (Conj. 6.10, modular lattices) was proved in the
    complemented case by B1 and in general by Chalopin–Chepoi–Hirai–Osajda
    (DOI 10.1090/memo/1309). This attribution is taken from Hirai, arXiv 1905.01449; CCHO was not
    read.

**S9. Which groups act on CAT(0) cube complexes?**
- Where: B4, "Open Problem".
- Quote: "whether all finitely generated Artin groups act cocompactly and by isometries on some
  CAT(0) cube complex".
- State:
  - As literally stated the question is trivial, because every group acts cocompactly on a point.
    The meaningful version asks for a proper action.
  - Haettel (arXiv 1509.08711, IMRN 2020) classifies the virtually cocompactly cubulated Artin
    groups of spherical, FC and 2-dimensional type. In particular B_n for n ≥ 4 is not.
  - This is a research programme, not a single problem.

**S10. Tits alternative for CAT(0) groups.**
- Where: B4.
- State: a standard open conjecture; not a weeks-scale target.

**R-B1. Soergel's question on F₂ × F₂.**
- Where: M. Soergel, *Systolic complexes and group presentations*, GGD (2023),
  DOI 10.4171/ggd/717, arXiv 2105.01345.
- Quote: "$F_2\times F_2$ is known to be systolic ... We do not know whether it is Cayley systolic."
- State: open.

**R-B2. Weakly modular thickenings of buildings.**
- Where: Haettel–Huang, arXiv 2211.03257, `conj:building_wm`.
- Quote: "Any building has an equivariant thickening which is a weakly modular graph."
- State: proved for many types, including Ã_n, B̃_n, C̃_n, D̃_n, G̃₂ and rank 3. Open for
  Ẽ₆, Ẽ₇, Ẽ₈ and F̃₄, among others.

### 2.C Coxeter groups

**C1-Q1. Reflection length in non-affine infinite Coxeter groups.**
- Where: C1, §5.1.
- Quote: "Is there a natural extension of Theorem [A] to other infinite Coxeter groups? ... any
  extension must necessarily have a different flavor."
- State: partial.
  - Lotz, arXiv 2303.09300 and 2406.05218.
  - Fournier-Facio–Lotz–Marquis, *Stable reflection length in Coxeter groups*, arXiv 2504.00229.
    The abstract claims a complete characterisation of the elements whose reflection length is
    unbounded on powers. (We have only confirmed the Coxeter-element case, Thm A, in terms of the
    Coxeter graph.)
  - Lotz (2406.05218) conjectures exact formulas for ℓ_R((s₁⋯s_n)^λ ⋯) in the groups W^n_k with
    all labels equal to k. Quote: "we conjecture that the upper bounds from Theorem [n=3] and
    Theorem [n≥4] are equal to the reflection length function itself".

**C1-Q2. Criterion for reduced reflection factorizations in affine groups.**
- Where: C1, §5.2.
- Quote: "the product $r_1 \cdots r_k$ of reflections in a spherical Coxeter group has reflection
  length $k$ if and only if the associated roots are linearly independent. Is there a similar
  criterion for affine Coxeter groups?"
- State: open. Related: P. Wegener, *The Hurwitz action in the affine symmetric group*,
  arXiv 2608.26808, classifies the Hurwitz orbits on reduced reflection factorizations in Ã_n
  (Thms B–D) and re-proves the LMPS length formula (Thm A), but gives no root-theoretic
  criterion of the kind asked for.

**C1-Q3. Local generating functions.**
- Where: C1 §3; McCammond–Petersen arXiv 1009.4918.
- The question: properties of f_λ(x) = Σ_{w∈W₀} x^{ℓ_R(t_λ w)}.
- State: no follow-up found.

**C3. Galaxy questions.**
- Where: C3; numbering *(num?)*, consistent with Fioravanti's citation of "Conjecture 5.13 in
  [SRS]".
- The questions:
  - Q3.10, the isomorphism problem: "is there an algorithm that decides whether the corresponding
    vertices of the Coxeter galaxy are in a same connected component?"
  - Q3.11, Q3.12: list all vertices of a component, or compute a minimal spine.
  - Q4.16, Q4.20, Q4.21: diameter and growth.
  - Q5.11: reachability.
  - Conj. 5.13: the angle-compatible twist conjecture.
  - Whether the vertical core is a deformation retract.
- State:
  - **Conj. 5.13 and the isomorphism problem** are claimed by E. Fioravanti, *The Twist Conjecture
    and the Isomorphism Problem for Coxeter groups*, arXiv 2608.28348 (2026 preprint), which cites
    the galaxy paper.
  - The surveying agent's inference (*unverified*) is that Q3.11 and Q5.11 follow.
  - Growth (Q4.20, Q4.21), spines and the retraction question remain open.

**C4-b. Sharp bound on involution classes.**
- Where: C4, "Open problems", item b.
- Quote: "the bound $\cc(W_\Gamma) \leq 2^n - 2$ is not optimal if $|V(\Gamma)| \geq 4$ and
  $W_\Gamma$ is infinite. ... one can construct reducible examples in rank four with
  $\cc(W_\Gamma)=13=2^4-3$ ... Does there exist a function $f: \N_{\geq 4} \to \N$ such that
  $\cc(W) \leq f(n)$ for all infinite irreducible Coxeter groups $W$ of rank $n \geq 4$ and
  $f(n) = \cc(W_0)$ for some infinite irreducible Coxeter group $W_0$ of rank at least four?"
- Literally the question is trivial, since the finite set of values has a maximum. The content is
  the sharp value **f(n) = max cc₂** over infinite irreducible rank-n groups.
- State: open. The 2 OpenAlex citers (arXiv 2505.08701 and 2612.43821) do not address it, judging
  from their abstracts.
- Progress here:
  - f(4) = 12, proved in Lean with C4's Thm 1.1 as a hypothesis (and Coxeter's classification to
    call the extremal groups infinite); attained by C̃₃ and by the all-even paths;
  - f(5) = 23: the lower bound is proved in Lean, the upper bound is computed;
  - the tribonacci pattern of all-even paths fails from rank 6 on.
  - See Plan 3, which also records errata in the published C̃ₙ formula (n ≥ 4) and the Ẽ₈ value of C4.

**C4-c. Classes of elements of order m.**
- Where: C4, item c.
- Quote: "Is it possible to define a similar family of graphs which allows to compute the number of
  conjugacy classes of elements of a given order $m$ by examining the combinatorial structure of
  the defining Coxeter diagram?"
- State: open.

**C4-d. k-odd graphs under moves.**
- Where: C4, item d.
- Quote: "how do the $k$-odd graphs of a Coxeter diagram $\Gamma$ change under known `moves' that
  do not alter the isomorphism type of the underlying Coxeter group?"
- State: open.

**C5-i. Supersolvability of NC(W) for exceptional W.**
- Where: implicit in C5 (not stated there).
- The question: which of NC(H₃), NC(F₄), NC(H₄), NC(E₆), … are supersolvable?
- State: no reference found *(possibly known)*.

**C6-Q1, Q2. Distinct corners.**
- Where: C6, §4.
- Quote: "For which $\lambda' \in Q^\vee$ are the lower corners with respect to $\lambda'$ pairwise
  distinct?" Question 2 is the same for upper corners.
- State: sufficient conditions are in the paper, and their converses fail (Ã₂ examples). Brand new;
  no follow-up.

**C6-Conj 4.46, 4.69. Covers along quantum Bruhat graph paths.**
- Where: C6 *(num?)*.
- The conjecture: for every shortest path u = u₀ → ⋯ → u_k = u′ in the quantum Bruhat graph, the
  elements x′_{u_j} = t^{λ′_{u_j}} u_j form a chain of *Bruhat covers*, and the corners form a
  chain of Iwahori covers or equalities. 4.69 is the upper/gate analogue.
- State: proved in C6 for "lower QBG-regular" λ′; open otherwise.

**C6-Q3. Lattice points of pseudo-Weyl polytopes.**
- Where: C6, §5.
- Quote: "What is $\left|\poly_{\lambda} \cap \;(0_\omega + R^\vee)\right|$?"
- State: classical for antidominant λ, where it counts the weights of a representation. Open for
  general pseudo-Weyl polytopes.

**C6-CFLP. Paper-boat conjectures.**
- Where: CFLP arXiv 2504.04489, Conj. 2.12, 2.13, restated in C6 §5.
- State:
  - Proved in type Ã_n by CFLP.
  - Proved for super-regular λ in all types by C6.
  - Open near the walls outside type Ã.

**R-C1. Lewis's Hurwitz conjecture.**
- Where: Douvropoulos–Lewis, Electron. J. Combin., DOI 10.37236/11787, arXiv 2209.00774, Conj. 1;
  quoted from P. Wegener, *Hurwitz equivalence of reflection factorizations in types B and D*,
  arXiv 2609.27060.
- Quote: "Let $W$ be a finite Coxeter group and $g \in W$ an arbitrary element. Then two reflection
  factorizations of $g$ belong to the same Hurwitz orbit if and only if they generate the same
  subgroup $H$ of $W$ and have the same multiset of $H$-conjugacy classes."
- State: **proved for all finite Coxeter groups with components of types A, B, D** (Wegener
  2609.27060). Douvropoulos–Lewis did the parabolic quasi-Coxeter case, and Berger the dihedral
  case.
- **Reduction.** Wegener defines "property (F)": two *full* reflection factorizations of the same
  element with the same class-count vector are Hurwitz equivalent. His Theorem 2.5 reduces (F)
  to class counts m_C ≤ b_C + n. His table of sufficient maximum lengths:

  | type | H₃ | H₄ | F₄ | E₆ | E₇ | E₈ |
  |---|---|---|---|---|---|---|
  | max length | 6 | 8 | 12 | 12 | 14 | 16 |

  So the conjecture is **open exactly for H₃, H₄, F₄, E₆, E₇, E₈**, each reduced to a finite check.
- Status in this repository: H₃, F₄, H₄ and E₆ are proved (`CoxeterMatrix.H₃.lewisConjecture`,
  `blueprint/schwer-lewis-h3.md`; `CoxeterMatrix.F₄.lewisConjecture`,
  `blueprint/schwer-lewis-f4.md`; `CoxeterMatrix.H₄.lewisConjecture`,
  `blueprint/schwer-lewis-h4.md`; `CoxeterMatrix.E₆.lewisConjecture`,
  `blueprint/schwer-lewis-e6.md`). E₇ and E₈ remain open.
- Context: this conjecture is Lewis's. It is adjacent to Schwer's work (Heller–Schwer, C5, and the Hurwitz action), but it is not her own question.

**R-C2. Adin–Roichman conjectures.**
- Where: Adin–Roichman, JCTA 125 (2014), DOI 10.1016/j.jcta.2014.02.002, arXiv 1201.4669, §11.
- Quote: "Conj 11.1: The diameter of $G_T(n)$ is ${n-1\choose 2}+ O(n)$". Their computations
  suggest ⌊(n−1)²/2⌋ − 1. Conj. 11.4: "The radius of $H(B_n)$ is ${n\choose 2}+1$".
- State: no resolution found. See the caveat under C5.

**R-C3. Hurwitz orbits in affine types beyond Ã.**
- Where: Wegener 2608.26808, introduction.
- Quote: "For affine Coxeter groups both questions remain open in the general."
- State: open for the affine types other than Ã_n.

**R-C4. Gobet's conjectures.**
- Where: T. Gobet, arXiv 2609.37867, Conj. 6.3, 6.5, 6.6 on parabolic closures in [1,c]_T for
  arbitrary Coxeter groups.
- State:
  - Q6.1 and Q6.2 are answered by Wegener, arXiv 2610.19755.
  - The conjectures are open.

**Solved problems** listed for completeness:
- McCammond–Petersen's "no upper bound" conjecture (Duszenko, arXiv 1106.0619).
- Lewis–Reiner Q6.3 (Wegener–Yahiatene, arXiv 1901.05781).

### 2.D Folded galleries and ADLVs

**P-D1. Root operators on DL-galleries.**
- Where: D1, Question 1, §7.3, `Q:RootOps`.
- Quote: "(a) Can $\gamma$ be obtained from $\gamma_x$ by applying a finite sequence of root
  operators, for roots which are simple and positive with respect to $\phipartial$? (b) If the
  answer to (a) is yes, must every root which is simple and positive with respect to $\phipartial$
  appear at least once in this sequence of root operators?"
- State: open. D4 §1.3 repeats it, and no citer addresses it.

**P-D2. Which orientations carry DL-galleries.**
- Where: D1, Question 2, §8.5, `Q:Orientation`.
- Quote: "If $X_x(b) \neq \emptyset$, for which $u \in \sW$ does there exist a DL-gallery
  $\gamma_u:\fa \rightsquigarrow b^u \fa$ for $X_x(b)$ which is positively folded with respect to
  the orientation $\phipartialwou$?"
- State: open. Reimann (arXiv 2410.12578) describes positive folding patterns via Bruhat moment
  graphs.

**P-D3. A gallery proof of nonemptiness and dimension in general.**
- Where: D4 §1.3, D6 §7.2 item 7.
- Quote: "Complete the proof of nonemptiness and the dimension count of ADLV in terms of folded
  galleries."
- State: the results themselves are largely known by algebraic methods (He, arXiv 2001.03325;
  Schremmer, arXiv 2306.05933 and 2306.06873). The gallery-theoretic proof is open.

**P-D4. Shadows with multiplicities.**
- Where: D3, `rem:multiplicities`.
- Quote: "whether one can calculate a ``shadow with multiplicities"".
- State: open.

**D-Sh. The "What's next?" list of D6 §7.2.** Items 1–6 are:
1. "Provide closed formulas for alcove and Weyl chamber shadows in (affine) Coxeter groups."
2. Shadows for other braid-invariant orientations.
3. Shadows in hyperbolic Coxeter groups.
4. Alcove-based retractions as images of balls.
5. "shadows should also be determined by the shadows in rank two".
6. Order relations versus shadows.

State: partial. M. Masters, arXiv 2607.21054, gives explicit Ã₂ formulas for the trivial
orientation; see also C6. Items 7–9 are conceptual (ADLVs, MV cycles, Braverman–Gaitsgory).

**P-D5. Root operators in masures.**
- Where: D2, introduction.
- Quote: "the results in this paper should also hold for mazures ... I have not carried out the
  generalization at this point".
- State: not found done.

**R-D1. GHKR Conj. 9.5.1(b).** The non-basic dimension formula.
- State: partial results in D1 (pure translations), He 2001.03325 and Schremmer (superregular).
  Open in general.

**R-D2. Dimension of X_w(b) in the critical strips.**
- Where: X. He, ICM 2018, arXiv 1807.02158.
- Quote: "A major open problem is to understand the dimension of $X_w(b)$ for $[b]$ basic, when $w$
  is in the critical stripes ... So far, no conjectural dimension formula has been formulated."
- State: open.

**R-D3. Lim's conjecture.**
- Where: arXiv 2302.04976, `mainconj`.
- The conjecture: an explicit nonemptiness criterion for basic b without the shrunken hypothesis.
- State: Lim proves "⇐" in general and "⇒" "for all but finitely many $x$". Whether the finitely
  many exceptions have been settled is not known to us.

**R-D4. Schremmer's conjecture for shrunken x.**
- Where: arXiv 2306.06873, §7, `conj:shrunkenX`.
- The conjecture: double-Bruhat-graph predictions of nonemptiness and dimension for all [b].
- Schremmer: "It is unclear how to show the conjecture e.g. for the particular element
  $x = w_0\varepsilon^{-2\rho^\vee}$".

### 2.E Conjugation

**P-E1. Type-B Smith normal forms.**
- Where: E2.
- Quote: "leave the general proof of our results in type $B_n$ to the reader".
- This is not a stated open problem, but a published theorem whose proof is not written out.
- The ADLV-surveying agent checked it numerically for B₂ through B₇ with an independent Python
  Smith-normal-form routine and found no mismatches. That check is unreviewed, and the script is
  not in this repository.

**P-E2. Beyond affine Coxeter groups.**
- Where: E1, remark after `thm:ConjClass`.
- Quote: "We do not know if [(1)–(3)] hold for split crystallographic groups which are not contained
  in affine Coxeter groups".
- *Unchecked remark:* when the translation lattice L_H has full rank, property (1) looks
  elementary, since (h₀ − Id)L_H spans Mov(h₀). If so, (2) and (3) follow by saturation arguments.
  This needs checking against the paper's definitions before it is claimed anywhere.

**P-E3. Components of conjugacy classes.**
- Where: E1, after `lem:componentsInequality`.
- Quote: "It would be interesting to see whether one can characterize those elements for which
  equality holds."

**P-E4. Implementing the conjugacy algorithm.**
- Where: E1 §"Algorithmic solution".
- Quote: "We have not implemented this algorithm, nor do we know its complexity".
- The paper also asks for a comparison with Krammer's linear-time algorithm.

---

## 3. What the pinned Mathlib and `MathlibStaging` provide

`MathlibStaging` contains nothing relevant: it is algebraic geometry only. Mathlib paths are
relative to `Mathlib/`.

| topic | status | declarations (file) |
|---|---|---|
| Coxeter matrices, groups, systems | **mathlib** | `CoxeterMatrix`, `CoxeterMatrix.Group` (a `PresentedGroup`), `CoxeterSystem`, `IsCoxeterGroup`, `CoxeterSystem.lift`, `wordProd`, `alternatingWord`, `braidWord` (`GroupTheory/Coxeter/Basic.lean`) |
| finite Coxeter types | **mathlib** (matrices only) | `CoxeterMatrix.A`, `B`, `D`, `I`, `E₆`, `E₇`, `E₈`, `F₄`, `G₂`, `H₃`, `H₄` (`GroupTheory/Coxeter/Matrix.lean`) |
| length, reduced words, descents | **mathlib** | `CoxeterSystem.length` (noncomputable), `IsReduced`, `IsLeftDescent`, `lengthParity` (`GroupTheory/Coxeter/Length.lean`) |
| reflections, inversion sequences | **mathlib** | `CoxeterSystem.IsReflection`, `leftInvSeq`, `rightInvSeq`, `IsReduced.nodup_rightInvSeq` (`GroupTheory/Coxeter/Inversion.lean`) |
| reflection length, exchange/deletion, Matsumoto, Bruhat order, parabolics, longest element | **missing** | Matsumoto and the geometric representation are TODOs in `Basic.lean` |
| word metric for a generating family | **mathlib** | `Group.Generators.wordLength`, `Group.Generators.IsGeodesic` (`Geometry/Group/WordMetric.lean`); usable with T as the family |
| root pairings, bases, Weyl group, Cartan/Dynkin classification | **mathlib** | `RootPairing`, `RootPairing.Base`, `RootPairing.weylGroup`, `Matrix.IsFiniteCartan.hasDynkinType` (`LinearAlgebra/RootSystem/*`) |
| link from `weylGroup` to `CoxeterSystem`; affine Weyl groups; alcoves | **missing** | — |
| braid/Artin groups, Hurwitz action, Coxeter elements, non-crossing partitions | **missing** | only `catalan` and `DyckWord` exist (`Combinatorics/Enumerative/`) |
| permutations | **mathlib** | `Equiv.Perm.cycleType`, `Equiv.Perm.IsSwap`, `Equiv.Perm.mclosure_isSwap`, `Equiv.Perm.swapFactors` |
| simplicial complexes | **mathlib**, thin | `AbstractSimplicialComplex` (`AlgebraicTopology/SimplicialComplex/Basic.lean`), `Geometry.SimplicialComplex` (embedded) |
| buildings, chamber systems, BN-pairs; CAT(0)/geodesic spaces; cube and systolic complexes; δ-hyperbolicity | **missing** | only `Metric.gromovProduct` |
| Euclidean isometries, reflections | **mathlib** | `AffineIsometryEquiv`, `EuclideanGeometry.reflection`, `Matrix.orthogonalGroup` |

**Computation.** `decide` evaluates Coxeter matrix entries and concrete `Equiv.Perm (Fin n)` facts.
For example, `((swap 0 1 * swap 1 2 * swap 2 3).cycleType) = {4}` and the count of 20 4-cycles in
`Perm (Fin 4)` are both accepted. In the abstract group `(CoxeterMatrix.A 2).Group`, `DecidableEq`
cannot be synthesised and `length` does not reduce.

**Consequence for all plans below.** Computation must happen in a *concrete faithful model*
(permutations or matrices over ℚ or a number field), with the Coxeter structure either proved for
that model or simply not needed. Mathlib's abstract Coxeter API is good for *statements*, not for
*computation*.

---

## 4. Ranking

Columns:
- **Int**: mathematical interest (1–5).
- **Prog**: plausibility of real progress by a strong agent in weeks (1–5).
- **Lean**: feasibility of a Lean-checked result with current Mathlib (1–5).

| # | problem (§) | Int | Prog | Lean | why |
|---|---|---|---|---|---|
| 1 | **Lewis's Hurwitz conjecture for H₃, then F₄/H₄** (R-C1) | 4 | 5 (H₃), 3 (F₄, H₄) | 5 | Reduced to an explicit finite check (Wegener). H₃ has order 120 with 15 reflections. Completes a named conjecture in a non-crystallographic type. |
| 2 | **B₈ is CAT(0)** via the Haettel–Kielak–Schwer/Jeong chain criterion (S8) | 5 | 3 | 4 (combinatorial core), 1 (geometric implication) | A famous problem in Schwer's own line. The criterion is a finite search over chains in NC₈ (1430 elements), but it is only sufficient, so the method may fail. |
| 3 | **Sharp maximum of cc₂ for infinite irreducible Coxeter groups of rank 4, 5** (C4-b) | 3 | 5 | 4 | Her own question. The formula of Thm 1.1 reduces it to finite graph combinatorics. **Done for rank 4 in Lean (f(4) = 12), computed for rank 5 (f(5) = 23); see Plan 3.** |
| 4 | Corner Conjectures 4.46/4.69 and Questions 1–2 of C6, in Ã₂, C̃₂, G̃₂ | 4 | 4 | 3 | Brand new and explicit (quantum Bruhat graph plus Bruhat covers). Needs an affine Weyl group model and Bruhat order in Lean. |
| 5 | Lim's conjecture in rank 2 (R-D3) | 3 | 4 | 2 | Finitely many exceptions, but the ADLV nonemptiness oracle is not formalisable soon. |
| 6 | Adin–Roichman diameter (n = 8) and B_n radius (n = 7) (R-C2), plus the C5 discrepancy | 3 | 4 | 2 | 262 144 vertices for n = 8. BFS is easy, but a Lean certificate of a diameter is heavy. |
| 7 | Lotz's exact reflection length of Coxeter-element powers in W^n_k (C1-Q1) | 3 | 3 | 3 | Upper bounds are certifiable in a matrix model. Lower bounds need exhaustive search. |
| 8 | Type-B Smith normal forms of E2 (P-E1) and the crystallographic question (P-E2) | 2 | 5 | 4 | Closes a gap. Mathlib has the module-level Smith normal form but no computable matrix SNF. |
| 9 | MST1 Questions 1–2 in rank 2 (P-D1, P-D2) | 3 | 4 | 2 | Finite per instance, but root operators, orientations and alcove galleries all have to be built first. |
| 10 | Λ-tree axiom independence for Λ = ℤ[1/2] (S4, Appenzeller Q1) | 2 | 3 | 5 | Elementary, and a counterexample would be fully formalisable. Success is uncertain. |
| 11 | Hurwitz orbits in C̃₂, G̃₂ (R-C3) | 3 | 4 | 3 | Extends Wegener's Ã_n classification. |
| 12 | Supersolvability of NC(H₃), NC(F₄), NC(H₄) (C5-i) | 2 | 5 | 5 | Tiny finite checks, but may already be known and is of modest interest. |
| 13 | Closed formulas for shadows in C̃₂, G̃₂ (D-Sh item 1) | 3 | 3 | 3 | Masters has Ã₂ for the trivial orientation. |
| 14 | Systolicity of rank-4 Coxeter groups with ≥ 2 exponents 2 (S7) | 3 | 2 | 2 | Positive answers are finitary local checks; negative answers need theory. |

Not ranked, because they are solved or not weeks-scale:
- The galaxy isomorphism problem (Fioravanti's preprint).
- S3 and S6 (solved).
- S9 and S10 (research programmes).
- GHKR 9.5.1(b) and R-D2 in general.
- S1 and S5 (need theory that is far from Mathlib).

---

## 5. Attack plans for the top three

### Plan 1. Lewis's conjecture for H₃ (and then F₄, H₄)

**Target theorem.** In the Coxeter group W(H₃) (order 120), any two reflection factorizations of
the same element g that generate the same subgroup H and have the same multiset of H-conjugacy
classes are Hurwitz equivalent.

**Why this is enough for the full conjecture in type H₃.**
- Wegener's remark: the conjecture holds for W if and only if every reflection subgroup of W has
  property (F).
- The reflection subgroups of H₃ are products of the types A₁, A₂, I₂(5) and H₃.
- Type A is covered by Douvropoulos–Lewis, the dihedral case by Berger, and products by Wegener's
  sorting argument. So only (F) for H₃ itself is new.

**Publishable result.**
- "Lewis's conjecture holds for H₃", with a Lean-checked proof.
- Stretch goals: F₄ (length ≤ 12, two reflection classes) and H₄ (length ≤ 8).
- Together with Wegener (types A, B, D) this would leave only E₆, E₇, E₈; E₆ is now also done
  (`blueprint/schwer-lewis-e6.md`).

| node | content | status | size |
|---|---|---|---|
| H0 | Concrete model of W(H₃) as a subgroup of `Equiv.Perm (Fin 12)`, acting faithfully on the 12 vertices of the icosahedron (or of `Perm (Fin 30)`, acting on the 30 roots), generated by 3 simple reflections. Give the 120 elements as an explicit list and check that it is closed under multiplication by the generators (and contains 1), so it is the whole subgroup, of order 120; fix the 15 reflections as an explicit `Finset`. | staging: `CoxeterMatrix.H₃.elem`, `H₃.exists_elem_eq` | 150 |
| H1 | Hurwitz action: `σᵢ⁻¹ • (t₁,…,t_m) = (…, tᵢ t_{i+1} tᵢ⁻¹, tᵢ, …)` (Wegener's convention, so certificates line up with the source; σᵢ is the inverse move) on `List G`, the equivalence relation it generates, and invariance of product, generated subgroup and class multiset. Generic group theory. | staging: `Hurwitz.HurwitzEquiv` | 250 |
| H2 | Property (F) for lengths ≤ 6 in H₃. Statement: for every m ≤ 6 and all full factorizations t, t′ ∈ T^m with equal product and class count, t ∼ t′. H₃ has 1 reflection class, so "same class count" means "same length". Proof by certificate: for each orbit, a canonical representative and an explicit braid word for every tuple, checked by `decide +kernel`. | staging: `Hurwitz.Certificate` (kernel-checked, `decide +kernel`) | 200 (+ generated data) |
| H3 | Wegener's reduction (Theorem 2.5) for H₃: (F) up to length b_C + n = 6 implies (F) in every length. The proof is elementary induction plus Hurwitz moves, but uses Lemma `GenPrefix`, whose input is Lewis–Reiner Cor. 1.4 (arXiv 1603.05969). For H₃ that input is itself a finite statement. Either prove it by the same certificate method, or take it as a hypothesis and say so. | staging: `Hurwitz.equiv_of_forall_count_le` | 400 |
| H4 | The conjecture for all reflection subgroups of H₃: type A via Douvropoulos–Lewis or Kluitmann, the dihedral case via Berger, products via sorting. For a self-contained Lean proof, run the certificate method of H2 directly on the subgroups, which are tiny. | staging: `CoxeterMatrix.H₃.lewisConjecture` | 200 |
| H5 | Assembly: the statement of R-C1 for W(H₃), as a theorem about the concrete model. Optional: relate it to `CoxeterSystem (CoxeterMatrix.H₃)` by proving the model is a Coxeter system. That needs the Coxeter presentation of a concrete group; a Todd–Coxeter certificate would be a large side project. | partly | 100 (+300 optional) |

**Computer search.**
- Enumerate the 15^m tuples (m ≤ 6, about 1.1·10⁷) and compute the Hurwitz orbits by union-find
  over the generators σᵢ. Compare the orbits with the invariants (product, generated subgroup,
  length).
- Output either a counterexample (which would disprove the conjecture) or a compact certificate
  (spanning trees of orbits).
- For Lean, do not store all tuples. Use a normal-form argument: reduce each tuple to a canonical
  form by a deterministic strategy, then check in Lean that the strategy terminates in a canonical
  form determined by the invariants. This is the design decision to settle first.
- F₄ (24 reflections, length ≤ 12) and H₄ (60 reflections, length ≤ 8) are too big for naive
  enumeration. Use Wegener's normal form (a generating prefix of length n, then ≤ n further
  factors, then pairs (r, r)) to restrict to lengths ≤ 2n, and work up to simultaneous
  conjugation.

**First lemmas to formalise.** Hurwitz moves preserve the product, the generated subgroup and the
class multiset, and adjacent commuting factors can be swapped. The pair-moving lemma is
`(a, r, r) ∼ (a, h⁻¹rh, h⁻¹rh)` for h in the subgroup generated by a.

**Risks.**
- Wegener's reduction is an unrefereed 2026 preprint. H3 removes this dependency.
- Someone may settle H₃ by computer independently. Check the literature again before writing up.

### Plan 2. The 8-strand braid group is CAT(0)

**Target.**
- Jeong's Thm `thm12` (arXiv 2009.09350): if the link is not CAT(1) for n but is CAT(1) for all
  m < n, then some chain F in NCP_n such that both F and its dual F* satisfy conditions I–IV.
- Since n ≤ 7 is known, it suffices to show: **no chain F in NCP₈ such that F and F* satisfy
  I–IV.** This is a finite statement about the lattice of non-crossing partitions of
  {1,…,8}, which has Cat(8) = 1430 elements.

**Publishable result.** "The 8-strand braid group is CAT(0)". It would be a good paper even if
computer-assisted, with a Lean certificate of the combinatorial core.

| node | content | status | size |
|---|---|---|---|
| J0 | Non-crossing partitions of `Fin n` as a computable `Finset (Finset (Finset (Fin n)))` or as a bit encoding; refinement order, rank, the Kreweras complement (duality F ↦ F*), and the dihedral symmetry group U_n. Check the count `catalan 8 = 1430` against Mathlib's `catalan`. | missing | 300 |
| J1 | Conditions I–IV of Jeong §2.7, transcribed as decidable predicates on chains. Condition IV: there is a maximal chain C with F′ᵢ ∩ C′ᵢ = ∅ for all i. This needs the auxiliary sets F′ᵢ and C′ᵢ of §2.7. | missing | 300 |
| J2 | Regression test: reproduce Jeong's n = 7 theorem by computation. Jeong's enumeration is "by inspection", so a machine check of n = 7 is already a small result and validates J1. | missing | 50 + data |
| J3 | The main search for n = 8: enumerate chains up to U₈ symmetry and duality, prune with I–III, and decide IV. For Lean, a certificate that lists the surviving chains after I–III with a witness refuting IV for each. Jeong refutes IV through his Lemma 3 and Cor. 4 obstructions, which can be checked one at a time. | missing | 200 + data |
| J4 | The geometric implication: chain criterion ⇒ diagonal link CAT(1) ⇒ B_n CAT(0). This uses the Gromov/Bowditch/Charney–Davis criterion, Brady–McCammond Prop. 8.3 and the HKS lemmas. It is **not formalisable with current Mathlib**: there are no CAT(κ) spaces or piecewise-spherical complexes. Cite it. | missing (out of scope) | — |

**Computer search.** A C or Python enumerator for NCP₈ chains, cross-checked against J2.

**Risk.** If chains survive I–IV for n = 8, the criterion alone does not decide the question. One
would then need the finer geometric analysis of HKS, or a direct search for short local geodesics
in the diagonal link in the style of Elder–McCammond. That search is also finite but needs exact
spherical trigonometry. A surviving chain is a useful negative result for the method.

**Honest Lean scope.** Only J0–J3, the combinatorial statement, would be machine-checked. The
write-up must say that the CAT(0) conclusion relies on the cited, unformalised geometric reduction.

### Plan 3. The sharp number of involution classes in rank 4 and 5

**Status (2027-01-01).**
- f(4) = 12 is proved in Lean. The external inputs are C4's Thm 1.1 (node I4), which enters as an
  explicit hypothesis, and Coxeter's classification, which identifies the table-based sphericity
  with finiteness of W.
- For f(5) = 23, the lower bound is proved in Lean: an all-even 5-path has cc2Formula = 23. The
  matching upper bound is computed in Python but not certified.

**Target.**
- Determine f(n) = max cc₂(W) over infinite irreducible Coxeter groups of rank n, for n = 4 and 5,
  and classify the extremal diagrams.
- Here cc₂(W) = Σ_k |π₀(Γ^k)| (C4, Thm 1.1).
- The known bounds are cc₂ ≤ 2ⁿ − 2, with equality impossible for n ≥ 4. C4 also gives a
  reducible rank-4 example with 13.

**Results.**
- **Rank 4: f(4) = 12** (proved in Lean).
  - Every irreducible Coxeter group of rank 4 has cc₂ ≤ 12, spherical ones included.
  - Equality holds exactly for C̃₃ (path with labels 4–3–4; terms 3 + 5 + 4) and for the paths on
    4 vertices whose three labels are all even and finite (terms 4 + 6 + 2).
  - Over the representative labels these are 7 orbits, with 10 normal forms in Lean.
  - The largest value for *reducible* infinite groups of rank 4 is 13 (e.g. A₁ ⊔ C̃₂), matching
    C4's example.
- **Rank 5: f(5) = 23** (upper bound computed; the lower bound, attained by the path with labels
  4–4–4–4, is proved in Lean as `CoxeterMatrix.evenPath_five_spec`). It is attained by 13 orbits:
  - the 10 orbits of all-even paths on 5 vertices, with terms 5 + 10 + 7 + 1;
  - the tree obtained from C̃₃ (4–3–4) by attaching a leaf with a 4-edge at an inner vertex of the
    path;
  - the diagrams with a 4 : 4 : 4 or 4 : 4 : 6 triangle, attached through a 3-edge and a 4-edge;
    see `scripts/schwer/output/rank5.md`.
  - These last three diagrams have terms 4 + 9 + 9 + 1.
- **Closed form?**
  - All-even paths give cc2Formula = T(n) − 1, where T(n) is the tribonacci count of subsets of
    {1, …, n} with no three consecutive elements: 6, 12, 23, 43, 80, …
  - This matches f(3), f(4), f(5), but fails from n = 6 on. A heuristic (non-exhaustive) search
    finds 45 > 43 in rank 6 (C̃₄ with a 4-leaf at the middle vertex) and 85 > 80 in rank 7.
  - So f(n) ≥ T(n) − 1 for all n, strictly for n = 6, 7. We have no conjecture for the exact
    value.
- **Errata in C4 (Algebr. Represent. Theory 28, 2025).**
  - The published version has no affine tables; Theorem 5.3 gives closed formulas. Computed with C4's
    definitions, cc2Formula for C̃ₙ, n = 4, …, 9, is 21, 33, 49, 69, 94, 124, whereas the formula of
    Theorem 5.3 gives 20, 30, 42, 56, 72, 90 (`scripts/schwer/search.py affine`).
  - For Ẽ₈ the published value is 14 and the computed one is 15. It is the Γ⁷ term that differs: Γ⁷
    contains both E₇ and D₆ × A₁, which are not conjugate.
  - The arXiv v1 tables list C̃₃ = 11 and B̃₄ = 14, contradicting the paper's own formulas (12 and 16);
    this is fixed in the journal version. The v1 tables are also wrong for B̃₅ and beyond, C̃₅ and
    beyond, and D̃₆.
  - These values were confirmed three ways: C4's definitions, Richardson–Deodhar classification of
    W-classes of J with w_J = −1, and brute force in Q^∨ ⋊ W₀ (C̃₃, B̃₄, C̃₄, C̃₅, B̃₅). C̃₃ = 12 is the
    rank-4 extremal example.

**Reduction to a finite problem (checked, and proved in Lean for `cc2Formula`).**
- Γ^k depends on the diagram only through three things:
  - which subsets J are spherical;
  - whether each spherical W_J has central longest element (types A₁, B_m, D_{2m}, E₇, E₈, F₄,
    H₃, H₄, I₂(even));
  - odd-adjacency, which is determined by the odd labels.
- Let ρ fix 2, 3, 4, 5, ∞ and send even m ≥ 6 to 6 and odd m ≥ 7 to 7. Then ρ preserves:
  - the Coxeter graph;
  - the parity and finiteness of every label;
  - for every connected subdiagram, whether it is spherical and whether it is central. This holds
    because connected spherical diagrams of rank ≥ 3 have labels ≤ 5, and in rank 2 only
    finiteness and parity matter.
- So the representative labels {2, 3, 4, 5, 6, 7, ∞} suffice. The "large even" label of the
  earlier plan is not needed, since 6 and 8 behave identically.
- In Lean: `CoxeterMatrix.cc2Formula_reduce`, `isIrreducible_reduce_iff`, `isSpherical_reduce_iff`.

| node | content | status | where |
|---|---|---|---|
| I0 | Coxeter diagrams as mathlib `CoxeterMatrix`, with label 0 = ∞. Spherical and central types are defined by the table (Coxeter's classification, using mathlib's `A`, `B`, `D`, `E₆`–`E₈`, `F₄`, `H₃`, `H₄`). In rank 4 there are computable label lists (`Rank4.ofList`) and decision procedures for central subsets of size ≤ 3. The table was cross-checked in Python against positive definiteness of the cosine matrix for all diagrams of rank ≤ 4 over the representative labels and all of rank 5 over {2, 3, 4, 5}, with no mismatch. The Gram cross-check is **not** in Lean. | done | `InvolutionClasses/Basic.lean`, `SmallSubsets.lean`, `scripts/schwer/search.py crosscheck` |
| I1 | k-odd graphs `oddGraph`, `cc2Formula`. The unfolded odd-adjacency is proved equivalent to C4's literal definition (`oddAdj_iff_c4`). Both are invariant under relabelling (`cc2Formula_reindex`). | done | `Basic.lean`, `Reindex.lean` |
| I2 | Label reduction `cc2Formula_reduce`. | done | `LabelReduction.lean` |
| I3 | Rank 4: `Rank4.cc2Formula_eq_twelve_iff`, `Rank4.cc2Formula_C3`. Diagrams are first reduced to normal form under S₄. A checker is proved correct once (`Rank4.cc2Formula_le_bound`) and run by `decide +kernel` on all 9786 normal forms, in 28 pieces (about 1.5 min, 2.7 GB). No `native_decide` is used; the axioms are `propext`, `Classical.choice`, `Quot.sound`. Rank 5: the upper bound is computed only, since the same method would need about 2.4·10⁶ normal forms. The lower bound 23 is proved (`EvenDiagrams.lean`: for all-even diagrams, cc2Formula counts the fork-free subsets; also 43 for the 6-path). | done (n = 4), lower bound done and upper bound computed (n = 5) | `Rank4Checker.lean`, `Rank4.lean`, `EvenDiagrams.lean`, `scripts/schwer/output/` |
| I4 | cc₂(W_Γ) = cc2Formula Γ is C4's Thm 1.1. It is stated as `CoxeterMatrix.CountingFormula` and taken as a hypothesis in `Rank4.involutionClassCount_rank_four`. It is not formalised: that would need parabolic subgroups, Richardson's classification of involutions and Deodhar–Howlett. | cited | `Basic.lean` |

**Honest scope.**
- *Proved in Lean*, about the combinatorial invariant `cc2Formula` defined from the table:
  - the maximum 12 over irreducible rank-4 diagrams with arbitrary labels;
  - the exact list of maximisers;
  - non-sphericity of the maximisers;
  - the rank-5 lower bound: the all-even 5-path has cc2Formula = 23.
- *Cited*, and stated explicitly as a hypothesis or in docstrings:
  - C4's Thm 1.1;
  - Coxeter's classification, which identifies the table-based `IsSpherical` with finiteness of W
    and the central types with the types of nontrivial centre.
- *Computed only*: the rank-5 upper bound cc2Formula ≤ 23 and the list of its 13 extremal orbits. Two Python implementations (sharing the table-based definition)
  agree on all rank-4 diagrams and on 30 098 rank-5 samples, and the Lean checker's rank-4 maximum
  matches the Python result.
- *Heuristic*: the rank-6 and rank-7 lower bounds 45 and 85.

**Next steps.**
- Certify rank 5. This needs a smarter certificate than exhaustive normal forms, for example a
  branch-and-bound over partial diagrams with a proved monotone bound.
- Decide whether f(n) grows like the tribonacci numbers. The rank-6 and rank-7 examples
  (C̃-paths with 4-leaves) suggest a family to analyse.
- Report to the authors the errors in the published Theorem 5.3 (C̃ₙ, n ≥ 4) and in the Ẽ₈ value.

### Also worth planning next (rank 4)

The corner conjectures of C6 need three things:
1. A concrete model of the affine Weyl groups of types Ã₂, C̃₂, G̃₂ (pairs (λ, w) in a semidirect
   product of ℤ² with W₀, or affine permutations for Ã).
2. Length via inversion counting, and Bruhat order via the subword property or Deodhar's criterion.
3. The quantum Bruhat graph of W₀, which is finite.

A rank-2 counterexample search over λ in a box is straightforward. Lean certification of
individual instances is feasible once the model in item 1 exists, at roughly 1500 lines of
infrastructure. A rank-2 proof of Conj. 4.46 would be a natural first paper in Schwer's current
direction.

---

## 6. References (retrieved 2027-01-01)

Schwer's papers are listed in §1 with their identifiers. Links:
- arXiv: `https://arxiv.org/abs/<id>`
- DOI: `https://doi.org/<doi>`

Related literature cited in §§2–5, all with ids retrieved from the arXiv API, Crossref or OpenAlex:

**Coxeter groups, reflection length and the Hurwitz action**
- J. McCammond, T. K. Petersen, *Bounding reflection length in an affine Coxeter group*,
  arXiv 1009.4918.
- K. Duszenko, *Reflection length in non-affine Coxeter groups*, arXiv 1106.0619.
- M. Lotz, *Reflection length at infinity in hyperbolic reflection groups*, arXiv 2303.09300.
- M. Lotz, *Powers of Coxeter elements with unbounded reflection length*, arXiv 2406.05218.
- F. Fournier-Facio, M. Lotz, T. Marquis, *Stable reflection length in Coxeter groups*,
  arXiv 2504.00229.
- J. B. Lewis, V. Reiner, *Circuits and Hurwitz action in finite root systems*, arXiv 1603.05969.
- P. Wegener, S. Yahiatene, *A note on non-reduced reflection factorizations of Coxeter elements*,
  arXiv 1901.05781.
- T. Douvropoulos, J. B. Lewis, arXiv 2209.00774 (the parabolic quasi-Coxeter case of Lewis's
  conjecture); Electron. J. Combin. DOI 10.37236/11787.
- P. Wegener, *Hurwitz equivalence of reflection factorizations in types B and D*,
  arXiv 2609.27060 (preprint).
- P. Wegener, *The Hurwitz action in the affine symmetric group*, arXiv 2608.26808 (preprint).
- P. Wegener, *Prefixes of Coxeter elements are Coxeter elements of the reflection subgroups they
  generate*, arXiv 2610.19755 (preprint; title truncated in the arXiv API output we saw).
- T. Gobet, *Absolute moved spaces and noncrossing partition posets in arbitrary Coxeter groups*,
  arXiv 2609.37867 (preprint).
- B. Baumeister, T. Gobet, K. Roberts, P. Wegener, *On the Hurwitz action in finite Coxeter
  groups*, arXiv 1512.04764.
- R. M. Adin, Y. Roichman, *On maximal chains in the non-crossing partition lattice*,
  arXiv 1201.4669.
- E. Fioravanti, *The Twist Conjecture and the Isomorphism Problem for Coxeter groups*,
  arXiv 2608.28348 (preprint).

**Bruhat intervals and shadows**
- F. Castillo, D. de la Fuente, N. Libedinsky, D. Plaza, *Paper BOAT*, arXiv 2504.04489.
- F. Castillo, D. de la Fuente, N. Libedinsky, D. Plaza, *On the size of Bruhat intervals*,
  arXiv 2309.08539.
- M. Masters, *Computations of Ã₂ Bruhat intervals via shadows*, arXiv 2607.21054.
- M. Masters, *Annexes in affine Coxeter complexes*, arXiv 2603.15529.

**Braid groups, nonpositive curvature and systolicity**
- T. Brady, J. McCammond, *Braids, posets and orthoschemes*, arXiv 0909.4778.
- S. G. Jeong, *The seven-strand braid group is CAT(0)*, arXiv 2009.09350,
  DOI 10.1007/s00229-022-01387-x.
- T. Haettel, *Virtually cocompactly cubulated Artin–Tits groups*, arXiv 1509.08711.
- T. Haettel, *Lattices, injective metrics and the K(π,1) conjecture*, arXiv 2109.07891.
- T. Haettel, J. Huang, *Lattices, Garside structures and weakly modular graphs*, arXiv 2211.03257.
- H. Hirai, *A nonpositive curvature property of modular semilattices*, arXiv 1905.01449.
- M. Soergel, *Systolic complexes and group presentations*, arXiv 2105.01345.

**Λ-trees and Λ-buildings**
- R. Appenzeller, *(In)dependence of the axioms of Λ-trees*, arXiv 2112.02704.
- R. Appenzeller, X. Flamm, V. Jaeck, *Morphisms of generalized affine buildings*,
  arXiv 2601.04130.
- R. Appenzeller, *Generalized affine buildings for semisimple algebraic groups over real closed
  fields*, arXiv 2601.03226.

**Affine Deligne–Lusztig varieties**
- X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, arXiv 2001.03325.
- X. He, ICM 2018 survey, arXiv 1807.02158.
- F. Schremmer, *Affine Deligne–Lusztig varieties via the double Bruhat graph I, II*,
  arXiv 2306.05933, 2306.06873.
- D. G. Lim, *Nonemptiness of single affine Deligne–Lusztig varieties*, arXiv 2302.04976.
- A. Reimann, *Folded galleries and moment graphs*, arXiv 2410.12578.

**Not verified here:**
- The content of A12.
- Whether Lim's exceptional cases, the supersolvability question (C5-i) or the H₃ case of Lewis's
  conjecture have been settled in sources we did not find.
- Journal volume and page numbers beyond those printed above.
- Whether the numerical check of the type-B Smith normal forms (P-E1) is correct; it was not
  reviewed.

Also used as context for §2.D (ids checked against the arXiv API): Dong–He–Jin–Schremmer–Yu,
*Machine learning assisted exploration for affine Deligne–Lusztig varieties*, arXiv 2308.11355
(public code for ADLV computations); Sadhukhan, arXiv 2611.23634; Haines, arXiv 2405.17174;
Wilks, *The (2,4,5) triangle Coxeter group is not systolic*, arXiv 1706.08019.
