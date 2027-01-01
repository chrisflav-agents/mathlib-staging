# Status of major conjectures in geometric group theory, and where a machine-checked attack is realistic

Compiled 2027-01-01. This is a survey and planning document. It contains no Lean code.

The owner asked for work on the big open conjectures of geometric group theory, after checking
that they are still open. The check changed the picture. **Most of the problems on the list are
no longer open as stated.** Between 23 September and early October 2026 OpenAI released
preprints in `github.com/openai/math` that claim to settle Cannon's conjecture, the amenability of
Thompson's group `F`, the Artin `K(π,1)` conjecture and Kaplansky's zero-divisor conjecture (over
`𝔽₂`), among others. Each of these claims comes with a Lean formalization of the top-line
statement. Human authors have since extended several of them on arXiv, and in December 2026 the
Whitehead asphericity conjecture was proved by Bartholdi–Ionin–Kuzminskiy–Mikhailov, also with a
Lean formalization. None of these 2026 results is refereed yet, as far as we could see.

Three problems on the list are still open, as far as we could find: **Gromov's surface subgroup
question**, **CAT(0)-ness of the braid groups `Bₙ` for `n ≥ 8`**, and **Kaplansky's zero-divisor
conjecture in characteristic zero**. These are major open problems. Nothing below suggests that a
full solution is within reach. The realistic machine-checked contributions are narrower:
independent re-checking of the 2026 Lean proofs, certified special cases, and finite computations
with Lean-checkable certificates (§3).

Related documents in this repository: `blueprint/residual-finiteness.md` (PR #85, the same story
for residual finiteness of hyperbolic groups: answered negatively by OpenAI, and their Lean proof
ported here) and `blueprint/schwer.md` (§ on `Bₙ` and the plan for `B₈`, reused in §3.2).

---

## 0. How this was checked

- **OpenAI catalogue.** We read `README.md`, `CONTENTS.md` (386 families; family titles and
  summaries), `history.md` (release notes, including withdrawals) and `overview.tex` from
  `raw.githubusercontent.com/openai/math/main/`, and for each relevant family the Lean scope note
  `lean/docs/<family>.md`, the Comparator challenge file `lean/ComparatorChallenges/*.lean` with its
  `.json` configuration, and `lean/formalization.yaml`. We downloaded the PDFs of the main
  preprints and read their abstracts, introductions and main theorems. Sizes of the Lean
  developments are from the GitHub tree API. **We did not build any of these developments for
  this document.** The only one rebuilt in this repository so far is family 252 (PR #85).
- **Withdrawals.** `history.md` records one withdrawal so far (7 October 2026: three Hodge-theory
  manuscripts on Weil classes and K3 surfaces, plus repairs to 14 others). None of the families
  below is withdrawn or marked as corrected.
- **arXiv.** Searches through `export.arxiv.org/api/query` (sorted by submission date) for each
  topic, and for `OpenAI` in `math.GR` and `math.GT` abstracts; abstract pages
  `arxiv.org/abs/<id>` for every arXiv item cited; LaTeX sources (`arxiv.org/e-print/<id>`) of
  2612.30155, 2612.22192 and 2612.30982, to see how recent papers cite the OpenAI claims.
- **Other formalization sources.** The DeepMind `formal-conjectures` repository
  (`FormalConjectures/Wikipedia/Kaplansky.lean`, `…/ArtinTitsGroup.lean`,
  `…/Other/HyperbolicGroupsResiduallyFinite.lean`), and the Palomar registry of Lean-verified
  results (`data.palomar-registry.org/api/v1/results?q=…`).
- **Journals.** Crossref (`api.crossref.org/works/<doi>`) for the classical references.
- **MathOverflow** was not used.
- **Limits.** "No claim found" means that our searches found none. It does not prove that none
  exists. Peer-review status is what arXiv's journal-ref field and the papers say. None of the
  2026 preprints below has a journal reference.

Status words: **open**; **claimed** (a complete proof or counterexample is public but not refereed);
**claimed + Lean** (the claim comes with a Lean proof of the top-line statement, checked by its
authors against a fixed statement file allowing only `propext`, `Quot.sound`,
`Classical.choice`); **resolved** (refereed); **partial**.

---

## 1. Status table

| # | Problem | Status on 2027-01-01 | Who / where | Refereed? | Lean? |
|---|---|---|---|---|---|
| 1 | Cannon's conjecture | **claimed + Lean** (proved) | OpenAI family 246, *A Modulus Proof of Cannon's Conjecture*, 23 Sep 2026 | no | yes, 299 files, ≈2.9 MB |
| 2 | Gromov's surface subgroup question (one-ended hyperbolic groups) | **open** | partial results only (§2.2) | — | no |
| 3 | Artin `K(π,1)` conjecture, finite rank | **claimed + Lean** (proved) | OpenAI family 254, *Harmonic heights and the Artin K(π,1) conjecture*, dated 23 Sep 2026, released 6 Oct 2026 | no | yes, 881 files, ≈3.7 MB |
| 3′ | CAT(0) conjecture for all Artin groups | **claimed + Lean** (false) | OpenAI family 254, *An Artin group with no geometric CAT(0) action* (116 generators) | no | yes, 20 files, ≈0.4 MB |
| 4 | `Bₙ` is CAT(0) | **open** for `n ≥ 8`; known for `n ≤ 7` | Brady–McCammond (`n ≤ 5`), Haettel–Kielak–Schwer (`n = 6`), Jeong (`n = 7`) | yes (for `n ≤ 7`) | no |
| 5 | Thompson's group `F` amenable? | **claimed + Lean** (nonamenable) | OpenAI family 248, *Thompson's group F is nonamenable*, 23 Sep 2026; expositions by Kim–Lodha and Juschenko | no | yes, 68 files, ≈0.37 MB |
| 6a | Kaplansky zero-divisor conjecture, positive characteristic | **claimed + Lean** (false) | OpenAI family 196 (`𝔽₂`); Ivanov (odd `p`); Mghirbi–Douglas (every `p`, hyperbolic groups, Lean) | no | yes (`𝔽₂`: OpenAI; every `p`: Mghirbi–Douglas) |
| 6b | Kaplansky zero-divisor conjecture, characteristic zero | **open** in general; **claimed** for torsion-free subgroups of hyperbolic groups | Bunina–Miasnikov–Muliarchyk (strong Atiyah, Dec 2026); Wise (NPC 2-complexes, Dec 2026) | no | no |
| 6c | Kaplansky idempotent conjecture | **claimed + Lean**: true in characteristic 0, false in characteristic `p` | OpenAI family 207 (char 0, any commutative domain); OpenAI 197 and Mghirbi–Douglas (char `p`, via non-direct-finiteness) | no | yes |
| 6d | Kaplansky unit conjecture | **resolved** (false) | Gardam, Ann. of Math. 194 (2021) over `𝔽₂`; Gardam over `ℂ` (arXiv 2312.05240) | yes (`𝔽₂`) | not checked here |
| 6e | Kaplansky direct-finiteness conjecture | **claimed + Lean** (false) | OpenAI family 197 (char 2 and odd char); Jaikin-Zapirain (hyperbolic `G_p`, every `p`) | no | yes |
| 7 | Whitehead asphericity conjecture | **claimed + Lean** (proved) | Bartholdi–Ionin–Kuzminskiy–Mikhailov, arXiv 2612.22493 (14 Dec 2026) | no | yes (`madoka-wizard/whitehead-conjecture`) |
| 8 | Are all hyperbolic groups residually finite? | **claimed + Lean** (no) | OpenAI family 252; see `blueprint/residual-finiteness.md` | no | yes, ported here in PR #85 |
| 9 | Are all hyperbolic groups virtually torsion-free? | **claimed** (no), as a corollary | #8 with Kapovich–Wise, J. Algebra 223 (2000), Thm 5.1 | #8 no; KW yes | #8 yes; KW no |
| 10 | Are all hyperbolic groups CAT(0)? | **claimed + Lean** (no) | OpenAI family 257, *A hyperbolic group with no geometric CAT(0) action*, 25 Sep 2026 | no | yes (without the 2-dimensionality claim) |
| 11 | Gersten's conjecture (one-relator groups without BS subgroups are hyperbolic) | **claimed** (proved) | OpenAI family 258, two manuscripts, 25 Sep 2026 | no | no |
| 12 | Kervaire's conjecture; Howie's nonsingular-systems conjecture | **claimed**; Lean for the unimodular one-relator case | OpenAI family 256 (Kervaire 24 Sep, Howie 5 Oct 2026); the identity-matrix case of Howie re-formalized in the Whitehead repository | no | partly |
| 13 | Casacuberta–Dicks conjecture | **claimed** (proved) | Sadofschi Costa, arXiv 2612.25001, using #7 | no | the paper says a Lean formalization is available |
| 14 | Wall's D(2) problem | **claimed** counterexample with six cells | Ivanov, arXiv 2612.00660 (Dec 2026; earlier counterexamples are cited there) | no | no (GAP/Python ancillary files) |
| 15 | Baum–Connes (reduced, no coefficients) and Kadison–Kaplansky | **claimed** (both false) | OpenAI family 285 | no | no |

The OpenAI catalogue also claims, in group theory, a finitely presented infinite residually finite
2-group (family 247), an infinite finitely presented simple amenable group (253), quasi-isometric
rigidity of virtually polycyclic groups (255), a group without fixed price (259), Dixmier's
unitarizability problem (251) and the ℓ¹-Bass conjecture (207). We did not examine these further.

---

## 2. The problems one by one

### 2.1 Cannon's conjecture — claimed + Lean (proved)

*Statement.* If `G` is a hyperbolic group with `∂G ≅ S²`, then `G` acts properly and cocompactly by
isometries on `ℍ³` (with finite kernel). Cannon–Swenson, *Recognizing constant curvature discrete
groups in dimension 3*, Trans. AMS 350 (1998), doi:10.1090/S0002-9947-98-02107-2. Classical
reduction: Bonk–Kleiner, *Conformal dimension and Gromov hyperbolic groups with 2-sphere boundary*,
Geom. Topol. 9 (2005) 219–246, arXiv:math/0208135 (the conjecture holds if the Ahlfors-regular
conformal dimension is attained). Markovic, *Criterion for Cannon's conjecture*, arXiv:1205.5747.

*Claim.* OpenAI, *A Modulus Proof of Cannon's Conjecture*, 23 Sep 2026,
`openai/math/preprints/A-Modulus-Proof-of-Cannons-Conjecture-September-23-2026/paper.pdf`
(family 246). Theorem 1.1: a homomorphism `ρ : G → Isom(ℍ³)` with proper cocompact action and
finite kernel; orientation-reversing isometries are allowed. Torsion-free case: `G` is the
fundamental group of a closed hyperbolic 3-manifold (Section 8).

*Lean.* Comparator statement `lean/ComparatorChallenges/CannonGeometricAction.lean`, theorem
`OAI.CannonRelease.cannon`, solution module `OAI.Geometry.Cannon.Main`
(`lean/OAI/Geometry/Cannon/`, 299 files, ≈2.9 MB). Reading the statement file:
- hyperbolicity is "some finite symmetric connected generating set with uniformly `δ`-thin
  geodesic triangles" (vertex version, walks in `SimpleGraph.mulCayley`);
- the boundary is the set of based geodesic rays `ℕ → G` modulo bounded synchronous distance,
  with the quotient of the pointwise-convergence topology (`G` discrete); the hypothesis is
  `Nonempty (Boundary D ≃ₜ S²)`, with `S²` the unit sphere in `EuclideanSpace ℝ (Fin 3)`;
- `ℍ³` is the upper half-space with the explicit `arcosh` distance, and isometries are the
  self-homeomorphisms preserving it;
- properness and cocompactness are stated for compact subsets of `ℍ³`, and the kernel is finite.
This looks faithful. The ray model of the boundary with this topology is the standard one for
proper geodesic hyperbolic spaces (Bridson–Haefliger III.H.3). Its agreement with the visual
topology is a paper fact, not part of the statement. We found no independent human exposition on
arXiv yet (searches for "Cannon conjecture" and for `OpenAI` in `math.GT` abstracts, through
2026-12-31).

### 2.2 Gromov's surface subgroup question — open

*Question.* Does every one-ended hyperbolic group contain a subgroup isomorphic to the
fundamental group of a closed surface of genus at least 2? (Stated in this form in Wilton,
arXiv:1701.02505.)

*Known cases* (all refereed unless marked):
- Closed hyperbolic 3-manifold groups: Kahn–Markovic, *Immersing almost geodesic surfaces in a
  closed hyperbolic three manifold*, Ann. of Math. 175 (2012), doi:10.4007/annals.2012.175.3.4,
  arXiv:0910.5501.
- Random groups (few-relator and density models): Calegari–Walker, *Random groups contain surface
  subgroups*, JAMS 28 (2015) 383–419, arXiv:1304.2188. Linear-programming method: Calegari–Walker,
  *Surface subgroups from linear programming*, arXiv:1212.2618.
- Graphs of free groups with cyclic edge groups, reducing the question (modulo 2-torsion) to rigid
  groups: Wilton, *Essential surfaces in graph pairs*, arXiv:1701.02505 (v3 "final version
  accepted for publication").
- Doubles of free groups: Kim–Oum, *Hyperbolic surface subgroups of one-ended doubles of free
  groups*, arXiv:1009.3820. Kim–Wilton's *Tiling Conjecture* for Baumslag doubles, verified for
  minimal diskbusting lists of total length `≤ 2n + 4`: Le Xuan–Tran Nguyen, *Surface subgroups
  of Baumslag doubles along short words*, arXiv:2609.21191 (Sep 2026, unrefereed).
- Computational experiments: Kisil, *Gromov Conjecture on Surface Subgroups: Computational
  Experiments*, arXiv:1001.1460.

*2025–2026.* No claimed resolution found: not on arXiv (searches on "surface subgroup", with and
without "Gromov" / "one-ended"), not in the OpenAI catalogue (no family mentions surface subgroups
of hyperbolic groups; the Cannon paper lists them only as background), not in Palomar.

### 2.3 The Artin `K(π,1)` conjecture — claimed + Lean (proved)

*Statement.* For every Coxeter matrix `M` on a finite set, the Salvetti complex of the Artin group
`A_M` is aspherical. Known before 2026: spherical type (Deligne, *Les immeubles des groupes de
tresses généralisés*, Invent. Math. 17 (1972), doi:10.1007/BF01406236; exposition Paolini,
arXiv:2607.24659), affine type (Paolini–Salvetti, *Proof of the K(π,1) conjecture for affine
Artin groups*, Invent. Math. (2020), arXiv:1907.11795), and many further classes.

*Claim.* OpenAI, *Harmonic heights and the Artin K(π,1) conjecture*, manuscript dated 23 Sep 2026
(family 254), `openai/math/preprints/Harmonic-heights-and-the-Artin-K-pi-1-conjecture-September-23-2026/paper.pdf`.
Goldman–Huang (arXiv:2612.30155, §1 remark) date its release to 6 Oct 2026. The same family
claims the Parabolic Intersection Conjecture and a counterexample to the CAT(0) conjecture for
Artin groups (§2.4).

*Lean.* `lean/ComparatorChallenges/HarmonicArtin.lean`, theorem
`OAI.HarmonicArtin.salvetti_cover_contractible : ContractibleSpace (SalvettiCover M)` for
`[Finite S] (M : CoxeterMatrix S)`. Here `SalvettiCover M` is the geometric realization of the
nerve of the face preorder on pairs (Artin element, spherical subset), i.e. a barycentric model of
the universal cover. The Artin group is `PresentedGroup` on Mathlib's `CoxeterMatrix` (label `0`
= `∞` gives the trivial relator), and "spherical" means that the standard parabolic of
`M.Group` is finite. The identification of this poset realization with the universal cover of
the Salvetti complex is standard and is not part of the statement. Solution file
`OAI/Topology/ArtinGroups/Realizations/SalvettiCoverContractible.lean` (881 files under
`lean/OAI/Topology/ArtinGroups/`).

*Reception.* Ion–Roller (arXiv:2612.22192, Dec 2026) cite it as "announced in a preprint whose
main result is formalized in Lean" and explain why it does not cover double affine Artin groups,
for which they prove van der Lek's conjecture in types `A` and `C`. Goldman–Huang
(arXiv:2612.30155) note that it would make their reduction theorem unconditional.
Boyd–Dougherty–McCammond–Morris-Wright (arXiv:2612.30982) still describe the word problem for
Artin groups as open "although a recent claim has been made by OpenAI". The DeepMind
`formal-conjectures` file `ArtinTitsGroup.lean` marks torsion-freeness "research solved", citing
this paper.

### 2.4 CAT(0)-ness of braid groups — open for `n ≥ 8`

*Known.* `Bₙ` acts geometrically on a CAT(0) space for `n ≤ 5` (Brady–McCammond, *Braids, posets
and orthoschemes*, AGT 10 (2010) 2277–2314, doi:10.2140/agt.2010.10.2277), `n = 6`
(Haettel–Kielak–Schwer, Geom. Dedicata 182 (2016), arXiv:1304.5990) and `n = 7` (Jeong,
arXiv:2009.09350; manuscripta math. 171 (2023), per `blueprint/schwer.md`). All use the
orthoscheme complex and a CAT(1) check on a spherical link.

*2026.* OpenAI's Artin counterexample (*An Artin group with no geometric CAT(0) action*, 23 Sep
2026, family 254; Lean `OAI.ArtinCAT0.main`, 20 files) does **not** settle braid groups. Its
introduction lists the braid cases `n ≤ 7` as the known positive results. The proof combines a
length inequality for any geometric action of a group containing elements satisfying the `B₄₀`
relations (Prop. 3.1) with an angle obstruction for the triangle Artin group `T` with labels
`3, 3, 3`. It also needs two extra generators `d, e` commuting with `a, b, c`, so that `T` is a
common centralizer and inherits a geometric action (Def. 7.1). That centralizer device is what
`Bₙ` does not obviously offer. Panov–Petrunin, *Braid spaces have no geodesic loops*,
arXiv:2610.27437 (Oct 2026), prove a consequence of the (different) conjecture that the metric
braid spaces are CAT(0). No claim about `B₈` was found (arXiv, OpenAI catalogue, Palomar;
`blueprint/schwer.md` also checked the 15 OpenAlex citers of Jeong).

### 2.5 Amenability of Thompson's group `F` — claimed + Lean (nonamenable)

*Claim.* OpenAI, *Thompson's group F is nonamenable*, 23 Sep 2026 (family 248),
`openai/math/preprints/Thompsons-group-F-is-nonamenable-September-23-2026/paper.pdf`. Theorem 1.1
confirms Geoghegan's conjecture.

*Lean.* `lean/ComparatorChallenges/ThompsonNonamenability.lean`, theorem
`OAI.ThompsonNonamenability.thompson_F_nonamenable_composition`. `F` is defined from scratch as
the strictly monotone self-homeomorphisms of `[0,1]` with finitely many dyadic breakpoints and
slopes `2^k`. The statement gives a group structure whose multiplication is composition and proves
that there is no positive, normalized, left-invariant linear functional on `ℓ^∞(F, ℝ)`. This is the
textbook definition of amenability, and the statement looks faithful. Solution module
`OAI.GroupTheory.Thompson.Main` (68 files, ≈0.37 MB, the smallest of the developments here).

*Reception.* Human expositions: Kim–Lodha, *A note on the proof of nonamenability of F*,
arXiv:2610.18360 ("a human written exposition of OpenAI's recent proof"); Juschenko, *A note on
non-amenability of Thompson's group F*, arXiv:2612.04474 (adapts the recursive Hilbert-space
argument to extensively amenable actions).

### 2.6 Kaplansky's conjectures

*Zero divisors, characteristic `p` — claimed + Lean (false).*
- OpenAI, *A Torsion-Free Group Algebra with Zero Divisors*, 23 Sep 2026 (family 196): a finitely
  presented torsion-free `G` with a finite 2-dimensional `K(G,1)` and nonzero `α, β ∈ 𝔽₂[G]`,
  `αβ = 0`. `G = π₁` of a cone-off of two labelled graphs; the cancellation is a parity argument
  and works only in characteristic 2. Lean: `OAI.TorsionFreeZeroDivisors.main` (statement file
  `TorsionFreeZeroDivisors.lean`: finitely presented, torsion-free, finite 2-dimensional CW
  `K(G,1)`, zero divisors in `MonoidAlgebra (ZMod 2) G`).
- Ivanov, *Zero divisors in group algebras of torsion-free groups in odd characteristic*,
  arXiv:2610.17662 (submitted to IJAC): every odd `p`, by a signed parity cancellation. "The
  characteristic-zero case remains open."
- Mghirbi–Douglas, *Kaplansky's conjectures fail for torsion-free hyperbolic groups in positive
  characteristic*, arXiv:2611.04599: for every `p` a torsion-free hyperbolic `G` with `ab = 1 ≠ ba`
  in `𝔽_p[G]`, hence nontrivial idempotents, zero divisors and units; Lean formalization of the
  main theorem for every `p` (link in the arXiv comments).
- Bunina–Lee–Miasnikov–Muliarchyk, arXiv:2611.30651 (hyperbolicity of random graphical groups,
  recovering hyperbolicity of OpenAI's zero-divisor groups); Lee–Miasnikov, arXiv:2612.02155 and
  arXiv:2612.27504 (a random model giving such groups in every positive characteristic, also
  non-sofic and non-RF, with (FA) and, for odd `p`, (T)). The abstract of arXiv:2612.02155 says
  "generalizing that of the OpenAI zero-divisor papers": the OpenAI papers do **not** settle the
  characteristic-zero case, and Lee–Miasnikov do not claim it either.

*Zero divisors, characteristic 0 — open.* Partial results of December 2026, both unrefereed:
Bunina–Miasnikov–Muliarchyk, *The Strong Atiyah Conjecture for torsion-free subgroups of
hyperbolic groups*, arXiv:2612.29630 (then `K[H]` has no zero divisors for every field `K` of
characteristic 0 and every torsion-free subgroup `H` of a hyperbolic group); Wise, *Some aspects
of two-dimensional groups*, arXiv:2612.51167 (the characteristic-zero conjecture for fundamental
groups of compact nonpositively curved piecewise Euclidean 2-complexes). If the first holds, the
characteristic `p` counterexamples above, which are hyperbolic, show that the conjecture
genuinely depends on the characteristic. Earlier: Kropholler–Linnell–Moody (elementary amenable; *secondary*, as cited in OpenAI's
family 196 paper), Fisher–Sánchez-Peralta, arXiv:2303.08165 (virtually compact special and
3-manifold groups).
Candidate group: Mian–Siddique, *A Machine-Checked Proof that Gardam's Ã₂ Lattice Does Not Have
Unique Products*, arXiv:2609.22380 (Lean; the group has (T)).

*Idempotents — claimed + Lean: true in characteristic 0, false in characteristic `p`.* OpenAI
family 207, *The Bass trace conjecture and the characteristic-zero Kaplansky idempotent
conjecture* (24 Sep 2026; Lean `BassTorsionFree.lean`: for torsion-free `G` and any commutative
domain `R` of characteristic 0, idempotents of `R[G]` are `0, 1`). In characteristic `p` the
conjecture fails because `ab = 1 ≠ ba` gives the idempotent `ba ≠ 0, 1` (OpenAI family 197;
Mghirbi–Douglas; Jaikin-Zapirain, arXiv:2611.08268). The `formal-conjectures` file
`Kaplansky.lean` records exactly this split.

*Units — resolved (false).* Gardam, *A counterexample to the unit conjecture for group rings*,
Ann. of Math. 194 (2021) 967–979, arXiv:2102.11818; over `ℂ`: Gardam, *Non-trivial units of
complex group rings*, arXiv:2312.05240.

### 2.7 Other problems of comparable stature

- **Whitehead asphericity — claimed + Lean (proved).** Bartholdi–Ionin–Kuzminskiy–Mikhailov,
  *On the Whitehead asphericity conjecture*, arXiv:2612.22493 (14 Dec 2026): subcomplexes of
  aspherical 2-complexes are aspherical. Lean: `github.com/madoka-wizard/whitehead-conjecture`
  (commit `1aae4aa`, Palomar entry `PALOMAR-2026-12-19-000080`, Lean 4.36.0, axiom audit allowing
  only the standard three). The only non-elementary input is Howie's conjecture on nonsingular
  systems over groups, claimed by OpenAI (family 256, 5 Oct 2026). OpenAI's Lean file covers one
  equation in one variable, so the Whitehead repository formalizes the case it needs (exponent
  matrix the identity) itself. Consequence: the Casacuberta–Dicks conjecture (Sadofschi Costa,
  arXiv:2612.25001).
- **Residual finiteness of hyperbolic groups — claimed + Lean (no).** See
  `blueprint/residual-finiteness.md`.
- **Virtual torsion-freeness of hyperbolic groups — claimed (no).** Kapovich–Wise, *The
  equivalence of some residual properties of word-hyperbolic groups*, J. Algebra 223 (2000)
  562–583, doi:10.1006/jabr.1999.8104, Thm 5.1: all hyperbolic groups are RF iff all are virtually
  torsion-free. With family 252 some hyperbolic group is not virtually torsion-free. Sandhu–Thom,
  arXiv:2610.24836, give a non-sofic hyperbolic group.
- **Hyperbolic groups that are not CAT(0) — claimed + Lean.** OpenAI family 257, 25 Sep 2026
  (Lean `OAI.HyperbolicObstruction.main`; the 2-dimensionality and locally-CAT(0) claims are not
  formalized).
- **Gersten's conjecture for one-relator groups — claimed.** OpenAI family 258
  (`Baumslag-Solitar-free-one-relator-groups-are-hyperbolic-September-25-2026`, and virtual compact
  specialness of hyperbolic one-relator groups); no Lean.
- **Kervaire's conjecture — claimed; Lean for the unimodular one-relator statement** (OpenAI family
  256).
- **Wall's D(2) problem — claimed counterexample.** Ivanov, arXiv:2612.00660 (six cells; earlier
  counterexamples are cited there).
- **Baum–Connes and Kadison–Kaplansky — claimed (false).** OpenAI family 285; no Lean.

---

## 3. Where a machine-checked contribution is realistic

For the still-open problems (surface subgroups, `Bₙ` for `n ≥ 8`, zero divisors in characteristic
0) no route to a full solution is in sight. What is realistic is a certified special case or a
finite computation with a certificate. For the claimed results, the realistic and useful
contribution is independent checking. The ranking weighs the chance of a correct, checkable
outcome against its value.

### Rank 1 — independent rebuild and statement audit of the 2026 Lean proofs (Thompson `F` first)

*Why.* The big claims rest on Lean developments that, as far as we can see, nobody outside OpenAI
has rebuilt and reviewed in public. An independent rebuild at a different Mathlib commit plus a
line-by-line audit of the statement files is cheap next to the mathematics and raises confidence.
PR #85 did exactly this for family 252 (29 files, ported, `Group.not_hyperbolicRF` with standard
axioms). It also found the usual Mathlib drift, which is worth recording.

*Order* (by size): Thompson `F` (family 248, 68 files, ≈0.37 MB) → Artin not-CAT(0) (20 files,
≈0.4 MB) → zero divisors over `𝔽₂` (family 196, inside `OAI/Algebra/GroupRing/`, 124 files,
≈2.1 MB shared with other group-ring results) → Cannon (299 files, ≈2.9 MB) → Artin `K(π,1)`
(881 files, ≈3.7 MB).

*First steps.* (1) Fetch the pinned `lean-toolchain` and `lake-manifest.json` of `openai/math` and
build `OAI.GroupTheory.Thompson.Main` unchanged, with the Comparator configuration, as the
baseline. Use the recipe in the memory note `hyperbolic-rf-counterexample.md`: files through
`gh api`, Mathlib by `git fetch --depth 1` at the pinned sha. (2) Port it to this repository's
Mathlib as `MathlibStaging/GroupTheory/Thompson/…`. (3) Prove that the staging statement
implies the Comparator statement. (4) Audit the statement: check that `F` is the usual Thompson
group, e.g. by exhibiting `x₀, x₁` and the two defining relations in Lean.

*Expected outcome.* A sorry-free nonamenability theorem for `F` in this repository, with
standard axioms. *Cost.* About one PR of the size of #85 for Thompson. Cannon and `K(π,1)` are
8–10 times larger and would need several PRs each.

### Rank 2 — `B₈` is CAT(0): a certified finite computation (partial, may fail)

*Route.* The plan already in `blueprint/schwer.md` (nodes J1–J4): encode Jeong's chain criterion
(arXiv:2009.09350, Conditions I–IV) as decidable predicates on chains in the noncrossing-partition
lattice `NC₈` (1430 elements). First reproduce `n = 7` (J2: Jeong did it "by inspection", so a
machine check is already a small result), then search `n = 8` with a certificate per surviving
chain (J3). The implication "criterion ⇒ `B₈` is CAT(0)" (J4) needs CAT(κ) complexes, which
Mathlib does not have. It enters as a cited hypothesis.

*New input from 2026.* OpenAI's 116-generator Artin counterexample shows that the CAT(0) property
can fail through a length inequality that already involves braid relations (`B₄₀`, Prop. 3.1 of
that paper). A second, paper-level first step is to check whether this obstruction can be run
inside `Bₙ` for large `n`. The open point is whether some subgroup of `Bₙ` plays the role of the
centralizer `⟨d, e⟩`. If it can, the answer for large `n` would be **negative**, and a `B₈`
search should be weighed against that. This is a reading task, not a Lean task.

*Expected outcome.* A Lean-checked `n = 7` criterion check (likely) and a decision for `n = 8` by
the criterion (uncertain: the criterion is only sufficient). *Cost.* About 550 lines plus data
(estimates of `blueprint/schwer.md`), and possibly heavy `decide`/kernel computation.

### Rank 3 — certified surface subgroups in explicit one-ended hyperbolic groups

*Route.* The general question is out of reach. But surface subgroups of specific groups have
finite certificates. (a) For Baumslag doubles `D(F_n; U)`, a tiling of a closed surface by
`U`-polygons (Kim–Wilton Tiling Conjecture, Kim–Oum) is a finite object. Checking that it is a
valid tiling with the required local conditions is a decidable computation. The implication from a tiling to a
`π₁`-injective surface is the theory of Kim–Oum and Kim–Wilton. It would be a cited hypothesis
at first, after we read those papers for the exact conditions (not done here). (b) Calegari–Walker's linear-programming method (arXiv:1212.2618) produces
rational LP certificates, which Lean can check exactly.

*First steps.* Implement a checker for (a) on the lists of total length `2n + 5` and `2n + 6` just
beyond Le Xuan–Tran Nguyen's bound (arXiv:2609.21191). Search for tilings outside Lean, and check
the found tilings in Lean.

*Expected outcome.* New certified instances of the Tiling Conjecture, with the implication to
surface subgroups cited. This is evidence, not progress on Gromov's question. *Cost.* A few
hundred lines for the checker. The formal implication (CAT(0) square complexes, local isometries
are `π₁`-injective) is beyond current Mathlib.

### Rank 4 — zero divisors in characteristic 0 (low)

*Why low.* The 2026 counterexamples cancel coefficients by parity (char 2) or modulo `p`, and
this does not lift to characteristic 0. The recent positive results (hyperbolic groups via strong
Atiyah, NPC 2-complexes) rule out the most natural test classes, including every group built by
the OpenAI and Lee–Miasnikov models. A computer search for `α β = 0` over `ℤ` in a concrete
torsion-free group (for instance Gardam's `Ã₂` lattice, which has (T) and no unique products,
arXiv:2609.22380) has a Lean-checkable certificate if it succeeds: a finite product computed in
`MonoidAlgebra ℤ G` plus a solution of the word problem for the finitely many group elements
involved, as in Mian–Siddique. But the search space grows fast and there is no guiding heuristic.
Gardam's unit search was an encoding over `𝔽₂`; over `ℤ` the coefficients are unbounded. *Realistic Lean work* is formalizing the easy reductions (a zero divisor over any field of
characteristic 0 gives one over a number field, since `αβ = 0`, `α ≠ 0`, `β ≠ 0` is a
finite system over `ℚ`) and the unique-product obstruction for candidate groups. *Cost.* Small for the reductions, open-ended for
the search, with a very low chance of success.

### Not ranked

- **Cannon, `K(π,1)`, Thompson, idempotents in characteristic 0, Whitehead.** There is nothing to
  attack. The task is to check them (rank 1).
- **Gromov's question, `Bₙ` for all `n`, characteristic-0 zero divisors in general.** No
  machine-checked route to the full statements is visible.

---

## 4. Next steps

1. Rank 1, Thompson `F`: baseline build of `OAI.GroupTheory.Thompson.Main` at OpenAI's pins, then
   the port (one PR).
2. Rank 2, paper step: read §§3–7 of the OpenAI Artin not-CAT(0) paper and decide whether its
   obstruction applies inside `Bₙ`. Record the answer in `blueprint/schwer.md` before starting J1.
3. Re-check this table before each attack. The OpenAI repository is updated every few weeks
   (latest release note 31 Dec 2026), and arXiv responses to the September releases are still
   appearing.
