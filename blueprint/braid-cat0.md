# Is the braid group `B₈` CAT(0)?

Status: **open.** This document records (§1) why OpenAI's 2026 obstruction for Artin groups does
not carry over to braid groups, and (§2 onwards) a machine-checked run of Jeong's chain
criterion for `n = 7` and `n = 8`.

Notation. `Bₙ` is the braid group on `σ₁, …, σₙ₋₁`. `Δₘ²` is the full twist of the first `m`
strands. A *geometric action* is a proper, cocompact, isometric action on a proper CAT(0) space.
`ℓ(g)` is the stable translation length, and `⟨g, h⟩` (for commuting `g, h`) is the polarized
pairing of squared lengths (OpenAI, Lemma 2.3).

Known: `Bₙ` is CAT(0) for `n ≤ 5` (Brady–McCammond, *Braids, posets and orthoschemes*, AGT 10
(2010), doi:10.2140/agt.2010.10.2277), `n = 6` (Haettel–Kielak–Schwer, *The 6-strand braid group
is CAT(0)*, Geom. Dedicata 182 (2016), arXiv:1304.5990, below **HKS**) and `n = 7` (Jeong, *The
seven-strand braid group is CAT(0)*, arXiv:2009.09350v1, manuscripta math. 171 (2023), below
**Jeong**). In all three, the proof shows that the Brady–McCammond orthoscheme complex of `Bₙ`
is CAT(0).

---

## 1. Paper step: the OpenAI obstruction does not run inside `Bₙ`

**Source.** OpenAI, *An Artin group with no geometric CAT(0) action*, 23 Sep 2026,
`github.com/openai/math/blob/main/preprints/An-Artin-group-with-no-geometric-CAT-0-action-September-23-2026/paper.pdf`
(LaTeX sources in `build/sections/` of the same directory). We read §§1–7 (introduction,
lengths, braids, sectors, diagrams, localization, assembly).

**Conclusion.** The obstruction does **not** give `Bₙ` non-CAT(0) for any `n`, at least not by
the paper's route. There is no smallest `n`. The decisive step is the centralizer device of §7,
and it fails in `Bₙ` for a quantitative reason, not merely for lack of the generators `d, e`.
This is a statement about the method. It does not prove that `Bₙ` is CAT(0).

### 1.1 The three ingredients of the OpenAI proof

Let `T = ⟨a, b, c | aba = bab, bcb = cbc, cac = aca⟩` (the Artin group of type `Ã₂`) and
`z_{uv} = (uv)³`.

- **(A) Prop. 3.1 (lengths).** If a group `G` acting geometrically contains `s₁, …, s_{2k-1}`
  satisfying the `B_{2k}` relations, then, with `R₃ = ℓ((s₁s₂)³)² / (9 ℓ(s₁²)²)` and
  `c₀ = ⟨s₁², s₃²⟩ / ℓ(s₁²)²`,

      3 R₃ ≥ 1 − 1/(k−2) + (2k−3)/(k−2) · c₀ ,   c₀ ≥ −1/(k−1).            (★)

  Hence `3R₃ ≥ 1 − (3k−4)/((k−1)(k−2))`. The paper takes `k = 20` (`B₄₀`). The bound
  `R₃ > 1/4`, i.e. `ℓ((s₁s₂)³)/(3ℓ(s₁²)) > 1/2`, already holds for `k ≥ 14` (`B₂₈`):
  `(3k−4)/((k−1)(k−2)) < 1/4` iff `k² − 15k + 18 > 0` (checked in
  `scripts/braid_cat0/artin_check.py`). No injectivity and no cocompactness of the braid
  subgroup is needed. Only the ambient action matters.
- **(B) Prop. 4.1 (six sectors).** There is no geometric action **of `T` itself** in which all
  three pairs `(u, v) ∈ {(a,b), (b,c), (c,a)}` have `ℓ(z_{uv})/(3ℓ(u²)) > 1/2`. The proof needs
  a geometric action of `T`. It uses Švarc–Milnor orbit control for the word metric of `T`
  (Lemma 4.2), `R`-density of a `T`-orbit, and the presentation complex of `T` (§§5–6).
- **(C) §7 (assembly).** Two extra generators `d, e` make `T = C_G(d) ∩ C_G(e)`
  (Lemma 7.4). A centralizer of finitely many elements acts geometrically on a closed convex
  subspace (an intersection of displacement sublevel sets), with the ambient stable lengths. So
  (A), applied in `G`, produces the hypothesis of (B) for `T`.

### 1.2 What happens inside `Bₙ`

`T` sits in `B₄ ⊂ Bₙ` as the annular braid group: `a = σ₂`, `b = σ₃`,
`c = σ₁² (σ₂σ₃σ₂⁻¹) σ₁⁻²` (half-twists on the three arcs of a triangle on the punctures
`2, 3, 4` around puncture `1`). The rotation `ρ = σ₁²σ₂σ₃` conjugates `a ↦ b ↦ c ↦ a`, and
`ρ³ = Δ₄²`. All of this is checked with the faithful Artin action of `B₄` on the free group `F₄`
in `scripts/braid_cat0/artin_check.py`. That `T → B₄` is injective is Kent–Peifer, *A geometric
and algebraic description of annular braid groups*, IJAC 12 (2002), and Allcock, *Braid pictures
for Artin groups*, Trans. AMS 354 (2002). Injectivity is not needed below.

**(A) holds in `Bₙ` for `n ≥ 29`.** `(a, b) = (σ₂, σ₃)` extends to `σ₂, …, σ₂₈`, and the other
two pairs are conjugate to it by `ρ, ρ² ∈ B₄`.

**(C) fails.** Two observations.

1. *`T` is not a centralizer in `Bₙ`, nor in `Bₙ/Z(Bₙ)`.* An element commuting with the
   half-twists `a, b, c` fixes the three arcs of the triangle. Hence it preserves the disk
   they bound and the 4-punctured disk around it, and by the Alexander method it commutes with
   `σ₁` as well. (Standard facts: `f H_α f⁻¹ = H_{f(α)}`, a half-twist `H_α` determines the arc
   `α`, and the Alexander method; Farb–Margalit, *A primer on mapping class groups*, Ch. 9 and
   §2.3.) So `C(T) = C(B₄)`, and every centralizer `C(S) ⊇ T` also contains `B₄ ∋ Δ₄², ρ`.
   The same holds modulo the center. In `Bₙ/⟨Δₙ²⟩`, centralizers are images of centralizers,
   because `gsg⁻¹ = sΔₙ^{2j}` forces `j = 0` by the exponent sum. So the device of (C) never
   isolates `T`. At best it gives a group containing `T × ⟨Δ₄²⟩` with finite index in a
   factor (`⟨T, ρ⟩ = ⟨σ₁², σ₂, σ₃⟩`, index 4 in `B₄`).
2. *Splitting off the extra center costs exactly what (A) gains.* Suppose a subgroup containing
   `T × ⟨z⟩`, `z = Δ₄²`, acts geometrically on a convex `Y`. To get a geometric action of `T`,
   one must pass to `Min(z) = Y′ × ℝ` (Bridson–Haefliger II.6.8) and let `T` act on `Y′`. The
   lengths there are `ℓ′(g)² = ℓ(g)² − χ(g)²`, where `χ(g) = ⟨g, z⟩/ℓ(z)` is the centralizer
   character (OpenAI, Lemma 2.4). In the notation of OpenAI Lemma 3.2 (`Z_r`, `N_r = r(r−1)/2`,
   `R_r = ℓ(Z_r)²/(N_r² ℓ(s₁²)²)`), `z = Z₄`, and (3.2) gives `⟨u², z⟩ = ℓ(z)²/6` for every
   generator `u` of `T` (conjugates of `σ₂` by elements of `B₄`, which commute with `z`). A short
   computation with `χ(u²) = ℓ(z)/6` and `χ((uv)³) = ℓ(z)/2` gives, on `Y′`,

       ( ℓ′((uv)³) / (3 ℓ′(u²)) )²  =  (R₃ − R₄) / (1 − R₄),
       and, by (3.4) with r = 4,  6R₄ = 6R₃ − 1 + c₀.

   So the hypothesis of (B) on `Y′` is `(R₃ − R₄)/(1 − R₄) > 1/4`, which is equivalent to
   **`R₃ > (1 + c₀)/2`**. But (★) only gives `R₃ ≥ L(c₀)`, and

       L(c₀) < (1 + c₀)/2   ⟺   k·c₀ < k   ⟺   c₀ < 1,

   which always holds: `c₀ = 1` would mean `ℓ(s₁²s₃⁻²) = 0`, so `s₁²s₃⁻²` would have finite
   order, impossible in the torsion-free group `Bₙ`. Letting `k → ∞` does not help, since the
   inequality is independent of `k`. Other central directions of the centralizer (the
   complementary strands) can only lower the projected ratio further.

So, inside braid groups, the length calculus of §3 never produces the input that §§4–6 need for
a geometric action of `T`. The paper's own setup is consistent with this: it lists `B_n`,
`n ≤ 7`, as known positive cases, and it needs the free-product structure of
Definition 7.1 to keep the `B₄₀` blocks from constraining a common center. We found no other
subgroup of `Bₙ` that could play the role of `⟨d, e⟩`. The search was over centralizers, which
are the only subgroups for which the paper's cocompactness argument is available. Since the
obstruction is not available, we proceed with the positive route (Jeong's criterion) below.

---

## 2. Jeong's chain criterion in Lean

Files under `MathlibStaging/GroupTheory/Braid/`.

### 2.1 Encoding (J1)

- `NoncrossingPartition.lean`. Points are `0, …, n−1` (Jeong's `1, …, n` shifted by one; all
  cyclic notions are unaffected). A set partition is encoded by its *block-minimum sequence*
  (`aᵢ` = least element of the block of `i`). `setPartitions n` enumerates all of them, and
  `mem_setPartitions` proves this is complete. Subsets are bitmasks. Definitions, each with a
  reference to Jeong §2.3 / §2.6 or HKS §3.6:
  - refinement `le`, computed as inclusion of the relation masks (`le_iff` proves it equals
    "`i ∼_P j ⇒ i ∼_Q j`"), and `lt`;
  - crossing blocks `blocksCross` (literally: disjoint, with `σ₁ < τ₁ < σ₂ < τ₂` or
    `τ₁ < σ₁ < τ₂ < σ₂`), crossing partitions `crosses` (`P ∦ Q`), `isNoncrossing`;
  - `nc n` (`NCₙ`) and `ncInner n` (Jeong's `𝒩𝒞𝒫ₙ`, without bottom and top), `rank`;
  - `isConsecutive`, `isUniversal` (exactly one block, and it is consecutive);
  - the duality `dual` (Kreweras complement, following Jeong's description with
    `i_{j+1} = π⁻¹(i_j + 1)`).
  - Sanity checks by `decide +kernel`: `|setPartitions n| = Bell(n)` and `|NCₙ| = Catalan(n)`
    for `n ≤ 6`. For `n = 7` the list of 427 elements of `𝒩𝒞𝒫₇` is pinned by
    `Braid.Jeong.Check.Data7.ncInner_eq` (which proves `(ncInner 7 == elems) = true`), so `|NC₇| = 429 = Catalan(7)`.
- `JeongCriterion.lean`. Chains (`IsChain`: nonempty, strictly increasing, in `𝒩𝒞𝒫ₙ`), maximal
  chains (`IsMaximalChain`: no element of `𝒩𝒞𝒫ₙ` can be added), and Jeong's Conditions I–IV of
  §2.7: `condI` (the corank contains consecutive integers), `condII` (a non-universal element),
  `condIII` (two crossing elements in a common gap), `CondIV` (a maximal chain `C` with
  `F'_i ∩ C'_i = ∅`, where `F_i` is the smallest block containing `i` and
  `F'_i = F_i ∩ {i−1, i+1}`). `dualChain`, and `Criterion n`: *no chain `F` such that `F` and
  `F*` satisfy I–IV* (the conclusion of Jeong's Theorem 5, the hypothesis-side of his
  Theorem 12).

### 2.2 The verified checker

`JeongCheck.lean` defines a certificate format `Check.Data`, with per-element tables (relation
mask, rank, blocks, universality, indices below and above, dual), a crossing table for pairs of
blocks, and a list `mins` of minimal vectors `(C'_i)_i` of maximal chains. It proves
`Data.criterion_of_slices`: if `Data.Valid` (all tables match the definitions) and the
per-chain check succeeds on all chains, then `Criterion n`. The chain check uses *necessary*
forms of III and IV: III is evaluated gap by gap from the tables, and IV through `mins`.
`saturated_of_maximal` proves from the tables that every maximal chain has ranks
`1, 2, …, n−2`, and the depth-first search verifies for each such chain that it dominates an
element of `mins`. All kernel computations are `decide +kernel`. No `native_decide`.

### 2.3 `n = 7` (J2): the criterion holds

`Braid.Jeong.criterion_seven : Criterion 7` (`Jeong7.lean`). This is Jeong's Theorem 5, which he
checked "by inspection". Here all 85 099 chains of `𝒩𝒞𝒫₇` are checked. Observation from the
search: for `n = 7` **no** chain satisfies I–IV at all, so the dual is never needed. Of the
85 099 chains, 72 667 fail I, 392 fail II, 4 410 fail IV (in its necessary form), and the other
7 630 fail III.

### 2.4 `n = 8` (J3): the criterion fails

`Braid.Jeong.not_criterion_eight : ¬ Criterion 8` (`Jeong8.lean`), with explicit witnesses for the
chain `F = {1234|5678}` (rank 6), whose dual is `F* = {48}` (rank 1). The same file checks
Jeong's own example `{12|34|56|78}` (dual `{2468}`), which he gives in a commented-out
"Future direction" paragraph of the LaTeX source of arXiv:2009.09350v1. That paragraph claims
Conditions I–IV only for `F = {12|34|56|78}`, not for its dual `F*`, and it is absent from the
compiled paper.

Exact list (Python, `scripts/braid_cat0/run_both.py 8`, a brute-force implementation of the
literal definitions): of the 1 892 052 chains of `𝒩𝒞𝒫₈`, **22 268** chains `F` have both `F`
and `F*` satisfying I–IV. This is also exactly the number of chains satisfying I–IV, so the
set is closed under duality. They form **802 orbits** under the dihedral group `D₈` (order 16)
and duality (16 of length 1, 157 of length 2, 374 of length 3, 255 of length 4). The orbit
representatives are in `scripts/braid_cat0/failing8_orbits.txt`. `analyze8.py` writes all 22 268
chains to `failing8_all.txt` (not committed, 0.5 MB). The Lean statement covers the two
witnesses above. The full count is computed in Python only.

**What the failures tell us.** The criterion is only sufficient, so a failing chain is a
*candidate* turning face, not a short geodesic loop. Two observations:

1. Jeong's Condition IV is a convenient sufficient test for the shortcut of HKS, Lemmas
   3.36–3.37: a pair of opposite universal vertices `v, w` such that `F ∪ {v, w}` and
   `C ∪ {v, w}` each lie in an apartment, for every chamber `C`. It only uses the pairs
   `v = {i, i±1}`, `w = {i}ᶜ` of HKS Lemma 3.35. Testing the shortcut directly, with all
   48 pairs of opposite universal vertices (two consecutive arcs covering the circle and
   sharing one point) and all 7 752 apartments (non-crossing spanning trees)
   (`scripts/braid_cat0/shortcut.py`), removes 5 056 of the 22 268 chains. **17 212 remain**,
   so the HKS/Jeong shortcut argument cannot settle `n = 8` even in its sharpest form.
2. Whether any of them is a genuine obstruction, i.e. a turning face of an actual locally
   geodesic loop of length `< 2π` in the 5-dimensional link, is not decided here. That would
   need a search for short closed local geodesics, which is a continuous problem, not a finite
   chain condition. **So `B₈` remains open.** A natural next step is to strengthen
   Conditions I–IV by further necessary conditions on turning faces (for instance HKS
   Lemma 3.15 applied to the actual faces `E±` around the turning point, rather than to an
   arbitrary crossing pair in a gap), then rerun the search on the 17 212 survivors.

### 2.5 The implication (J4): cited, not proved

`CATZero.lean`: `Braid.CATZeroRoute` is a structure with two uninterpreted predicates (diagonal
link CAT(1), `Bₙ` CAT(0)) and three fields for the cited statements: Jeong Theorem 12
(contrapositive), HKS/Brady–McCammond for `3 ≤ m ≤ 6`, and Brady–McCammond Prop. 8.3. It is
used as an argument, not as an axiom. `CATZeroRoute.catZero_seven` derives "`B₇` is CAT(0)" from
these citations and the kernel-checked `criterion_seven`. Nothing about CAT(κ) geometry is
formalized.

## 3. Certificate sizes and build times

Measured in the task sandbox (12 GB memory limit, 2 CPUs), each module built alone with
`lake build`. All kernel checks are `decide +kernel`.

| module | content | build time |
|---|---|---|
| `Jeong7Data` | 427 elements, per-element tables, crossing table (`2¹⁴` bits), 231 minimal vectors; 106 KB | 12 s |
| `Jeong7Tables1` | `ncInner 7 = elems` (enumerates all 5 040 sequences), per-element data | ≈ 2 min |
| `Jeong7Tables2` | below/above lists, rank facts, crossing table | ≈ 1 min |
| `Jeong7Search0`–`6` | 35 slices of the 6 468 pairs `(x, y)`, about 2 500 chains each | 50–120 s each |
| `Jeong7` | singleton chains, assembly, `criterion_seven` | 50 s |
| `Jeong8` | two chains and their duals, 4 maximality checks (24 prefixes each) | ≈ 7.5 min |

Total for `n = 7`: about 12 minutes. Memory: the kernel keeps its caches for the whole of a
declaration, at roughly 1 MB per checked chain. So one `decide` over all 85 099 chains exceeds
12 GB, and the search is split into slices (`Check.SliceChecks`, `Data.criterion_of_slices`).
For the same reason, a single `maximalCheck 8` runs out of memory, and it is split by the first
four entries of the sequence (`maximalCheck_of_from`). Build the modules one at a time. The
axioms of `criterion_seven`, `not_criterion_eight` and `CATZeroRoute.catZero_seven` are pinned
to `[propext, Classical.choice, Quot.sound]` in `JeongExamples.lean`.

## 4. Summary

- **Step 0:** the OpenAI Artin obstruction does not transfer to braid groups (§1). No `n`.
- **`n = 7`:** Jeong's criterion holds, kernel-checked (`Braid.Jeong.criterion_seven`). With the
  cited Theorem 12 and Brady–McCammond / HKS this gives `B₇` CAT(0)
  (`Braid.CATZeroRoute.catZero_seven`; the geometric statements are hypotheses).
- **`n = 8`:** Jeong's criterion fails, kernel-checked (`Braid.Jeong.not_criterion_eight`). There
  are exactly 22 268 failing chains (802 orbits), computed in Python. 17 212 of them also
  survive the sharper HKS shortcut test. **Whether `B₈` is CAT(0) remains open.**
