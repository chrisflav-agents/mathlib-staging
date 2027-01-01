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
