# Involution classes in infinite irreducible Coxeter groups of rank 4 and 5

This directory holds the computer search behind the following question from the paper below:
what is the largest number f(n) of conjugacy classes of involutions in an infinite irreducible Coxeter
group of rank n, for n = 4, 5, and which diagrams attain it?

Everything runs with `python3 -I` and the standard library, without network access.

## The formula

The source is A. Reimann (née Michael), Y. Santos Rêgo, P. Schwer, O. Varghese, *Involutions in Coxeter
groups*, Algebr. Represent. Theory 28 (2025), arXiv 2404.03283 (called C4 below). Their Thm 1.1 states

    cc₂(W_Γ) = Σ_k |π₀(Γ^k)|.

The k-odd graph Γ^k is defined as follows.
- **Vertices.** The k-subsets J of the vertex set such that every connected component of the induced
  diagram Γ_J has one of the types A₁, B_m (m ≥ 2), D_{2m} (m ≥ 2), E₇, E₈, F₄, H₃, H₄ or I₂(2m)
  (m ≥ 2, including G₂ = I₂(6)). These are the irreducible types whose longest element is central.
- **Edges.** J and K are joined when they are *odd-adjacent* (C4, Def. 3.3).

Unfolded, odd-adjacency says: J = Y ∪ {l} and K = Y ∪ {m}, the label m(l, m) is odd, and both l
and m commute with every element of Y. In C4's notation, l lies in the factor W_L ≅ (ℤ/2)^ℓ, which
commutes with the rest of L and with W_X, and similarly for m. Conversely, under these conditions
one can take L = {l}, M = {m} and X = Y.

`coxeter.py` implements this definition literally. `fast.py` is a bitmask version of the same
definition, and it agrees with `coxeter.py` on all 7⁶ rank-4 diagrams.

Sphericity and the types come from the classification of finite Coxeter groups, implemented in
`coxeter.connected_type`. `search.py crosscheck` compares it with positive definiteness of the
cosine matrix (−cos(π/m_ij)). There are no mismatches, over:
- every diagram of rank ≤ 4 with labels in {2, 3, 4, 5, 6, 7, ∞};
- every diagram of rank 5 with labels in {2, 3, 4, 5}.

Rank 5 with a label ≥ 6 needs no separate check. Such a connected diagram has a connected 3-vertex
subdiagram containing that edge. That subdiagram is not positive definite by the rank-3 check, so
neither is the whole diagram, and the type table rejects it too.

## Label reduction: why the labels {2, 3, 4, 5, 6, 7, ∞} suffice

Let ρ(m) = m for m ∈ {2, 3, 4, 5, ∞}, ρ(m) = 6 for even m ≥ 6 and ρ(m) = 7 for odd m ≥ 7. Replacing
every label m by ρ(m) preserves:

1. **The Coxeter graph** (edges are the labels ≠ 2), hence irreducibility and the components of
   every induced subdiagram. This holds because ρ(m) = 2 ⇔ m = 2.
2. **Parity and finiteness of each label**, hence odd-adjacency. This holds because ρ(m) is odd ⇔ m
   is odd, and ρ(m) = ∞ ⇔ m = ∞.
3. **For every connected diagram, whether it is spherical, and whether it has central type.**
   - Rank 1: there is nothing to check.
   - Rank 2 (I₂(m)): it is spherical ⇔ m ≠ ∞, and central ⇔ m is even and finite. Both conditions
     are preserved by (2).
   - Rank ≥ 3: every spherical connected diagram has all labels in {2, 3, 4, 5}, where ρ is the
     identity. If some label is ≥ 6, it stays ≥ 6 under ρ, so both diagrams are non-spherical.
     Otherwise the two diagrams are equal.

   Sphericity and central type of a reducible diagram are decided componentwise, so by (1) they are
   preserved as well.

So Γ and ρ(Γ) have the same vertex sets and the same edges in every k-odd graph. They also agree on
irreducibility and on finiteness of W. Hence the values of cc2Formula over infinite irreducible
rank-n diagrams are exactly the values over those with labels in {2, 3, 4, 5, 6, 7, ∞}. In the
results, "6" stands for any even m ≥ 6 and "7" for any odd m ≥ 7.

The blueprint also listed a separate "large even" label. It is not needed, because by (3) the
labels 6 and 8 behave identically.

The Lean file `MathlibStaging/GroupTheory/Coxeter/InvolutionClasses/LabelReduction.lean` proves
this reduction for its definition of `cc2Formula` (`CoxeterMatrix.cc2Formula_reduce`).

## Results

| n | f(n) | extremal S_n-orbits over the representative labels | file |
|---|---|---|---|
| 4 | **12** | 7 | `output/rank4.md` (also proved in Lean, see below) |
| 5 | **23** | 13 | `output/rank5.md` (upper bound computed only; lower bound proved in Lean) |

**Rank 4.** The extremal diagrams are:
- the affine diagram C̃₃, with labels 4–3–4 and terms 3 + 5 + 4;
- the paths on 4 vertices whose three labels are all even and finite (2p, 2q, 2r with p, q, r ≥ 2),
  with terms 4 + 6 + 2.

Over the representative labels there are 6 orbits of such paths, so 7 orbits in all.

**Rank 5.** There are 13 extremal orbits:
- 10 are the paths on 5 vertices with all labels even and finite, with terms 5 + 10 + 7 + 1.
- 3 further diagrams have terms 4 + 9 + 9 + 1:
  - the tree with edges 0–4 : 4, 1–4 : 4, 3–4 : 3, 2–3 : 4;
  - the diagram with edges 0–4 : 4, 3–4 : 3 and a triangle 1, 2, 3 with labels 1–2 : 4,
    1–3 : 4, 2–3 : 4;
  - the diagram with edges 0–4 : 4, 1–4 : 3 and a triangle 1, 2, 3 with labels 1–2 : 4,
    1–3 : 4, 2–3 : 6, where the 6 stands for any even label ≥ 6.

**A closed form?** For an all-even path on n vertices, no two subsets are odd-adjacent. A subset
is a vertex of some Γ^k exactly when its induced components are single vertices or edges. So for
such a path, cc2Formula equals T(n) − 1, where T(n) is the number of subsets of {1, …, n} with no
three consecutive elements. T satisfies the tribonacci recurrence T(n) = T(n−1) + T(n−2) + T(n−3),
with values 1, 2, 4, 7, 13, 24, 44, 81, … (OEIS A000073, shifted).

This gives f(3) = 6 = 2³ − 2 (C4), f(4) = 12 and f(5) = 23, all equal to T(n) − 1. **The pattern
does not continue**, though. `local_search.py` (random restarts plus hill climbing, not exhaustive)
finds:
- in rank 6, a diagram with cc2Formula = 45 > 43 = T(6) − 1: the C̃₄ path 4–3–3–4 with a leaf
  attached by a 4-edge at its middle vertex;
- in rank 7, a diagram with cc2Formula = 85 > 80 = T(7) − 1.

See `output/local_search.md`. The rank-5 extremal tree is the rank-5 member of the rank-6 family:
C̃₃ with a leaf attached by a 4-edge. So f(n) ≥ T(n) − 1 for all n ≥ 3, with strict inequality for
n = 6, 7. We have no conjecture for the exact growth.

For comparison, the largest value over *reducible* infinite rank-4 diagrams is 13, for example
A₁ ⊔ C̃₂. This matches the reducible example with 13 mentioned in C4.

## What is proved in Lean

The Lean files are in `MathlibStaging/GroupTheory/Coxeter/InvolutionClasses/`. For rank 4 the
result is machine-checked. The main theorems are `CoxeterMatrix.Rank4.cc2Formula_eq_twelve_iff`
and `CoxeterMatrix.Rank4.involutionClassCount_rank_four`. They say:
- every irreducible Coxeter matrix on 4 generators, with arbitrary labels, has `cc2Formula ≤ 12`;
- equality holds exactly for the 10 normal forms in `CoxeterMatrix.Rank4.extremal`, which are the
  7 orbits listed above;
- C̃₃ attains 12 and is not spherical.

The proof uses no `native_decide`. It reduces the labels, puts the diagram in a normal form under
relabelling, and then runs a checker. The checker has been proved correct once, and the kernel
runs it with `decide +kernel` on all 9786 normal forms (in 28 pieces).

For rank 5, Lean proves the lower bound: `CoxeterMatrix.evenPath_five_spec` in `EvenDiagrams.lean`
shows the all-even 5-path has cc2Formula = 23. The upper bound is only computed. A kernel check
along the same lines would need about 2.4 million normal forms. As a consistency check, `crosscheck5.py` compares `coxeter.py` with
`fast.py` on all top rank-5 orbits and on 30000 random rank-5 diagrams, with no mismatch.

## Errata for C4

C4 is Reimann, Santos Rêgo, Schwer and Varghese, Algebr. Represent. Theory 28 (2025); the arXiv v1 contains affine tables that the
published version replaces by closed formulas (Theorem 5.3). `search.py affine` (output in
`output/affine.md`) computes cc2Formula with C4's definitions and compares it with both.

Against the **published** Theorem 5.3, two values are wrong:

| type | cc2Formula here | published |
|---|---|---|
| C̃ₙ, n = 4, …, 9 | 21, 33, 49, 69, 94, 124 | 20, 30, 42, 56, 72, 90 (formula for n ≥ 4) |
| Ẽ₈ | 15 | 14 |

- The C̃ₙ values for n ≤ 9 are computed in `search.py affine`. They were also confirmed for C̃₃, B̃₄,
  C̃₄, C̃₅, B̃₅ by brute-force conjugacy classes of involutions in Q^∨ ⋊ W₀, and through
  Richardson–Deodhar classification of W-classes of J with w_J = −1.
- Ẽ₈ (rank 9): it is the Γ⁷ term that differs. Γ⁷ has the two vertices E₇ and D₆ × A₁, which are not
  conjugate, so that term is at least 2 where the published count uses 1.

The arXiv v1 tables additionally list C̃₃ = 11 and B̃₄ = 14, which contradict the paper's own formulas
(12 and 16) and are corrected in the journal version; v1 also has wrong entries for B̃₅ and beyond,
C̃₅ and beyond, and D̃₆. Here C̃₃ attains f(4) = 12.

The top term |π₀(Γ^{n−1})| can be checked without the k-odd graphs: the rank-(n−1) involutions of an
affine Weyl group W₀ ⋉ Q^∨ are the point reflections x ↦ −x + v, and their conjugacy classes are the
W₀-orbits on Q^∨ / 2Q^∨. For C̃_{n−1} this gives n classes, and for B̃_{n−1} (Q^∨ = D_{n−1}) the orbits are
computed by brute force; this gives 4, 4, 5 for C̃₃, B̃₄, C̃₄, matching the values here.

## Reproducing

All commands were run with `nice -n 19` on one core.

| command | time | output |
|---|---|---|
| `python3 -I search.py crosscheck` | 20 s | `output/crosscheck.json` |
| `python3 -I search.py rank4` | 10 s | `output/rank4.md`, `output/rank4_irreducible_orbits.json` |
| `python3 -I search.py rank5 I 4` for I = 0, …, 3 | 5–15 min each, two at a time | `output/rank5_chunk_*.json` |
| `python3 -I search.py merge5 4` | | `output/rank5.md`, `output/rank5_top_orbits.json` |
| `python3 -I search.py affine` | < 1 min | `output/affine.md` (includes C̃ₙ for n ≤ 9) |
| `python3 -I local_search.py 6 420 1` | 7 min | see `output/local_search.md` |
| `python3 -I crosscheck5.py 30000 7` | 3 min | prints the number of mismatches |

Rank 5 is enumerated as one-vertex extensions of the 5726 S₄-orbits of irreducible rank-4 diagrams
(13.7 million extensions). Every irreducible rank-5 diagram is reached: a spanning tree has a leaf,
and deleting it leaves an irreducible rank-4 diagram.
