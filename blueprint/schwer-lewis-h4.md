# Blueprint: Lewis's Hurwitz conjecture for the Coxeter group H₄

Goal: a machine-checked proof of Lewis's conjecture on reflection factorizations for the finite
Coxeter group of type H₄ (the symmetry group of the 600-cell, order 14400, 60 reflections in one
conjugacy class). This continues `blueprint/schwer-lewis-h3.md` (notation, §0–§3) and
`blueprint/schwer-lewis-f4.md` (the checker up to conjugation), and is part of the survey
`blueprint/schwer.md` (R-C1).

**Status: in progress.** The size analysis (§1) and the cost analysis (§2) are done; the
certificate search is done in Python (§1); the Lean checker of §3 is being implemented.

Status legend: **staging** (in this repository, with the declaration name), **mathlib**,
**missing**.

---

## 0. Literature check

arXiv was checked again on 2027-01-01 (searches for "Lewis conjecture", "reflection
factorizations", "Hurwitz action" together with "reflection" or "Coxeter", and the papers of
P. Wegener). No preprint settles H₄, E₆, E₇ or E₈. The most recent related preprints are the ones
listed in `blueprint/schwer-lewis-f4.md` §0 (Wegener 2608.26808, 2609.27060, 2610.19755; Melliti
2610.32761; Boyd–Dougherty–McCammond–Morris-Wright–Postel-Vinay–Soergel 2612.30982); none of them
treats Lewis's conjecture in the exceptional types. Wegener 2609.27060 reduces the conjecture for
the exceptional types to a finite problem, which is what the computation below solves for H₄.

---

## 1. Size analysis (Python, `scripts/lewis_h4/`)

H₄ is modelled as permutations of its 120 roots (the vertices of the 600-cell), see
`model.py` (simple roots matching `CoxeterMatrix.H₄`: m(0,1) = m(1,2) = 3, m(2,3) = 5).

**S0. Reflection subgroups** (`subgroups.py`, about 1 minute). There are **2760** reflection
subgroups, in **17** conjugacy classes:

| reflections | order | classes | conjugates | normalizer |
|---|---|---|---|---|
| 0 | 1 | — | 1 | 14400 |
| 1 | 2 | 1 | 60 | 240 |
| 2 | 4 | 1, 1 | 450 | 32 |
| 3 | 6 | 3 | 200 | 72 |
| 3 | 8 | 1, 1, 1 | 300 | 48 |
| 4 | 12 | 3, 1 | 600 | 24 |
| 4 | 16 | 1, 1, 1, 1 | 75 | 192 |
| 5 | 10 | 5 | 72 | 200 |
| 6 | 24 | 6 | 300 | 48 |
| 6 | 20 | 1, 5 | 360 | 40 |
| 6 | 36 | 3, 3 | 100 | 144 |
| 10 | 120 | 10 | 60 | 240 |
| 10 | 100 | 5, 5 | 36 | 400 |
| 12 | 192 | 12 | 25 | 576 |
| 15 | 120 | 15 | 60 | 240 |
| 16 | 240 | 15, 1 | 60 | 240 |
| 60 | 14400 | 60 | 1 | 14400 |

**S1. Keys up to conjugation** (`canon.py`, `keys.py`, under a second). A *key* of a tuple of
reflections is (product, generated subgroup `H`, numbers of entries in each `H`-class). Unlike
F₄'s `keys.py`, the search works directly on conjugation orbits of keys: a canonical form maps the
subgroup to the representative of its class (a conjugator for each of the 2760 subgroups), then
the product to the least element of its orbit under the normalizer, then the count vector to the
least one under the stabilizer of the product in the normalizer. Appending a reflection commutes
with conjugation, so appending all 60 reflections to one tuple per orbit reaches every orbit of
the next length. Realizable keys up to length 24: at most 557 orbits per length.

**S2. Minimal keys** (`minimal.py`). A key is minimal if removing a pair gives no realizable
key; under Lewis's conjecture these are the pair-free Hurwitz orbits. There are **84241** minimal
keys in **137** orbits under simultaneous conjugation, of lengths 0–8:

| length | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|---|
| orbits | 1 | 1 | 5 | 11 | 37 | 30 | 34 | 10 | 8 |
| keys | 1 | 60 | 1198 | 9240 | 25869 | 29520 | 14695 | 3300 | 358 |

None of lengths 9–24. In every subgroup class the minimal keys are exactly one per product and
parity class: the 34 orbits with `H = W` are the 34 conjugacy classes of H₄. Unlike F₄ (S2
there), **no** key `(p, H, parities)` has two minimal count vectors, so no joins are needed.

**S3. Stabilizers.** The stabilizers of the 137 orbits have 54806 elements in total; three have
the whole group as stabilizer (the empty tuple and two tuples of length 8 with central product),
the other 134 have 11606 elements together (at most 600 each).

**S4. The table** (`reps.py`, `table.py`, `solve.py`). Representatives closed under prefixes
exist (each is an earlier one with a reflection appended). For each representative `w` and each
of the 60 reflections `t`, a braid word takes `w ++ [t]` to a conjugate of a representative
followed by pairs. 8220 entries: a bidirectional breadth-first search (at most 10⁵ states, later
6·10⁶ for the last 29 entries) finds most of them; the others are obtained by composing entries
of shorter representatives (`solve.py`, as `compose.py` for F₄). Total **151511** moves, at most
146 per entry, 3742 pair entries. The search takes about 10 minutes in total.

For comparison, F₄: 325 orbits, 7800 entries, 48710 moves.

---

## 2. Kernel cost

Measured with `decide +kernel` on this machine (Lean 4, no `native_decide`):

| operation | cost |
|---|---|
| one iteration of `(List.range n).all` with a small arithmetic test | ≈ 55 µs |
| a lookup `(T >>> (14 * i)) % 2^14` in a 1.5 MB natural number `T` | ≈ 44 ms |
| a lookup in a balanced binary tree of 16384 leaves (depth 14) | ≈ 0.55 ms |

The cost of a shift grows with the size of the number, so the encoding of F₄'s tables (one
natural number per table) does not scale: F₄'s tables have 24 · 1152 entries, H₄'s 60 · 14400.

**The F₄ checker, unchanged, is not plausible for H₄.** Its model checks and tables need, for
all `e < 14400` and `k < 60`, the right multiplication `rm e k` and the conjugation `cjE e k`,
each checked by `mulIdx` (a product along a normal word of length up to 60):
2 · 864000 · ~30 ≈ 5 · 10⁷ table lookups, more than 7 hours even at 0.55 ms. The permutation codes
of the 14400 elements (lists of 120 values, composed by random access `getD`) cost about
14400 · 60 · 7200 ≈ 6 · 10⁹ steps. The cover check runs a breadth-first search over all 14400
elements for each of the 137 representatives. The rewriting certificates for all 57600 pairs
(element, generator) need random access to the target word.

**The design of §3 avoids every loop over all elements**: no table indexed by elements is
needed at all. Estimated cost (operations × 55–100 µs): table entries 151511 moves; stabilizer
generators (a few thousand moves); orbit keys of the transversals about 4.4 · 10⁶ lookups
(84241 elements: three root images of the conjugated product, and the conjugated masks of the
subgroup and the odd classes, computed sparsely from the ≤ 16 reflections of a proper subgroup,
759420 mask entries); stabilizer enumerations 11606 elements; a coset model with 480 rewriting
certificates. Total roughly 10–20 minutes, split into files of a few minutes each.

---

## 3. The checker (design)

Notation: `G` a group with `T = ρ '' [0, 60)`, `φ : G →* Perm (Fin 120)` (for a Coxeter system
of type H₄, `cs.lift` of the permutations of the roots), injective.

**M1. Coset model.** Instead of normal words for all 14400 elements, the right cosets of the
parabolic subgroup `P = ⟨s₁, s₂, s₃⟩` (of type H₃, with H₃'s normal words) and 120 coset
representatives with rewriting certificates `c ++ [j] → [k] ++ c'` or `c ++ [j] → c'` (Deodhar's
lemma), 480 in total. This bounds the group by 14400 elements. Injectivity: `P` fixes a root `x₀`
and the roots `φ(c)⁻¹ x₀` are distinct, and `φ` separates the 120 elements of `P` on three roots.

**M2. Orbits and stabilizers by counting.** For a representative `w` with invariants
`x = (w.prod, closure w, odd classes)`, the subgroup `E = {a | conj a w ∼ w}` lies in the
stabilizer of `x`. The certificate gives generators of `E` (reflection words with braid words),
`s` elements of `E` with distinct images of three base roots (so `|E| ≥ s`), and `o` elements `a`
(reflection words) with distinct orbit keys `F(a • x)`, so the orbit has at least `o` elements.
If `s · o ≥ 14400`, the orbit–stabilizer theorem gives `E = Stab x` and the transversal is
complete. The orbit key `F` is the images of three base roots under the conjugated product and
the masks of the conjugated subgroup and odd classes: a complete invariant, so the least key over
the transversal is a canonical key, and distinct canonical keys show that distinct
representatives are never conjugate with the same invariants (no joins are needed, S2).

**M3. Subgroups without elements.** `ρ k ∈ closure w ↔ k ∈ mask`: the image of a base pair of
roots under the subgroup is a set of pairs closed under the generators; a reflection outside the
mask moves the base pair outside this set.

**M4. Conjugation by reflection words.** Conjugators are words of length ≤ 4 in `T` (every
element of H₄ has reflection length ≤ 4), so conjugation uses only the 60 × 60 table `cj`.
