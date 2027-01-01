# Blueprint: Lewis's Hurwitz conjecture for the Coxeter group E₆

Goal: a machine-checked proof of Lewis's conjecture on reflection factorizations for the finite
Coxeter group of type E₆ (the Weyl group of E₆, order 51840, 36 reflections in one conjugacy
class). This continues `blueprint/schwer-lewis-h4.md` (the orbit-counting checker and the coset
model) and is part of the survey `blueprint/schwer.md` (R-C1).

**Status: done.** `CoxeterMatrix.E₆.lewisConjecture` proves the conjecture for every Coxeter
system of type `CoxeterMatrix.E₆`, for all reflection subgroups and all lengths. It is sorry-free
and uses only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`; pinned by
`#guard_msgs` in `E6/LewisExamples.lean`). All finite computations are checked by the kernel
(`decide +kernel` on Boolean checkers proved correct once); there is no `native_decide`.

Status legend: **staging** (in this repository, with the declaration name), **mathlib**,
**missing**.

---

## 0. Literature check

arXiv was checked again on 2027-01-01 (API searches for "reflection factorizations", "Hurwitz
action" with "reflection" or "Coxeter", "Lewis's conjecture", and the papers of P. Wegener).
No preprint settles E₆, E₇ or E₈. The newest related preprints are Wegener 2608.26808 (affine
symmetric group), 2609.27060 (types B and D), 2610.19755 (prefixes of Coxeter elements), Melliti
2610.32761 (restricted Hurwitz action on cameral decompositions) and Boyd–Dougherty–McCammond–
Morris-Wright–Postel-Vinay–Soergel 2612.30982 (pure Hurwitz action); none of them treats Lewis's
conjecture in the exceptional types.

Wegener (2609.27060, Theorem 2.5) proves the conjecture for the types A, B, D and reduces it, for
an irreducible group of rank `n`, to property (F) for factorizations with class counts
`m_C ≤ b_C + n`, i.e. to a finite check (for E₆: lengths at most 12). He does not carry out this
check for the exceptional types. The computation below does not use his reduction: the table of
§1 S4 gives normal forms of factorizations of every length directly (as for H₃, F₄, H₄). It
agrees with it: the pair-free normal forms have length at most 12.

---

## 1. Size analysis (Python, `scripts/lewis_e6/`)

E₆ is modelled as permutations of its 72 roots, integer vectors in the basis of simple roots
(`model.py`; Bourbaki numbering as `CoxeterMatrix.E₆`: edges 0–2, 1–3, 2–3, 3–4, 4–5).

**S0. Reflection subgroups** (`subgroups.py`, 15 seconds). There are **5079** reflection
subgroups, in **21** conjugacy classes:

| type | reflections | order | classes | conjugates | normalizer |
|---|---|---|---|---|---|
| 1 | 0 | 1 | — | 1 | 51840 |
| A₁ | 1 | 2 | 1 | 36 | 1440 |
| A₁² | 2 | 4 | 1, 1 | 270 | 192 |
| A₁³ | 3 | 8 | 1, 1, 1 | 540 | 96 |
| A₂ | 3 | 6 | 3 | 120 | 432 |
| A₂A₁ | 4 | 12 | 3, 1 | 720 | 72 |
| A₁⁴ | 4 | 16 | 1, 1, 1, 1 | 135 | 384 |
| A₂A₁² | 5 | 24 | 3, 1, 1 | 1080 | 48 |
| A₂² | 6 | 36 | 3, 3 | 120 | 432 |
| A₃ | 6 | 24 | 6 | 270 | 192 |
| A₂²A₁ | 7 | 72 | 3, 1, 3 | 360 | 144 |
| A₃A₁ | 7 | 48 | 6, 1 | 540 | 96 |
| A₃A₁² | 8 | 96 | 6, 1, 1 | 270 | 192 |
| A₂³ | 9 | 216 | 3, 3, 3 | 40 | 1296 |
| A₄ | 10 | 120 | 10 | 216 | 240 |
| A₄A₁ | 11 | 240 | 10, 1 | 216 | 240 |
| D₄ | 12 | 192 | 12 | 45 | 1152 |
| A₅ | 15 | 720 | 15 | 36 | 1440 |
| A₅A₁ | 16 | 1440 | 15, 1 | 36 | 1440 |
| D₅ | 20 | 1920 | 20 | 27 | 1920 |
| E₆ | 36 | 51840 | 36 | 1 | 51840 |

**S1. Keys up to conjugation** (`canon.py`, `keys.py`, under a second; as for H₄). A *key* of a
tuple of reflections is (product, generated subgroup `H`, numbers of entries in each `H`-class).
Realizable keys up to conjugation, by length:

| length | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 24 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| orbits | 1 | 3 | 6 | 17 | 29 | 61 | 83 | 130 | 152 | 209 | 234 | 304 | 1243 |

**S2. Minimal keys** (`minimal.py`). A key is minimal if removing a pair gives no realizable
key; under Lewis's conjecture these are the pair-free Hurwitz orbits. Searching up to length 24
(twice Wegener's bound), there are **407953** minimal keys in **197** orbits under simultaneous
conjugation, of lengths 0–12:

| length | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| orbits | 1 | 1 | 3 | 5 | 14 | 21 | 38 | 37 | 38 | 19 | 13 | 4 | 3 |
| keys | 1 | 36 | 546 | 4500 | 21759 | 62784 | 107621 | 109728 | 67589 | 25956 | 6384 | 972 | 77 |

None of lengths 13–24. The 25 orbits with `H = W` are the 25 conjugacy classes of W(E₆). As for
H₄, **no** key `(p, H, parities)` has two minimal count vectors, so no joins are needed.

**S3. Stabilizers.** The stabilizers of the 197 orbits have 131060 elements in total. Two have
the whole group as stabilizer: the empty tuple and a pair-free factorization of the identity of
length 12 generating W. The other 195 have 27380 elements together (at most 1920 each); the
largest orbit has 10368 keys.

**S4. The table** (`solve.py`, `complete.py`). Representatives closed under prefixes exist. For
each of the 197 representatives `w` and each of the 36 reflections `t`, a braid word takes
`w ++ [t]` to a conjugate of a representative followed by pairs: 7092 entries, **388294** moves,
at most 821 per entry, 2502 entries with pairs. Bidirectional breadth-first search (as for H₄,
10⁵ and then 6·10⁶ states, 10 minutes) finds 6948 entries, with composition of entries of
shorter representatives. The last 144 entries (representatives of length 8–12) are found in
seconds by a new method (`normalize.py`): a breadth-first search from `w ++ [t]` until some
nearby tuple can be normalised by the process of `Hurwitz.exists_equiv_of_table` using only
known entries.

**S5. Stabilizer generators** (`stab2.py`). The normal form of `conj g w` is `conj h w` by some
braid word; conjugated by `g⁻¹`, the same braid word takes `w` to `conj (g⁻¹ h) w`. Together with
the normal forms of tuples near `w`, this gives elements of `E = {a | conj a w ∼ₕ w}` with
braid words; they generate the stabilizer in every case: 784 generators (at most 7 per
representative), 5837 moves. The breadth-first search used for H₄ did not finish for the long
representatives.

**Comparison with H₄.** 197 orbits (H₄: 137), 407953 transversal elements (84241), 4.7·10⁶ sparse
mask entries (7.6·10⁵), 388294 table moves (151511).

---

## 2. Kernel cost

Estimate from the H₄ measurements (`blueprint/schwer-lewis-h4.md` §2, §4 H4): about 4.6 ms per
transversal element for H₄, i.e. 30–60 minutes for the 407953 elements of E₆ (the subgroups and
odd classes to conjugate are larger, the words in the reflections longer: reflection length
at most 6 instead of 4), and about 0.5 ms per table move, i.e. 3 minutes. Measured on this machine
(`decide +kernel`, one theorem): the representative with the largest orbit (10368 transversal
elements, subgroup with 20 reflections) 60–100 s, i.e. 6–10 ms per element; the longest row of the
table (12089 moves) 4.5 s. This is within the budget (total < 2 h, each file < 15 min), so
the computation was carried out (§4).

---

## 3. Generic factoring

**G1. Nested coset models** (`MathlibStaging/GroupTheory/Coxeter/NestedCosetModel.lean`). For
E₆ even the largest parabolic subgroups (D₅, 1920 elements; A₅, 720) are too large for the
normal words of `CoxeterMatrix.CosetModel`, and D₅ fixes no root, so its cosets are not labelled
by roots. A `CoxeterMatrix.NestedCosetModel M` uses a chain of parabolic subgroups
`W = P_m ⊃ ⋯ ⊃ P_0 = 1` instead. Level `i` (`CoxeterMatrix.CosetLevel`) lists the letters of
`P_i`, words of the minimal representatives of the cosets `P_i c` in `P_{i+1}` with rewriting
certificates turning `cw c ++ [j]` (for `j` a letter of `P_{i+1}`) into `cw c'` or
`[k] ++ cw c'` with `k` a letter of `P_i` (Deodhar's lemma), and a point `x₀` of a permutation
representation fixed by `P_i` with distinct labels `(cw c)⁻¹ x₀`. The checks are Boolean
(`NestedCosetModel.checkChain`, `NestedCosetModel.Valid`). From them, for every
`cs : CoxeterSystem M W`: `exists_elem_eq` (every element is a product of coset
representatives, bottom level first), `finite`, `card_le` (at most `∏ nc` elements),
`perm_injective` (`cs.lift` is faithful; the point of the top level determines the last coset,
and so on). — new — **staging**.

**G2. Changes to the orbit checker** (`MathlibStaging/GroupTheory/Hurwitz/OrbitCertificate.lean`):

- the maximal number of moves of a braid word is the field `mfuel` of the certificate (default
  `256`, the former constant; E₆ uses `1024`);
- membership in the point set of a subgroup (`memPts`) is tested by the mask of codes if the
  base has at most two points, and by a search in the list otherwise. For E₆, no two roots
  separate a subgroup with at most 5 reflections from the other reflections (every three roots
  have a common orthogonal root), and the mask of codes of four roots would have 72⁴ bits.

---

## 4. E₆

**E1. The model** (`E6/ModelData.lean`, `E6/Model.lean`). The chain
`E₆ ⊃ A₅ ⊃ A₂ × A₂ ⊃ A₂ ⊃ A₁ ⊃ 1` of parabolic subgroups generated by the simple reflections
`{0, 2, 3, 4, 5}`, `{0, 2, 4, 5}`, `{0, 2}`, `{0}` (indices 72, 20, 6, 3, 2), found as the
cheapest chain with root labels by `chain.py`: the labelling roots are the highest root (fixed by
A₅) and simple roots. 564 coset certificates with 2688 steps, coset words of length at most 21.
`CoxeterMatrix.E₆.finite`, `CoxeterMatrix.E₆.card_le` (at most 51840 elements),
`CoxeterMatrix.E₆.perm_injective`. — **staging**.

**E2. Reflections** (`E6/Basic.lean`). As H₄'s `H4/Basic.lean`: the 36 reflections along a tree
(words of length ≤ 10), separated by the images of the roots `0, 1, 4`.
`CoxeterMatrix.E₆.isReflection_iff`, `CoxeterMatrix.E₆.refl_cj`. — **staging**.

**E3. The certificate** (`E6/HurwitzData*.lean`, `E6/TableData.lean`, `E6/Certificate.lean`).
40 subgroups (331 points), base roots `0, 1, 4, 2` for the orbit keys, 197 representatives with
784 stabilizer generators, 27380 stabilizer elements, transversals with 407953 elements, 7092
table entries. `CoxeterMatrix.E₆.isModel`, `CoxeterMatrix.E₆.checkSubs_eq`. — **staging**.

**E4. Kernel checks** (`E6/Reps0.lean`–`E6/Reps36.lean`, `E6/Rows0.lean`–`E6/Rows3.lean`,
`E6/Lewis.lean`). One `decide +kernel` theorem per representative and per row of the table; a
representative with more than 1024 transversal elements is checked by `checkRepCore` and
windows of 1024 elements (`checkRep_of_chunks`). A single kernel check uses about 1 MB of memory
per transversal element (12 GB for the largest orbit in one theorem), hence the windows, and
memory grows slowly with the number of theorems in a file, hence at most about 14000
transversal elements per file. Build times (`lake build`, this machine, five files in
parallel): the representatives 40–180 s per file (about 45 minutes of CPU time together), the
table rows 29–47 s per file, the model 12 s, the reflections 7 s, the certificate 9 s; peak
memory about 3 GB per file. — **staging**.

**Theorem.** `CoxeterMatrix.E₆.lewisConjecture` and `CoxeterMatrix.E₆.hurwitzEquiv_iff`, for
every Coxeter system of type E₆, sorry-free, axioms pinned in `E6/LewisExamples.lean`.

---

## 5. Next steps: E₇ and E₈

E₇ and E₈ (orders 2903040 and 696729600) are out of reach for this method: the transversals are
linear in the orbit sizes, which grow with the group (already 10368 for one E₆ orbit; the
number of minimal keys grows roughly with `|W|`), and the kernel needs about 8 ms per transversal
element. Routes:

- **Orbit counting without listing the orbit.** The checker needs `|E| · |orbit| ≥ |W|`, and
  lists the orbit only to bound its size from below. A lower bound by a transversal of a
  subgroup chain (the nested coset model gives one: the orbit of `x` under `W` is the union of
  the orbits of `P_{m-1}` on the `P_{m-1}`-translates) would replace the list of the orbit by
  lists for the levels, if the stabilizers at each level are certified as well.
- **Wegener's reduction.** `Hurwitz.equiv_of_forall_count_le` (L5 of
  `blueprint/schwer-lewis-h3.md`) reduces (F) to class counts at most `b_C + n` (E₇: length 14,
  E₈: 16), given the normal form (NF) of his Lemma 2.2 (`GenPrefix`, resting on Lewis–Reiner
  Cor. 1.4, itself a statement about all elements of `W`). The bounded check would still be a
  table as here; the gain is only that no normal form of arbitrary length is needed, which the
  table already provides. So this route does not reduce the cost below that of §4 unless (NF) is
  proved without enumeration.
- **Upstreaming**: `Coxeter/NestedCosetModel.lean`, `Coxeter/CosetModel.lean` and
  `Hurwitz/OrbitCertificate.lean` are independent of the data.
