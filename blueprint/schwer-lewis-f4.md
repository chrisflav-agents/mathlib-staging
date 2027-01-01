# Blueprint: Lewis's Hurwitz conjecture for the Coxeter group F₄

Goal: a machine-checked proof of Lewis's conjecture on reflection factorizations for the finite
Coxeter group of type F₄ (the symmetry group of the 24-cell, order 1152, 24 reflections in two
conjugacy classes of 12). This continues `blueprint/schwer-lewis-h3.md`, whose notation (§0–§3)
is used here, and is part of the survey `blueprint/schwer.md` (R-C1).

**Status: done.** `CoxeterMatrix.F₄.lewisConjecture` proves the conjecture for every Coxeter
system of type `CoxeterMatrix.F₄`, for all reflection subgroups and all lengths. It is sorry-free
and uses only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`; pinned by
`#guard_msgs` in `F4/LewisExamples.lean`). All finite computations are checked by the kernel
(`decide +kernel` on Boolean checkers proved correct once); there is no `native_decide`.

Status legend: **staging** (in this repository, with the declaration name), **mathlib**,
**missing**.

---

## 0. Literature check

arXiv was checked again on 2027-01-01 (the listing of P. Wegener; searches for "Lewis
conjecture", "reflection factorizations", "Hurwitz equivalence", "Hurwitz action", and
"Hurwitz" together with "reflection", "Coxeter" or "factorizations"). No preprint settles F₄, H₄,
E₆, E₇ or E₈. The most recent related preprints are Wegener 2608.26808 (the Hurwitz action in the
affine symmetric group), 2609.27060 (types B and D) and 2610.19755 (prefixes of Coxeter
elements), Melliti 2610.32761 (restricted Hurwitz action), Boyd–Dougherty–McCammond–Morris-Wright
2612.30982 (pure Hurwitz action) and Hosoo–Wada 2611.23821 (quandles of order ≤ 4); none of them
treats Lewis's conjecture in the exceptional types.

**Theorem (this project).** Lewis's conjecture holds for the Coxeter group of type F₄.

```lean
theorem CoxeterMatrix.F₄.lewisConjecture {W : Type*} [Group W]
    (cs : CoxeterSystem CoxeterMatrix.F₄ W) :
    Hurwitz.LewisConjecture {t | cs.IsReflection t}
```

and `CoxeterMatrix.F₄.hurwitzEquiv_iff`, spelled out as for H₃.

---

## 1. Size analysis (Python, `scripts/lewis_f4/`)

**S1. Realizable and minimal keys.** A *key* of a tuple of reflections is (product, generated
subgroup `H`, numbers of entries in each `H`-class). The keys of all tuples of length ≤ 14 are
computed by appending one reflection at a time (`keys.py`). There are 637 reflection subgroups. A
key is *minimal* if removing a pair (two entries of one class) gives no realizable key
(`minimal.py`). Under Lewis's conjecture the minimal keys are exactly the pair-free Hurwitz
orbits, i.e. the normal forms of the H₃ method. There are **15617** minimal keys, of lengths
0–8 (1, 24, 232, 1152, 3140, 4800, 4094, 1824, 350), none of lengths 9–14.

**S2. Two minimal count vectors.** For 16 keys `(p, W, parities)` there are two minimal count
vectors, `(2, 4)` and `(4, 2)` (long, short): these `p` form one conjugacy class. So, unlike H₃,
the normal forms are **not** determined by product, subgroup and parities. The checker must join
the two normal forms: `w ++ [r_long, r_long] ∼ w' ++ [r_short, r_short]`.

**S3. Conjugation.** The minimal keys form **325** orbits under simultaneous conjugation
(`conjorbits.py`); the stabilizers have 22958 elements in total.

**Decision.** The naive table of the H₃ checker would have 15617 × 24 ≈ 375000 entries (70 times
H₃, whose 5565 entries take about a minute). The table up to conjugation has 325 × 24 = 7800
entries. So the conjugation-reduced checker of §3 was implemented.

---

## 2. Generic factoring

**G1. Finite models of Coxeter groups.** `CoxeterMatrix.FiniteModel M`: normal words, a
multiplication table by simple reflections, rewriting certificates (cancellations and braid
relations), a permutation representation satisfying the Coxeter relations (`liftable`), the
permutations of the elements and the reflections with conjugators. The checks form
`FiniteModel.Valid`; from them, for every `cs : CoxeterSystem M W`: `exists_elem_eq`,
`elem_injective` (via `cs.lift`), `mulIdx_spec`, `isReflection_iff`. The checks traverse the
lists in order and are chunked (`certs_of_chunks`, `codes_of_chunks`, `reflAll_of_chunks`), and
the distinctness of the permutation codes has a linear
certificate (`checkOrder`: an ordering of the elements with increasing keys and a covering mask;
`nodup_of_checkOrder`), since deciding `List.Nodup` for 1152 codes times out. — new — **staging**:
`MathlibStaging/GroupTheory/Coxeter/FiniteModel.lean`. H₃ (`CoxeterMatrix.H₃.model`) is an
instance; its theorem is unchanged.

**G2. Shared checker tables.** `Hurwitz.Certificate.Tables` (group, reflections, subgroups and
their classes, with the soundness lemmas) is split off from `Hurwitz.Certificate.Data`, which
extends it. — **staging**.

---

## 3. Normal forms up to conjugation

File `MathlibStaging/GroupTheory/Hurwitz/Conj.lean` (generic group theory).

**C1. Conjugation.** `Hurwitz.conj a l` conjugates every entry. It preserves Hurwitz equivalence
and transports the product, the generated subgroup and the class counts
(`count_classes_conj`, `classes_conj_eq_iff`). — **staging**.

**C2. Same invariants.** `Hurwitz.SameInv v v'`: same product, same subgroup `H`, same parities
of the `H`-class counts; invariant under conjugation and implied by Hurwitz equivalence.
— **staging**.

**C3. Compatible normal forms.** `Hurwitz.Compatible T v v'`: `v ++ pairs ps ∼ v' ++ pairs ps'`
whenever both sides have the same class multiset. Equivalent lists are compatible
(`compatible_of_equiv`); compatibility is symmetric, transported by conjugation and by Hurwitz
equivalence. **Join lemma** (`compatible_of_join`): if `u ++ pairs x ∼ u' ++ pairs y` where both
sides have, in every class, the larger of the counts of `u` and `u'`, then `u` and `u'` are
compatible. Proof: the extra pairs of any `ps` contain the classes of `x`; L4 rearranges. — new —
**staging**.

**C4. Lewis from compatible normal forms.** `lewisConjecture_of_compatible` (L6 plus C3) and
`lewisConjecture_of_conj_table`: it suffices to give representatives `R ∋ []`, for `w ∈ R, t ∈ T`
an equivalence `w ++ [t] ∼ conj a w' ++ pairs ps`, and compatibility of `w` and `conj a w'`
whenever `SameInv`. — new — **staging**.

**C5. The checker** (`MathlibStaging/GroupTheory/Hurwitz/ConjCertificate.lean`). In addition to
the tables of G2, `cjE e k` (conjugation of reflections by all elements). Data per
representative: subgroup, table row (target representative, conjugator, pairs, braid word),
stabilizer generators (words in `T` with braid words `w ∼ conj g w`), a transversal `A`, a
canonical key. The key of `conj g w` is `prodIdx + N·(mask of H + 2ⁿ·mask of the odd classes)`,
computed from masks so that it does not depend on an ordering of the classes (`keyOf`). Checks:

- `checkRep`: the normal-form check of H₃; the stabilizer braid words; the products
  `a · g_{u₁} ⋯ g_{uₘ}` (`a ∈ A`) cover the group (`cover`, a breadth-first search on a list
  frontier); only `a = 0` has the key of `w`; the canonical key is the minimum over `A`.
  Hence (`checkRep_spec`) every `conj g w` with the invariants of `w` is equivalent to `w`, and
  the canonical key is the minimum over the whole group.
- `keyOf_eq`: the key of a conjugate of a representative is determined by its invariants.
  Hence conjugates of representatives with the same invariants have the same canonical key
  (`canon_eq`).
- `checkJoins`: representatives with equal canonical keys are joined (C3); `[]` is a
  representative.
- `checkRows`: the table.

Soundness: `Hurwitz.ConjCertificate.Data.lewisConjecture`. — new — **staging**.

---

## 4. F₄

**F1. The model** (`F4/BasicData.lean`, `F4/Model.lean`, `F4/Basic.lean`). F₄ acts faithfully on
its 24 short roots `±2eᵢ`, `(±1, ±1, ±1, ±1)`; the simple roots `e₂ − e₃`, `e₃ − e₄`, `e₄`,
`(e₁ − e₂ − e₃ − e₄)/2` match `CoxeterMatrix.F₄`. 1152 normal words (breadth-first, longest of
length 24), 4608 rewriting certificates with 15336 steps (built as in the proof of Matsumoto's
theorem, `words.py`), 24 reflections. `CoxeterMatrix.F₄.exists_elem_eq`, `elem_injective`,
`isReflection_iff` for every Coxeter system of type F₄. — **staging**.

**F2. The certificate** (`F4/HurwitzData.lean`, `F4/Certificate.lean`). 41 reflection subgroups
(those generated by representatives), 325 representatives (closed under prefixes, lengths ≤ 8),
7800 table entries with 48710 braid moves (at most 28 per entry; bidirectional BFS, where a
few entries of the rows 295–324 are obtained by composing other entries, `compose.py`), 1188
stabilizer generators, transversals with 15617 elements in total, one join (representatives 184 and 225).
`CoxeterMatrix.F₄.isModel` checks the tables against F1. — **staging**.

**F3. Kernel checks** (`F4/Model.lean`, `F4/Basic.lean`, `F4/Certificate.lean`, `F4/Reps.lean`,
`F4/Lewis.lean`). A kernel evaluation step costs about 40 µs and every intermediate term is
cached, so two things matter: no random access `l.getD i` inside loops over all elements (the
model checks walk the lists in order, `FiniteModel.allIdx`), and no evaluation of the Coxeter
matrix `!![…]` through `Fin` inside loops (the model carries a table `mTab` of natural numbers,
checked once against `M`; this made the rewriting certificates about seven times faster). The
checks are split into chunks (144 elements of certificates, 96 elements of codes and reflections,
13 representatives, 25 table rows) and checked one at a time (`set_option Elab.async false`), so
that the peak memory stays near 5 GB. Build times: model and its checks about 2 minutes, the
tables of the certificate 46 s, the representatives about 5.5 minutes, the table rows and the
rest 52 s. — **staging**.

---

## 5. Next steps

- **H₄** (order 14400, 60 reflections in one class). The checker of §3 applies unchanged. Costs
  scale with the group order: the cover check per representative is linear in it (12 times F₄),
  `cjE` has 864000 entries, and the model needs 57600 rewriting certificates (12 times F₄, with
  longer normal words); the target lookup `words.getD (smul e i)` in the certificate check is
  still random access and should be replaced by an ordered traversal. The number of representatives up to
  conjugation is not known yet: the first step is the analogue of S1–S3 (the key search of
  `keys.py` with 60 reflections needs a faster implementation, and the count of reflection
  subgroups up to conjugation). Cheaper stabilizer checks would help: orbit–stabilizer counting
  (the key orbit has `N/|Stab|` elements) instead of a cover of the whole group.
- **E₆, E₇, E₈** (orders 51840, 2903040, 696729600). A complete table is out of reach even up
  to conjugation, and so is a model by normal words. The route is Wegener's reduction L5
  (`Hurwitz.equiv_of_forall_count_le`) with a proof of the normal form (NF), i.e. Wegener's
  Lemma 2.2 and Lewis–Reiner Cor. 1.4, together with a model of the Weyl groups by matrices
  rather than enumeration, and property (F) for the bounded lengths checked per conjugacy class
  of products.
- **Upstreaming**: `Hurwitz.lean`, `Hurwitz/Conj.lean` and `Coxeter/FiniteModel.lean` are
  independent of the data.
