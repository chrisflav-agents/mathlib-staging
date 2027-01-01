# Blueprint: Lewis's Hurwitz conjecture for the Coxeter group H₄

Goal: a machine-checked proof of Lewis's conjecture on reflection factorizations for the finite
Coxeter group of type H₄ (the symmetry group of the 600-cell, order 14400, 60 reflections in one
conjugacy class). This continues `blueprint/schwer-lewis-h3.md` (notation, §0–§3) and
`blueprint/schwer-lewis-f4.md` (the checker up to conjugation), and is part of the survey
`blueprint/schwer.md` (R-C1).

**Status: done.** `CoxeterMatrix.H₄.lewisConjecture` proves the conjecture for every Coxeter
system of type `CoxeterMatrix.H₄`, for all reflection subgroups and all lengths. It is sorry-free
and uses only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`; pinned by
`#guard_msgs` in `H4/LewisExamples.lean`). All finite computations are checked by the kernel
(`decide +kernel` on Boolean checkers proved correct once); there is no `native_decide`.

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
certificates. Total roughly 10–20 minutes, split into files of a few minutes each (measured: about 9
minutes, §4 H4).

---

## 3. Generic factoring

**G1. Coset models** (`MathlibStaging/GroupTheory/Coxeter/CosetModel.lean`). A
`CoxeterMatrix.CosetModel M` consists of normal words `pw h` of a parabolic subgroup `P` with
rewriting certificates for right multiplication by its simple reflections, words `cw c` of
representatives of the cosets `P c` with certificates turning `cw c ++ [j]` into `cw c'` or
`[k] ++ cw c'` (`k` a letter of `P`; Deodhar's lemma for minimal coset representatives), and a
permutation representation satisfying the Coxeter relations, with a point `x₀` fixed by `P`,
distinct points `(cw c)⁻¹ x₀` and base points separating the elements of `P`. The checks form
`CosetModel.Valid`; from them, for every `cs : CoxeterSystem M W`: `exists_elem_eq` (every element
is `pw h * cw c`), `finite`, `card_le` (at most `np * nc` elements), `perm_injective` (`cs.lift`
is faithful). — new — **staging**.

**G2. The checker by orbit counting**
(`MathlibStaging/GroupTheory/Hurwitz/OrbitCertificate.lean`). For a group `G` with involutions
`ρ k` (`k < n`), a homomorphism `φ : G →* Perm (Fin d)`, the tables `cj` (conjugation in `T`) and
`rp` (the permutations `φ (ρ k)`), and `|G| ≤ N` (`Hurwitz.OrbitCertificate.Data.IsModel`):

- *Invariants.* `inv v = (v.prod, closure v, oddSet v)`, where `oddSet v` is the set of elements
  whose class has an odd number of entries; `G` acts on invariants by conjugation
  (`Hurwitz.OrbitCertificate.Invt`), `inv (conj a v) = a • inv v` (`inv_conj`) and
  `SameInv v v' ↔ inv v = inv v'` (`sameInv_iff`).
- *Subgroups.* For a representative `w`, the mask of `T ∩ closure w`: the lower bound by orbits
  under conjugation by the entries (as for H₃, F₄), the upper bound without any element table
  (`testBit_of_mem_closure`): a set of codes of tuples of points containing a base tuple and
  closed under the generators, not containing the images of the base tuple under the other
  elements of `T`. The classes and the odd classes are described by masks as for F₄
  (`mk_eq_mk_iff_testBit`, `mem_oddSet_iff`).
- *Orbit key* (`keyAbs`): the images of the base points under the product, and the masks of `T`
  in the subgroup and in the odd classes. For the conjugate by the product of a word `u` in `T`
  it is computed from `u` alone (`key_eq`): the conjugated masks sparsely from the listed
  elements of `T ∩ H` (or `T` itself if `H` contains all of `T`), the product from the
  permutation of `w.prod` (`pcode`, checked once per representative).
- *Counting* (`stabilizer_eq_of_card`): if `E ≤ Stab x` contains `s` distinct elements and `o`
  elements `a` have distinct `a • x`, and `s * o ≥ N ≥ |G|`, then `E = Stab x` and the `a • x`
  form the orbit (orbit–stabilizer theorem, `MulAction.index_stabilizer`). Here
  `E = equivStab w = {a | conj a w ∼ₕ w}`, the `s` elements are products of the stabilizer
  generators with strictly increasing images of the base points, the `o` elements are the
  transversal with strictly increasing orbit keys. If the stabilizer generators contain the
  simple reflections, `E = ⊤` directly.
- *Canonical keys* (`checkRep_spec`): the least orbit key in the orbit is the key of the first
  element of the transversal; distinct representatives have distinct canonical keys
  (`checkCanon`), so no two of them have conjugates with the same invariants, and a conjugate of
  a representative with its invariants is Hurwitz equivalent to it. With the table this gives
  Lewis's conjecture (`Hurwitz.OrbitCertificate.Data.lewisConjecture`, via
  `Hurwitz.lewisConjecture_of_conj_table`). — new — **staging**.

---

## 4. H₄

**H1. The model** (`H4/ModelData.lean`, `H4/Model.lean`). The parabolic subgroup
`⟨s₁, s₂, s₃⟩` of type H₃ (120 normal words, 360 certificates with 576 steps), its 120 minimal
coset representatives (words of length ≤ 45; 480 certificates with 3328 steps), the root `0`
fixed by the parabolic subgroup, the base roots `0, 2, 8`. `CoxeterMatrix.H₄.finite`,
`CoxeterMatrix.H₄.card_le` (at most 14400 elements), `CoxeterMatrix.H₄.perm_injective`. The
liftability of the four permutations of the 120 roots is checked by `decide +kernel`. Build
time about 15 s. — **staging**.

**H2. Reflections** (`H4/Basic.lean`). The 60 reflections `refl cs k = x * s i * x⁻¹` along a
tree (words of length ≤ 22): the table `rpN` of their permutations of the roots is checked along
the tree (`rpN_eq`), the conjugation by simple reflections with full permutations, the general
conjugation table `cjN` on the base roots only, using that the reflections are separated by the
images of the base roots (`sig_nodup`). `CoxeterMatrix.H₄.isReflection_iff`,
`CoxeterMatrix.H₄.refl_cj`. Build time about 7 s. — **staging**.

**H3. The certificate** (`H4/HurwitzData.lean`, `H4/TableData.lean`, `H4/Certificate.lean`).
20 subgroups, 137 representatives with 487 stabilizer generators (2543 moves), 11606 stabilizer
elements, transversals with 84241 elements, 8220 table entries (151511 moves).
`CoxeterMatrix.H₄.isModel`. — **staging**.

**H4. Kernel checks** (`H4/Reps0.lean`–`H4/Reps3.lean`, `H4/Rows0.lean`–`H4/Rows3.lean`,
`H4/Lewis.lean`). One `decide +kernel` theorem per representative and per row of the table.
Build times (`lake build`, this machine): the representatives 85–105 s per
file (about 6.5 minutes together), the table rows about 20 s per file, the model 15 s, the
reflections 7 s, the certificate and the subgroups 9 s; peak memory 2.4 GB per file. So the
whole H₄ proof checks in about 9 minutes, well within the budget of §2. — **staging**.

**Theorem.** `CoxeterMatrix.H₄.lewisConjecture` and `CoxeterMatrix.H₄.hurwitzEquiv_iff`, for
every Coxeter system of type H₄, sorry-free, axioms pinned in `H4/LewisExamples.lean`.

---

## 5. Next steps

- **E₆** (order 51840, 36 reflections in one class). **Done**, see `blueprint/schwer-lewis-e6.md`
  (with a nested coset model). The checker of G2 applies unchanged; only
  the reflections and their conjugation are tabulated. The coset model of G1 needs a parabolic
  subgroup of type D₅ or A₅ (index 27 or 72) whose own model is again a coset model (nested) or a
  finite model. The key search of `scripts/lewis_h4` works up to conjugation and scales with
  the number of orbits, not of keys; the table search is the expensive part (composition of
  entries of shorter representatives, as for H₄).
- **E₇, E₈** (orders 2903040 and 696729600): a transversal per orbit is still linear in the
  orbit size; the route is Wegener's reduction (`Hurwitz.equiv_of_forall_count_le`) with a proof
  of the normal form (NF), or an orbit counting argument that does not list the orbit.
- **Upstreaming**: `Coxeter/CosetModel.lean` and `Hurwitz/OrbitCertificate.lean` are
  independent of the data.
