# Certificate search for Lewis's conjecture in type E₆

These Python 3 scripts (standard library only, run with `python3 -I`, each in well under 8
minutes) found the data in `MathlibStaging/GroupTheory/Coxeter/E6/ModelData.lean`,
`.../E6/HurwitzData*.lean` and `.../E6/TableData.lean`. The Lean files check that data
independently, so the scripts are not part of the proof. Intermediate results are written as
`.pkl` files next to the scripts (not committed); the assembled certificate is committed as
`data/cert.json`. Most modules are those of `scripts/lewis_h4`, with E₆ in place of H₄.

Shared modules: `model.py` builds E₆ as permutations of its 72 roots (integer vectors in the
basis of simple roots, Bourbaki numbering as in `CoxeterMatrix.E₆`), `gen.py` the group tables
(cached in `tables.pkl`), `canon.py` canonical forms of keys under conjugation, `keys.py` the
invariants of tuples, `common.py` conjugation and braid moves, `normalize.py` normal forms of
arbitrary tuples from known table entries.

## Size analysis

1. `python3 -I subgroups.py` (about 15 seconds): the 5079 reflection subgroups, in 21 conjugacy
   classes.
2. `python3 -I keys.py 24`: the realizable keys (product, generated subgroup, class counts) of
   tuples of length at most 24, up to conjugation (under a second).
3. `python3 -I minimal.py 24`: the minimal keys: 407953 keys in 197 orbits, of lengths 0 to 12;
   no key `(p, H, parities)` has two minimal count vectors.
4. `python3 -I chain.py` (about 30 seconds): the cheapest chain of parabolic subgroups for the
   nested coset model, `E₆ ⊃ A₅ ⊃ A₂ × A₂ ⊃ A₂ ⊃ A₁ ⊃ 1`.

## Certificate

5. `python3 -I reps.py`: representatives of the 197 orbits, closed under prefixes, and the
   stabilizers of their keys (131060 elements in total).
6. `python3 -I orbits.py` (about a minute): a conjugator for every key in the orbits.
7. `python3 -I solve.py 420 100000`, then `python3 -I solve.py 440 6000000`: most of the table
   of braid words (6948 of 7092 entries) by bidirectional breadth-first search and composition,
   checkpointed to `table.pkl`.
8. `python3 -I complete.py 420 20000`: the remaining entries, from normal forms (computed with
   the known entries) of tuples near `w ++ [t]` (seconds). The table has 388294 moves, at most
   821 per entry.
9. `python3 -I costs.py`: shortest words in the reflections for all elements (`ewords.pkl`).
10. `python3 -I stab2.py` (about 20 seconds): stabilizer generators with braid words from normal
    forms of conjugates and of nearby tuples (784 generators, 5837 moves; `stab.pkl`). The
    breadth-first search of `stab.py` (as for H₄) is too slow for the long representatives.
11. `python3 -I certificate.py` (about 2 minutes): the certificate for
    `Hurwitz.OrbitCertificate` (`data/cert.json`).
12. `python3 -I cosets.py`: the nested coset model (coset representatives of each level with
    rewriting certificates), base roots and the tree of reflections.
13. `python3 -I emit_model.py`, `python3 -I emit_hurwitz.py`, `python3 -I emit_checks.py`:
    simulate the Lean checks and write the Lean data files and the files of kernel checks
    (`E6/Reps*.lean`, `E6/Rows*.lean`).
