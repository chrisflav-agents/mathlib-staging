# Certificate search for Lewis's conjecture in type H₄

These Python 3 scripts (standard library only, run with `python3 -I`, each in well under 8
minutes) found the data in `MathlibStaging/GroupTheory/Coxeter/H4/ModelData.lean`,
`.../H4/HurwitzData.lean` and `.../H4/TableData.lean`. The Lean files check that data
independently, so the scripts are not part of the proof. Intermediate results are written as
`.pkl` files next to the scripts (not committed); the expensive results are also committed as
JSON in `data/`.

Shared modules: `model.py` builds H₄ as permutations of its 120 roots (the vertices of the
600-cell), `gen.py` the group tables (cached in `tables.pkl`), `canon.py` canonical forms of
keys under conjugation, `keys.py` the invariants of tuples, `common.py` conjugation and braid
moves.

## Size analysis

1. `python3 -I subgroups.py` (about 1 minute): the 2760 reflection subgroups, in 17 conjugacy
   classes.
2. `python3 -I keys.py 24`: the realizable keys (product, generated subgroup, class counts) of
   tuples of length at most 24, directly up to conjugation (under a second).
3. `python3 -I minimal.py 24`: the minimal keys: 84241 keys in 137 orbits, of lengths 0 to 8;
   no key `(p, H, parities)` has two minimal count vectors.

## Certificate

4. `python3 -I reps.py`: representatives of the 137 orbits, closed under prefixes, and the
   stabilizers of their keys (54806 elements in total).
5. `python3 -I orbits.py`: a conjugator for every key in the orbits.
6. `python3 -I solve.py SECONDS MAXN`: the table of braid words (8220 entries), by bidirectional
   breadth-first search (`table.py`) and composition of entries of shorter representatives,
   checkpointed to `table.pkl`; run `solve.py 400 100000` and then `solve.py 400 6000000`
   repeatedly until no entry is missing (151511 moves in the committed `data/table.json`).
7. `python3 -I costs.py`: shortest words in the reflections for all elements (`ewords.pkl`) and
   size estimates.
8. `python3 -I stab.py 420`: stabilizer generators with braid words (487 generators, 2543 moves;
   `data/stab.json`).
9. `python3 -I certificate.py`: the certificate for `Hurwitz.OrbitCertificate` (transversals
   sorted by the orbit key, stabilizers as products of generators, subgroup data;
   `data/cert.json`).
10. `python3 -I cosets.py`: the coset model (the parabolic subgroup of type H₃ and its 120
    cosets, with rewriting certificates) and the tree of reflections.
11. `python3 -I emit_model.py`, `python3 -I emit_hurwitz.py`, `python3 -I emit_checks.py`:
    simulate the Lean checks and write the Lean data files and the files of kernel checks
    (`H4/Reps*.lean`, `H4/Rows*.lean`).
