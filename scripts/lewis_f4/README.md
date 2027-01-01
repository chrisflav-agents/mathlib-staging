# Certificate search for Lewis's conjecture in type F₄

These Python 3 scripts (standard library only, run with `python3 -I`) found the data in
`MathlibStaging/GroupTheory/Coxeter/F4/BasicData.lean` and `.../HurwitzData.lean`. The Lean
files check that data independently, so the scripts are not part of the proof. Each script can be
run from any directory; results are written as `.pkl` files next to the scripts.

Shared modules: `model.py` builds F₄ as permutations of its 24 short roots, `gen.py` the group
tables (elements in breadth-first order, the 24 reflections, reflection subgroups and their
classes), `keys.py` the invariants of tuples, `common.py` conjugation and the braid moves.

## Size analysis

1. `python3 -I keys.py 14`: the *realizable keys* (product, generated subgroup, class counts) of
   tuples of reflections of length at most 14 (about 10 s). There are 637 reflection subgroups.
2. `python3 -I minimal.py 14`: the *minimal* keys, those that are not the key of a tuple with a pair
   removed. Under Lewis's conjecture these are exactly the pair-free Hurwitz orbits. There are
   15617 of them, of lengths 0 to 8 (1, 24, 232, 1152, 3140, 4800, 4094, 1824, 350), none of length
   9 to 14. For 16 keys `(p, W, parities)` there are two minimal count vectors, `(2, 4)` and
   `(4, 2)` (long, short), so the normal forms are not determined by the parities alone.
3. `python3 -I conjorbits.py`: the minimal keys fall into 325 orbits under simultaneous
   conjugation; the stabilizers have 22958 elements in total.

A naive table (one normal form per minimal key, as for H₃) would have 15617 × 24 ≈ 375000
entries, about 70 times the H₃ table; the certificate up to conjugation has 325 × 24 = 7800.

## Certificate

4. `python3 -I reps.py`: representatives of the 325 orbits, each obtained by appending a
   reflection to an earlier one (so they are closed under prefixes).
5. `python3 -I table.py LO HI` for the rows `LO ≤ i < HI` (chunks of 5 rows; the rows of length
   8 take up to a minute each): a braid word for every representative `w` and reflection `t`,
   taking `w ++ [t]` to a conjugate of a representative followed by pairs (bidirectional
   breadth-first search with at most 3 000 000 states). For the rows 295–299, 305–309, 320–324 a
   few searches hit the limit; `python3 -I compose.py LO HI` then completes them by composing other
   table entries.
6. `python3 -I stab.py 0 325`: for every representative, generators of the stabilizer of its
   invariants (as shortest words in the reflections) with braid words; 1188 generators.
7. `python3 -I joins.py`: the one join, between the representatives 184 and 225 (counts
   `(2, 4)` and `(4, 2)`).
8. `python3 -I words.py`: normal words for the 1152 elements and rewriting certificates (15336
   steps, built as in the proof of Matsumoto's theorem).
9. `python3 -I emit.py`: simulates the Lean checks and writes `BasicData.lean` and
   `HurwitzData.lean`, identical to the files in `MathlibStaging/GroupTheory/Coxeter/F4/` (the
   headers are in `header_basic.txt` and `header_hurwitz.txt`).
