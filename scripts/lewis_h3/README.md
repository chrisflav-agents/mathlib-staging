# Certificate search for Lewis's conjecture in type H₃

These Python 3 scripts (standard library only) found the data in
`MathlibStaging/GroupTheory/Coxeter/H3/BasicData.lean` and `.../HurwitzData.lean`. The Lean
files check that data independently, so the scripts are not part of the proof.

Run them in this order, in this directory:

1. `python3 orbits.py N` for `N = 1, …, 6`: the Hurwitz orbits on `T^N`, checked against Lewis's
   invariants. Writes `orbN.pkl`; `N = 6` takes about a minute.
2. `python3 gen2.py`: the pair-free normal forms (`nf.pkl`).
3. `python3 gen3.py`: a braid word for every normal form and reflection, found by bidirectional
   breadth-first search (`table.pkl`).
4. `python3 emit.py`: writes `data.lean`, the body of `HurwitzData.lean`.
5. `python3 words.py`, then `python3 emit_basic.py`: normal words, rewriting certificates and
   permutation codes for the 120 elements (`basic_data.lean`, the body of `BasicData.lean`).

`model.py` builds H₃ as permutations of the 12 vertices of the icosahedron, and `gen.py` contains
the shared group tables. Docstrings and file headers were added to the emitted Lean files by hand.
