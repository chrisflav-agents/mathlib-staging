"""Compare the literal implementation (coxeter.py) with the bitmask one (fast.py)
on random rank-5 diagrams and on all extremal rank-5 orbits.

Usage: python3 -I crosscheck5.py SAMPLES SEED
"""

import json
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from coxeter import REP_LABELS, cc2_terms, edges, is_spherical, label_fn  # noqa: E402
from fast import cc2_terms_fast  # noqa: E402


def main():
    samples, seed = int(sys.argv[1]), int(sys.argv[2])
    rng = random.Random(seed)
    n = 5
    bad = 0
    top = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "output",
                                      "rank5_top_orbits.json")))
    diagrams = [tuple(L) for c in top.values() for L in c]
    diagrams += [tuple(rng.choice(REP_LABELS) for _ in edges(n)) for _ in range(samples)]
    for L in diagrams:
        m = label_fn(n, L)
        inf = not is_spherical(range(n), m)
        if cc2_terms(n, L) != cc2_terms_fast(n, m, full_infinite=inf):
            bad += 1
    print(f"{len(diagrams)} rank-5 diagrams compared, {bad} mismatches")


if __name__ == "__main__":
    main()
