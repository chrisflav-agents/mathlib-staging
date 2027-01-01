"""Heuristic (not exhaustive) search in ranks 6 and 7: random restarts plus
hill climbing over the representative labels.  Used only to test the guess
f(n) = T(n) - 1 (T = number of subsets of {1..n} without three consecutive
elements), which holds for n = 3, 4, 5 and is attained by paths with all
labels even and finite.

Usage: python3 -I local_search.py N SECONDS SEED
"""

import os
import random
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from coxeter import REP_LABELS, connected_type, edges, is_irreducible, label_fn  # noqa: E402
from fast import cc2_terms_fast  # noqa: E402


def score(n, L):
    if not is_irreducible(n, L):
        return -1
    m = label_fn(n, L)
    if connected_type(list(range(n)), m) is not None:
        return -1
    return sum(cc2_terms_fast(n, m))


def main():
    n, secs, seed = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3])
    rng = random.Random(seed)
    E = len(edges(n))
    best, best_L = -1, None
    t0 = time.time()
    while time.time() - t0 < secs:
        L = [rng.choice(REP_LABELS) if rng.random() < 0.4 else 2 for _ in range(E)]
        s = score(n, L)
        improved = True
        while improved:
            improved = False
            for e in rng.sample(range(E), E):
                for a in REP_LABELS:
                    if a == L[e]:
                        continue
                    L2 = L[:]
                    L2[e] = a
                    s2 = score(n, L2)
                    if s2 >= s and L2 != L and (s2 > s or rng.random() < 0.3):
                        improved = s2 > s
                        L, s = L2, s2
        if s > best:
            best, best_L = s, tuple(L)
            print(f"{time.time() - t0:.0f}s best {best} {best_L}", flush=True)
    print("final", best, best_L)


if __name__ == "__main__":
    main()
