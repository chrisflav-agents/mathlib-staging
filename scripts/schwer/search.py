"""Search for f(n) = max cc2 over infinite irreducible Coxeter diagrams of rank n
with labels in REP_LABELS = {2,3,4,5,6,7,inf}, n = 4, 5.

Usage (python3 -I, no network):
  python3 -I search.py crosscheck        # type table vs. Gram matrices, rank <= 5
  python3 -I search.py rank4             # full enumeration of 7^6 diagrams
  python3 -I search.py rank5 I N         # chunk I of N of the rank-5 search
  python3 -I search.py merge5 N          # merge the rank-5 chunks
  python3 -I search.py affine            # compare with the affine values tabulated in C4

Rank 5 is enumerated as one-vertex extensions of representatives of the
S_4-orbits of irreducible rank-4 diagrams: every irreducible rank-5 diagram
has a vertex whose removal leaves an irreducible diagram (a leaf of a spanning
tree), so every S_5-orbit is reached.
"""

import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import time
from collections import Counter
from itertools import combinations, permutations, product

from coxeter import (INF, REP_LABELS, components, connected_type, edges,
                     gram_positive_definite, is_irreducible, is_spherical,
                     label_fn, cc2_terms)
from fast import cc2_terms_fast

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "output")


def lab_str(a):
    return "inf" if a == INF else str(a)


def canon(n, labels):
    """Lexicographically least relabelling (labels compared with inf = 0)."""
    es = edges(n)
    idx = {e: t for t, e in enumerate(es)}
    best = None
    for p in permutations(range(n)):
        t = tuple(labels[idx[(min(p[i], p[j]), max(p[i], p[j]))]] for i, j in es)
        if best is None or t < best:
            best = t
    return best


def describe(n, labels):
    return " ".join(f"{i}{j}:{lab_str(a)}" for (i, j), a in zip(edges(n), labels) if a != 2)


def crosscheck():
    """For every diagram of rank <= 4 over REP_LABELS and rank 5 over {2,3,4,5},
    compare `is_spherical` (type table) with positive definiteness of the
    cosine matrix.  Rank 5 with a label >= 6 is covered by rank 3: if a
    connected rank-5 diagram has an edge with label >= 6, some connected
    3-vertex subdiagram contains it; that subdiagram is non-spherical (rank-3
    check), and principal submatrices of a positive definite matrix are
    positive definite; the table also rejects every such diagram."""
    report = {}
    for n, labs in [(1, REP_LABELS), (2, REP_LABELS), (3, REP_LABELS),
                    (4, REP_LABELS), (5, (2, 3, 4, 5))]:
        tot = bad = sph = 0
        for L in product(labs, repeat=len(edges(n))):
            m = label_fn(n, L)
            a = is_spherical(range(n), m)
            b = gram_positive_definite(range(n), m)
            tot += 1
            sph += a
            if a != b:
                bad += 1
        report[n] = dict(diagrams=tot, spherical=sph, mismatches=bad)
        print(n, report[n], flush=True)
    return report


def rank4():
    n = 4
    dist = Counter()
    byval = {}
    orbit_reps = set()
    for L in product(REP_LABELS, repeat=6):
        if not is_irreducible(n, L):
            continue
        orbit_reps.add(canon(n, L))
        m = label_fn(n, L)
        if is_spherical(range(n), m):
            continue
        c = sum(cc2_terms_fast(n, m))
        dist[c] += 1
        byval.setdefault(c, set()).add(canon(n, L))
    return dist, byval, sorted(orbit_reps)


def rank5_chunk(i, N):
    reps = json.load(open(os.path.join(OUT, "rank4_irreducible_orbits.json")))
    n = 5
    es = edges(n)
    dist = Counter()
    top = {}  # value -> set of labelled diagrams (only the top values kept)
    keep_from = 14
    t0 = time.time()
    for r, base in enumerate(reps):
        if r % N != i:
            continue
        b = dict(zip(edges(4), base))
        for ext in product(REP_LABELS, repeat=4):
            if all(a == 2 for a in ext):
                continue
            d = dict(b)
            for v, a in enumerate(ext):
                d[(v, 4)] = a
            L = tuple(d[e] for e in es)
            m = label_fn(n, L)
            if connected_type(list(range(n)), m) is not None:
                continue  # spherical
            c = sum(cc2_terms_fast(n, m))
            dist[c] += 1
            if c >= keep_from:
                top.setdefault(c, set()).add(L)
    print(f"chunk {i}/{N} done in {time.time() - t0:.0f}s", flush=True)
    json.dump({"dist": dist, "top": {c: sorted(s) for c, s in top.items()}},
              open(os.path.join(OUT, f"rank5_chunk_{i}_of_{N}.json"), "w"))


def _diag(n, d):
    return tuple(d.get(e, 2) for e in edges(n))


def _path(labs):
    return {(i, i + 1): a for i, a in enumerate(labs)}


# (name, rank, edges, value tabulated in C4 (Thm 7.x and the appendix tables))
AFFINE = [
    ("A~1 (= I~1)", 2, {(0, 1): INF}, 2),
    ("A~2", 3, {(0, 1): 3, (1, 2): 3, (0, 2): 3}, 1),
    ("C~2", 3, _path([4, 4]), 6),
    ("G~2", 3, _path([3, 6]), 4),
    ("A~3", 4, {**_path([3, 3, 3]), (0, 3): 3}, 3),
    ("B~3", 4, {(0, 2): 3, (1, 2): 3, (2, 3): 4}, 9),
    ("C~3", 4, _path([4, 3, 4]), 11),
    ("A~4", 5, {**_path([3, 3, 3, 3]), (0, 4): 3}, 2),
    ("B~4", 5, {(0, 2): 3, (1, 2): 3, (2, 3): 3, (3, 4): 4}, 14),
    ("C~4", 5, _path([4, 3, 3, 4]), 20),
    ("D~4", 5, {(0, 4): 3, (1, 4): 3, (2, 4): 3, (3, 4): 3}, 16),
    ("F~4", 5, _path([3, 3, 4, 3]), 12),
]


def point_reflection_classes(lattice, n):
    """Number of W-conjugacy classes of point reflections x -> -x + v in the
    affine Weyl group W = W_0 x| Q, W_0 = signed permutations of R^n, for
    Q = Z^n ('Z') or the D_n lattice ('D').  Conjugation by the translation
    t_u sends v to v + 2u and w in W_0 sends v to w v, so the classes are the
    W_0-orbits on Q / 2Q."""
    from itertools import permutations as perms

    def in_Q(v):
        return lattice == "Z" or sum(v) % 2 == 0

    def in_2Q(v):
        return all(x % 2 == 0 for x in v) and in_Q([x // 2 for x in v])

    box = [v for v in product(range(-2, 3), repeat=n) if in_Q(v)]
    parent = {v: v for v in box}

    def find(x):
        while parent[x] != x:
            x = parent[x]
        return x

    reps = []
    for v in box:  # cosets of 2Q
        for r in reps:
            if in_2Q([a - b for a, b in zip(v, r)]):
                parent[find(v)] = find(r)
                break
        else:
            reps.append(v)
    for v in reps:  # W_0-action
        for p in perms(range(n)):
            for signs in product((1, -1), repeat=n):
                w = tuple(signs[i] * v[p[i]] for i in range(n))
                parent[find(w)] = find(v)
    return len({find(v) for v in reps})


def affine():
    lines = ["# Affine diagrams of rank <= 5: cc2Formula vs. the arXiv v1 tables of C4\n",
             "| type | rank | terms |pi_0(Gamma^k)| | cc2Formula | arXiv v1 table |",
             "|---|---|---|---|---|"]
    for name, n, d, c4 in AFFINE:
        t = cc2_terms(n, _diag(n, d))
        flag = "" if sum(t) == c4 else " (differs)"
        lines.append(f"| {name} | {n} | {t} | {sum(t)} | {c4}{flag} |")
    lines.append("")
    lines.append("Separate check of the top term |pi_0(Gamma^{n-1})| for C~_{n-1} and B~_{n-1}:")
    lines.append("rank-(n-1) involutions of an affine Weyl group of rank n are the point reflections;")
    lines.append("their classes are the W_0-orbits on Q/2Q (computed by brute force).\n")
    for name, n, lat in [("C~2", 3, "Z"), ("C~3", 4, "Z"), ("C~4", 5, "Z"),
                         ("B~3", 4, "D"), ("B~4", 5, "D")]:
        entry = next(e for e in AFFINE if e[0] == name)
        t = cc2_terms(n, _diag(n, entry[2]))
        lines.append(f"- {name}: point-reflection classes = {point_reflection_classes(lat, n - 1)},"
                     f" |pi_0(Gamma^{n - 1})| = {t[n - 2]}")
    lines.append("")
    lines.append("C~_n for n <= 9 (path 4-3-...-3-4 on n+1 vertices), cc2Formula computed with the"
                 " table-based definition (`fast.py`):\n")
    lines.append("| type | rank | cc2Formula |")
    lines.append("|---|---|---|")
    for n in range(2, 10):
        m = _diag(n + 1, _path([4] + [3] * (n - 2) + [4]))
        t = cc2_terms_fast(n + 1, label_fn(n + 1, m))
        lines.append(f"| C~{n} | {n + 1} | {sum(t)} |")
    out = "\n".join(lines) + "\n"
    open(os.path.join(OUT, "affine.md"), "w").write(out)
    print(out)


def main():
    os.makedirs(OUT, exist_ok=True)
    cmd = sys.argv[1]
    if cmd == "crosscheck":
        rep = crosscheck()
        json.dump(rep, open(os.path.join(OUT, "crosscheck.json"), "w"), indent=1)
    elif cmd == "rank4":
        dist, byval, reps = rank4()
        json.dump(reps, open(os.path.join(OUT, "rank4_irreducible_orbits.json"), "w"))
        mx = max(dist)
        with open(os.path.join(OUT, "rank4.md"), "w") as f:
            f.write("# Rank 4: cc2 over infinite irreducible diagrams, labels {2,3,4,5,6,7,inf}\n\n")
            f.write(f"Irreducible S_4-orbits (incl. spherical): {len(reps)}\n\n")
            f.write("| cc2 | labelled diagrams | S_4-orbits |\n|---|---|---|\n")
            for c in sorted(dist):
                f.write(f"| {c} | {dist[c]} | {len(byval[c])} |\n")
            f.write(f"\nf(4) = {mx}. Extremal orbits (edge i-j : label; missing edges have label 2),"
                    " with the terms |pi_0(Gamma^k)|, k = 1..4:\n\n")
            for L in sorted(byval[mx]):
                f.write(f"- `{describe(4, L)}`  terms {cc2_terms(4, L)}\n")
        print("f(4) =", mx, "extremal orbits:", len(byval[mx]))
    elif cmd == "affine":
        affine()
    elif cmd == "rank5":
        rank5_chunk(int(sys.argv[2]), int(sys.argv[3]))
    elif cmd == "merge5":
        N = int(sys.argv[2])
        dist, top = Counter(), {}
        for i in range(N):
            d = json.load(open(os.path.join(OUT, f"rank5_chunk_{i}_of_{N}.json")))
            dist.update({int(c): v for c, v in d["dist"].items()})
            for c, s in d["top"].items():
                top.setdefault(int(c), set()).update(tuple(x) for x in s)
        mx = max(dist)
        orbits = {c: sorted({canon(5, L) for L in s}) for c, s in top.items()}
        with open(os.path.join(OUT, "rank5.md"), "w") as f:
            f.write("# Rank 5: cc2 over infinite irreducible diagrams, labels {2,3,4,5,6,7,inf}\n\n")
            f.write("Counts are over one-vertex extensions of rank-4 orbit representatives, so\n"
                    "they count diagrams with multiplicity; only the maximum and the orbit lists\n"
                    "are meaningful.\n\n| cc2 | extensions | S_5-orbits |\n|---|---|---|\n")
            for c in sorted(dist):
                f.write(f"| {c} | {dist[c]} | {len(orbits[c]) if c in orbits else ''} |\n")
            f.write(f"\nf(5) = {mx}. Extremal orbits, with the terms |pi_0(Gamma^k)|, k = 1..5:\n\n")
            for L in orbits[mx]:
                f.write(f"- `{describe(5, L)}`  terms {cc2_terms(5, L)}\n")
            for c in sorted(orbits, reverse=True)[1:3]:
                f.write(f"\nOrbits with cc2 = {c}:\n\n")
                for L in orbits[c]:
                    f.write(f"- `{describe(5, L)}`  terms {cc2_terms(5, L)}\n")
        json.dump({c: orbits[c] for c in orbits if c >= mx - 2},
                  open(os.path.join(OUT, "rank5_top_orbits.json"), "w"))
        print("f(5) =", mx, {c: len(o) for c, o in orbits.items()})


if __name__ == "__main__":
    main()
