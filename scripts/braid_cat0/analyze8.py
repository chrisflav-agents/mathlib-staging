"""Analysis of the n = 8 chains that violate Jeong's criterion (run after run_both.py 8)."""
import pickle, sys, jeong
n = 8
nc = jeong.NC(n)
bad, _ = pickle.load(open('bad8.pkl', 'rb'))
badset = {frozenset(F) for F in bad}

def act(g, p):
    """g: permutation of points (list); p: partition (tuple of frozensets)"""
    return jeong.canon([frozenset(g[x] for x in b) for b in p])
gens = [[(i + 1) % n for i in range(n)], [(-i) % n for i in range(n)]]
group = set()
frontier = [tuple(range(n))]
group.add(tuple(range(n)))
while frontier:
    g = frontier.pop()
    for h in gens:
        gh = tuple(h[g[i]] for i in range(n))
        if gh not in group: group.add(gh); frontier.append(gh)
print("dihedral group order", len(group))
def img(g, F): return frozenset(nc.idx[act(g, nc.inner[k])] for k in F)
def dualF(F): return frozenset(nc.dualidx[k] for k in F)
seen = set(); orbits = []
for F in bad:
    F = frozenset(F)
    if F in seen: continue
    orb = set()
    for g in group:
        G = img(g, F); orb.add(G); orb.add(dualF(G))
    assert orb <= badset, "conditions not invariant?"
    seen |= orb; orbits.append((F, len(orb)))
print("orbits under D8 and duality:", len(orbits))
def show(F): return " < ".join("|".join("".join(str(x + 1) for x in sorted(b)) for b in nc.inner[k] if len(b) > 1) for k in sorted(F, key=lambda k: nc.rk[k]))
from collections import Counter
print("by length:", Counter(len(F) for F, _ in orbits))
with open('failing8_orbits.txt', 'w') as f:
    f.write(f"# {len(bad)} chains F of NCP_8 with F and F* satisfying Jeong's Conditions I-IV\n")
    f.write(f"# {len(orbits)} orbits under the dihedral group D_8 and duality; one representative per line\n")
    f.write("# format: nontrivial blocks of each element, points 1..8, chain ascending; orbit size\n")
    for F, s in sorted(orbits, key=lambda t: (len(t[0]), show(t[0]))):
        f.write(f"{show(F)}    [{s}]\n")
with open('failing8_all.txt', 'w') as f:
    for F in bad:
        f.write(show(F) + "\n")
print(open('failing8_orbits.txt').read()[:3000])
