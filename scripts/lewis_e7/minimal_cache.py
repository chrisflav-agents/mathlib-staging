"""The minimal count vector below a key (p, H, c): remove pairs while the key stays realizable
(realizable keys up to conjugation from `keys16.pkl`)."""
import os, sys, pickle
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from canon import canon
_levels = pickle.load(open(os.path.join(HERE, 'keys16.pkl'), 'rb'))
_real = [set(l) for l in _levels]

def realizable(p, H, c):
    L = sum(c)
    if L >= len(_real): return True
    return canon(p, H, c) in _real[L]

def minimal_counts(p, H, c):
    c = list(c)
    changed = True
    while changed:
        changed = False
        for i in range(len(c)):
            if c[i] >= 2:
                c[i] -= 2
                if realizable(p, H, tuple(c)): changed = True; break
                c[i] += 2
    return tuple(c)
