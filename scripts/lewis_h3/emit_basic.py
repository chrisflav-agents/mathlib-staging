import pickle
from gen import *
d=pickle.load(open('words.pkl','rb'))
words=d['words']; smul=d['smul']; cert=d['cert']
def L(xs): return "["+", ".join(str(x) for x in xs)+"]"
smT=0
for e in range(120):
    for g in range(3): smT|=smul[e][g]<<(7*(3*e+g))
# perms of generators as functions Fin 12 -> Fin 12 : p[i] = image of i
def code_of_word(w):
    c=tuple(range(12))
    for g in w: c=mul(c,S[g])
    return c
codes=[code_of_word(w) for w in words]
assert len(set(codes))==120
for e in range(120): assert codes[e]==G[e]
# reflection conjugators: elem(R k) * elem x = elem x * s i
def mulIdx(e,f):
    for g in words[f]: e=smul[e][g]
    return e
rc=[]
for k in range(15):
    found=None
    for x in range(120):
        for i in range(3):
            if mulIdx(refl[k],x)==smul[x][i]: found=(x,i); break
        if found: break
    rc.append(found)
out=[]
out.append("/-- The permutations of the 12 vertices of the icosahedron given by the simple reflections. -/")
for i in range(3):
    out.append(f"def gen{i}Fun : Fin 12 → Fin 12 := ![{', '.join(str(x) for x in S[i])}]")
out.append("/-- Normal words of the 120 elements (shortest words, in breadth-first order). -/")
CH=40
for c in range(3):
    out.append(f"def words{c} : List (List ℕ) := [\n  "+",\n  ".join(L(w) for w in words[c*CH:(c+1)*CH])+"]")
out.append("def words : List (List ℕ) := words0 ++ words1 ++ words2")
out.append(f"def smulTab : ℕ := {smT}")
ops=[]
for x in range(360):
    e,g=divmod(x,3)
    ops.append("["+", ".join(f"({p}, {i}, {j})" for p,i,j in cert[(e,g)])+"]")
for c in range(3):
    out.append(f"def certs{c} : List (List (ℕ × ℕ × ℕ)) := [\n  "+",\n  ".join(ops[c*120:(c+1)*120])+"]")
out.append("def certs : List (List (ℕ × ℕ × ℕ)) := certs0 ++ certs1 ++ certs2")
for c in range(3):
    out.append(f"def codes{c} : List (List ℕ) := [\n  "+",\n  ".join(L(x) for x in codes[c*CH:(c+1)*CH])+"]")
out.append("def codes : List (List ℕ) := codes0 ++ codes1 ++ codes2")
out.append(f"def genCodes : List (List ℕ) := [{', '.join(L(S[i]) for i in range(3))}]")
out.append(f"def reflIdx : List ℕ := {L(refl)}")
out.append(f"def reflConj : List (ℕ × ℕ) := [{', '.join(f'({x}, {i})' for x,i in rc)}]")
open('basic_data.lean','w').write("\n\n".join(out)+"\n")
print("ok")
