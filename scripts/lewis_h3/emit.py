import pickle
from gen import *
NF,pfrep=pickle.load(open('nf.pkl','rb'))
table=pickle.load(open('table.pkl','rb'))
# subgroups list
sublist=[]; subindex={}
def getsub(rm):
    if rm not in subindex:
        d=subdata(rm)
        els=sum(1<<e for e in d['els'])
        cls=[(min(k for k in range(n) if c>>k&1), c) for c in d['classes']]
        subindex[rm]=len(sublist); sublist.append((rm,els,cls))
    return subindex[rm]
nfj=[getsub(tmask(w)) for w in NF]
print("subs",len(sublist))
def cstep(gens,cur):
    new=cur
    for k in range(n):
        if cur>>k&1:
            for s in gens: new|=1<<conj[s][k]
    return new
def depth(gens,start):
    d=0;cur=start
    while True:
        nx=cstep(gens,cur)
        if nx==cur: return d
        cur=nx;d+=1
fuel=0
for w,j in zip(NF,nfj):
    b=0
    for k in w: b|=1<<k
    fuel=max(fuel,depth(w,b))
for rm,els,cls in sublist:
    gens=[k for k in range(n) if rm>>k&1]
    for r,c in cls: fuel=max(fuel,depth(gens,1<<r))
print("fuel",fuel)
def enc_moves(p):
    c=0
    for m in reversed(p): c=c*16+(m+1)
    return c
# check keys distinct (python-side)
def parity(cls,w):
    acc=0
    for r,c in reversed(cls):
        acc=2*acc+sum(1 for k in w if c>>k&1)%2
    return acc
def key(w,j):
    return prod(w)+120*(j+len(sublist)*parity(sublist[j][2],w))
keys=[key(w,j) for w,j in zip(NF,nfj)]
assert len(set(keys))==len(keys)
rmT=0
for e in range(120):
    for k in range(n): rmT|=rmul[e][k]<<(7*(15*e+k))
cjT=0
for a in range(n):
    for b in range(n): cjT|=conj[a][b]<<(4*(15*a+b))
def L(xs): return "["+", ".join(str(x) for x in xs)+"]"
out=[]
out.append(f"def rTab : List ℕ := {L(refl)}")
out.append(f"def rmTab : ℕ := {rmT}")
out.append(f"def cjTab : ℕ := {cjT}")
out.append("def subs : List (ℕ × ℕ × List (ℕ × ℕ)) := [\n  "+",\n  ".join(f"({rm}, {els}, [{', '.join(f'({r}, {c})' for r,c in cls)}])" for rm,els,cls in sublist)+"]")
nfl=[f"({L(w)}, {j})" for w,j in zip(NF,nfj)]
CH=50
nch=(len(nfl)+CH-1)//CH
for c in range(nch):
    out.append(f"def nf{c} : List (List ℕ × ℕ) := [\n  "+",\n  ".join(nfl[c*CH:(c+1)*CH])+"]")
out.append("def nf : List (List ℕ × ℕ) := "+" ++ ".join(f"nf{c}" for c in range(nch)))
rows=[]
for row in table:
    rows.append("["+", ".join(f"({i}, {L(ps)}, {enc_moves(p)})" for i,ps,p in row)+"]")
CT=10
tch=(len(rows)+CT-1)//CT
for c in range(tch):
    out.append(f"def table{c} : List (List (ℕ × List ℕ × ℕ)) := [\n  "+",\n  ".join(rows[c*CT:(c+1)*CT])+"]")
out.append("def table : List (List (ℕ × List ℕ × ℕ)) :=\n  "+" ++ ".join(f"table{c}" for c in range(tch)))
open('data.lean','w').write("\n\n".join(out)+"\n")
pickle.dump(dict(sublist=sublist,nfj=nfj,fuel=fuel),open('emit.pkl','wb'))
print("ok", max(len(p) for row in table for _,_,p in row))
