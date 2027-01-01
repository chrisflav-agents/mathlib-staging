import sys, array, pickle
from model import *
n=15
Ri={r:i for i,r in enumerate(R)}
conj=[[Ri[mul(mul(R[a],R[b]),R[a])] for b in range(n)] for a in range(n)]
Gi={g:i for i,g in enumerate(G)}
mulG=[[Gi[mul(G[i],G[j])] for j in range(120)] for i in range(120)]
rG=[Gi[r] for r in R]
def closure(gens):
    S={0}; frontier=[0]
    # gens are group indices
    S=set([Gi[ID]]); fr=list(S)
    while fr:
        x=fr.pop()
        for g in gens:
            y=mulG[x][g]
            if y not in S: S.add(y); fr.append(y)
    return frozenset(S)
subcache={}
def sub(mask):
    if mask not in subcache:
        subcache[mask]=closure([rG[i] for i in range(n) if mask>>i&1])
    return subcache[mask]
def classes_in(H):
    # H-conjugacy classes of reflections in H
    refl=[i for i in range(n) if rG[i] in H]
    cls={}
    inv=[None]*120
    for i in range(120):
        for j in range(120):
            if mulG[i][j]==Gi[ID]: inv[i]=j
    for r in refl:
        c=frozenset(Ri[G[mulG[mulG[h][rG[r]]][inv[h]]]] for h in H)
        cls[r]=min(c)
    return cls
def invariant(t):
    p=Gi[ID]; mask=0
    for x in t: p=mulG[p][rG[x]]; mask|=1<<x
    H=sub(mask)
    key=('cls',H)
    if key not in subcache: subcache[key]=classes_in(H)
    cl=subcache[key]
    return (p,H,tuple(sorted(cl[x] for x in t)))
def decode(code,N):
    t=[]
    for _ in range(N): t.append(code%n); code//=n
    return t[::-1]
def encode(t):
    c=0
    for x in t: c=c*n+x
    return c
def orbits(N):
    tot=n**N
    par=array.array('i',range(tot))
    def find(x):
        while par[x]!=x:
            par[x]=par[par[x]]; x=par[x]
        return x
    pw=[n**(N-1-i) for i in range(N)]
    for code in range(tot):
        t=decode(code,N)
        for i in range(N-1):
            a,b=t[i],t[i+1]
            c2=code+(conj[a][b]-a)*pw[i]+(a-b)*pw[i+1]
            ra,rb=find(code),find(c2)
            if ra!=rb: par[ra]=rb
    orb={}
    for code in range(tot):
        orb.setdefault(find(code),[]).append(code)
    return list(orb.values())
if __name__=='__main__':
    N=int(sys.argv[1])
    O=orbits(N)
    inv={}
    bad=0
    for o in O:
        k=invariant(decode(o[0],N))
        for c in o[1:50]:
            assert invariant(decode(c,N))==k
        if k in inv: bad+=1; print("COUNTEREXAMPLE?",decode(o[0],N),decode(inv[k][0],N))
        inv[k]=o
    print(N,"orbits",len(O),"bad",bad)
    pickle.dump([ [o[0],len(o)] for o in O],open(f'orb{N}.pkl','wb'))
