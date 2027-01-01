import itertools, pickle, json, sys
from collections import deque
from model import R as Rperms, S, G as Gbfs, mul, ID
# group in BFS order with tree (parent, gen)
G=[ID]; tree=[None]; idx={ID:0}
for e,x in enumerate(G):
    for i,s in enumerate(S):
        y=mul(x,s)
        if y not in idx:
            idx[y]=len(G); G.append(y); tree.append((e,i))
assert len(G)==120
# reflections: conjugates of simple reflections; order by group index
refl=sorted(set(idx[mul(mul(x,s),x)] for x in G for s in S))  # x s x (x inverse?) 
# careful: x s x^-1
def inv(p):
    q=[0]*12
    for i,j in enumerate(p): q[j]=i
    return tuple(q)
refl=sorted(set(idx[mul(mul(x,s),inv(x))] for x in G for s in S))
assert len(refl)==15
n=15
ridx={g:k for k,g in enumerate(refl)}
conj=[[ridx[idx[mul(mul(G[refl[a]],G[refl[b]]),G[refl[a]])]] for b in range(n)] for a in range(n)]
rmul=[[idx[mul(G[e],G[refl[k]])] for k in range(n)] for e in range(120)]
def prod(t):
    e=0
    for k in t: e=rmul[e][k]
    return e
def conjclose(mask):
    while True:
        new=mask
        for a in range(n):
            if mask>>a&1:
                for b in range(n):
                    if mask>>b&1: new|=1<<conj[a][b]
        if new==mask: return mask
        mask=new
def elements(mask):
    S={0}; fr=[0]
    while fr:
        x=fr.pop()
        for k in range(n):
            if mask>>k&1:
                y=rmul[x][k]
                if y not in S: S.add(y); fr.append(y)
    return S
subs={}  # reflmask -> data
def subdata(rmask):
    if rmask not in subs:
        els=elements(rmask)
        assert conjclose(rmask)==rmask
        assert sum(1<<k for k in range(n) if refl[k] in els)==rmask
        # classes: orbits under conj by rmask elements
        cls=[]; seen=0
        for k in range(n):
            if rmask>>k&1 and not seen>>k&1:
                orb=1<<k; fr=[k]
                while fr:
                    c=fr.pop()
                    for s in range(n):
                        if rmask>>s&1:
                            d=conj[s][c]
                            if not orb>>d&1: orb|=1<<d; fr.append(d)
                cls.append(orb); seen|=orb
        subs[rmask]=dict(els=els,classes=cls)
    return subs[rmask]
def tmask(t):
    m=0
    for k in t: m|=1<<k
    return conjclose(m)
def invariant(t):
    rm=tmask(t); d=subdata(rm)
    cnt=tuple(sum(1 for k in t if c>>k&1) for c in d['classes'])
    return (prod(t),rm,cnt)
def parity(inv):
    p,rm,cnt=inv
    return (p,rm,tuple(c%2 for c in cnt))
