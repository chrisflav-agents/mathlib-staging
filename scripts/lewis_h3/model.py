import itertools, math
phi=(1+5**.5)/2
def evenperms(v):
    a,b,c=v; return [(a,b,c),(b,c,a),(c,a,b)]
verts=[]
for s1 in (1,-1):
    for s2 in (1,-1):
        verts+=evenperms((0,s1*1,s2*phi))
roots=[]
for i in range(3):
    for s in (1,-1):
        v=[0,0,0];v[i]=2*s;roots.append(tuple(v))
for s1 in (1,-1):
  for s2 in (1,-1):
    for s3 in (1,-1):
        roots+=evenperms((s1*phi,s2*1,s3/phi))
assert len(roots)==30
pos=[r for r in roots if r>(0,0,0)]
def refl(r):
    n=sum(x*x for x in r)
    def f(v):
        d=2*sum(a*b for a,b in zip(v,r))/n
        return tuple(a-d*b for a,b in zip(v,r))
    return f
def find(v):
    for i,w in enumerate(verts):
        if sum((a-b)**2 for a,b in zip(v,w))<1e-9: return i
    raise Exception
def perm_of(f): return tuple(find(f(v)) for v in verts)
R=[perm_of(refl(r)) for r in pos]
R=sorted(set(R))
assert len(R)==15
def mul(p,q): # (p*q)(i)=p(q(i))  (Equiv.Perm convention)
    return tuple(p[q[i]] for i in range(len(q)))
ID=tuple(range(12))
def order(p):
    k=1;x=p
    while x!=ID: x=mul(x,p);k+=1
    return k
# choose simple reflections s0,s1,s2 with orders (s0s1)=3,(s1s2)=5,(s0s2)=2
def simple():
    for a,b,c in itertools.permutations(R,3):
        if order(mul(a,b))==3 and order(mul(b,c))==5 and order(mul(a,c))==2:
            return a,b,c
S=simple()
# generate group
G=[ID];seen={ID}
for x in G:
    for s in S:
        y=mul(x,s)
        if y not in seen: seen.add(y);G.append(y)
assert len(G)==120
