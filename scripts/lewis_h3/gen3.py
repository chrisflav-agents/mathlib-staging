import pickle, itertools, sys, time
from gen import *
NF,pfrep=pickle.load(open('nf.pkl','rb'))
def neighbors(x):
    for i in range(len(x)-1):
        a,b=x[i],x[i+1]
        yield 2*i, x[:i]+(conj[a][b],a)+x[i+2:]
        yield 2*i+1, x[:i]+(b,conj[b][a])+x[i+2:]
def apply(x,m):
    i,d=divmod(m,2); a,b=x[i],x[i+1]
    if d==0: return x[:i]+(conj[a][b],a)+x[i+2:]
    return x[:i]+(b,conj[b][a])+x[i+2:]
def bibfs(src,targets,maxn=2_000_000):
    if src in targets: return []
    fa={src:None}; fb={t:None for t in targets}
    qa=[src]; qb=list(targets)
    while qa and qb:
        if len(qa)<=len(qb):
            nq=[]
            for x in qa:
                for m,y in neighbors(x):
                    if y not in fa:
                        fa[y]=(x,m); nq.append(y)
                        if y in fb: return path(fa,fb,y)
            qa=nq
        else:
            nq=[]
            for x in qb:
                for m,y in neighbors(x):
                    if y not in fb:
                        fb[y]=(x,m^1); nq.append(y)   # move from y to x is m^1
                        if y in fa: return path(fa,fb,y)
            qb=nq
        if len(fa)+len(fb)>maxn: return None
    return None
def path(fa,fb,y):
    p=[]; x=y
    while fa[x] is not None:
        x0,m=fa[x]; p.append(m); x=x0
    p.reverse()
    x=y
    while fb[x] is not None:
        x1,m=fb[x]; p.append(m); x=x1
    return p
def reduce_targets(inv):
    # BFS on pair vectors
    p,rm,cnt=inv
    d=subdata(rm); cls=d['classes']
    from collections import deque
    q=deque([(cnt,())]); seen={cnt}
    while q:
        c,v=q.popleft()
        if (p,rm,c) in pfrep and v:
            return pfrep[(p,rm,c)], v
        for ci in range(len(c)):
            if c[ci]>=2:
                c2=list(c); c2[ci]-=2; c2=tuple(c2)
                if c2 not in seen: seen.add(c2); q.append((c2,v+(ci,)))
    return None
table=[]
t0=time.time(); maxlen=0; tot=0
for wi,w in enumerate(NF):
    row=[]
    for t in range(n):
        src=w+(t,); inv=invariant(src)
        if inv in pfrep:
            tgt=pfrep[inv]; targets=[tgt]; npairs=0
        else:
            r=reduce_targets(inv)
            assert r is not None, ("no reduction",src)
            base,v=r
            choices=[[k for k in range(n) if cls>>k&1] for cls in [subdata(inv[1])['classes'][ci] for ci in v]]
            targets=[base+tuple(x for k in ps for x in (k,k)) for ps in itertools.product(*choices)]
        pth=bibfs(src,set(targets))
        assert pth is not None, ("no path", src)
        x=src
        for m in pth: x=apply(x,m)
        assert x in targets
        L=len(x)-(len(x)-len(targets[0])) 
        # find target NF and pairs
        if inv in pfrep: tgtw=x; ps=()
        else:
            tgtw=x[:len(base)]; ps=x[len(base)::2]
        row.append((NF.index(tgtw),ps,tuple(pth)))
        maxlen=max(maxlen,len(pth)); tot+=len(pth)
    table.append(row)
    if wi%50==0: print(wi,time.time()-t0,maxlen,tot,flush=True)
print("done",maxlen,tot)
pickle.dump(table,open('table.pkl','wb'))
