import pickle, itertools, sys
from gen import *
from orbits import decode as odecode
from orbits import R as Rorb
# map orbits.py reflection indices to gen.py indices
from model import R as Rm
# orbits.py used R (sorted perms); gen uses refl (group idx). build map
omap=[ridx[idx[Rorb[i]]] for i in range(15)]
realized={0:{invariant(())}}
for N in range(1,7):
    O=pickle.load(open(f'orb{N}.pkl','rb'))
    realized[N]=set(invariant(tuple(omap[x] for x in odecode(c,N))) for c,_ in O)
    assert len(realized[N])==len(O), (N,len(realized[N]),len(O))
def reductions(inv):
    p,rm,cnt=inv
    res=[]
    for ci,c in enumerate(cnt):
        if c>=2:
            c2=list(cnt); c2[ci]-=2
            res.append((ci,(p,rm,tuple(c2))))
    return res
reps={0:[()]}; pfrep={invariant(()):()}
for N in range(1,7):
    reps[N]=[]
    for w in reps[N-1]:
        for t in range(n):
            src=w+(t,); inv=invariant(src)
            if inv in pfrep: continue
            red=any(i2 in realized[N-2] for _,i2 in reductions(inv)) if N>=2 else False
            if not red:
                pfrep[inv]=src; reps[N].append(src)
    print(N,len(reps[N]))
NF=[r for N in range(7) for r in reps[N]]
print("total NF",len(NF))
pickle.dump((NF,pfrep),open('nf.pkl','wb'))
