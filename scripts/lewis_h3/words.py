import pickle
from collections import deque
from gen import *   # G (BFS order, right mult by S), tree, idx
M=[[1,3,2],[3,1,5],[2,5,1]]
words=[[]]
for e in range(1,120):
    p,g=tree[e]; words.append(words[p]+[g])
smul=[[idx[mul(G[e],S[g])] for g in range(3)] for e in range(120)]
def alt(i,j,m):  # mathlib alternatingWord i j m : ends with j
    w=[]
    for _ in range(m):
        w=[j]+w if False else w
    # build recursively: alt(i,j,0)=[]; alt(i,j,m+1)=alt(j,i,m)+[j]
    if m==0: return []
    return alt(j,i,m-1)+[j]
def braid_nbrs(w):
    # ops (pos,i,j): replace alt(i,j,M) at pos by alt(j,i,M)
    for i in range(3):
        for j in range(3):
            if i==j: continue
            m=M[i][j]; a=alt(i,j,m); b=alt(j,i,m)
            for pos in range(len(w)-m+1):
                if w[pos:pos+m]==a:
                    yield (pos,i,j), w[:pos]+b+w[pos+m:]
def bfs_braid(src,goal):
    # goal: predicate on word
    src=tuple(src)
    prev={src:None}; q=deque([src])
    while q:
        x=q.popleft()
        if goal(list(x)):
            ops=[]; y=x
            while prev[y] is not None:
                y0,op=prev[y]; ops.append(op); y=y0
            return list(x), ops[::-1]
        for op,y in braid_nbrs(list(x)):
            y=tuple(y)
            if y not in prev: prev[y]=(x,op); q.append(y)
    return None
def wprod(w):
    e=0
    for g in w: e=smul[e][g]
    return e
cert={}
maxops=0
for e in range(120):
    for g in range(3):
        f=smul[e][g]; target=words[f]
        src=words[e]+[g]
        if len(target)==len(src):
            _,ops=bfs_braid(src,lambda x: x==target)
        else:
            assert len(target)==len(src)-2
            # find reduced word of e ending with g
            w1,ops1=bfs_braid(words[e],lambda x: len(x)>0 and x[-1]==g)
            # apply ops1 to src prefix: positions identical
            cur=w1+[g]
            ops=list(ops1)+[(len(w1)-1,g,g)]   # cancel at pos len(w1)-1
            cur=w1[:-1]
            _,ops2=bfs_braid(cur,lambda x: x==target)
            ops+=ops2
        cert[(e,g)]=ops; maxops=max(maxops,len(ops))
print("maxops",maxops,sum(len(v) for v in cert.values()))
pickle.dump(dict(words=words,smul=smul,cert=cert),open('words.pkl','wb'))
