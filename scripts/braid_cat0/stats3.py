import sys, jeong, collections
n=int(sys.argv[1]); nc=jeong.NC(n)
def cheapfail(G):
    return (not nc.cond1(G)) or (not nc.cond2(G)) or nc.cond4(G) is None
gaps=set(); 
for F in nc.chains():
    Fd=[nc.dualidx[k] for k in F]
    if cheapfail(F) or cheapfail(Fd): continue
    Fs=sorted(F,key=lambda k:nc.rk[k])
    pts=[-1]+Fs+[-2]
    for a,b in zip(pts,pts[1:]): gaps.add((a,b))
def size(a,b):
    N=len(nc.inner)
    return sum(1 for q in range(N) if (a==-1 or nc.lt[a][q]) and (b==-2 or nc.lt[q][b]))
S=[size(a,b) for a,b in gaps]
print(len(gaps), sum(S), sum(s*s for s in S), max(S))
