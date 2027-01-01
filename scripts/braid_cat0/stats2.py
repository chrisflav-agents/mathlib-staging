import sys, jeong, collections
n=int(sys.argv[1]); nc=jeong.NC(n)
def cheapfail(G):
    return (not nc.cond1(G)) or (not nc.cond2(G)) or nc.cond4(G) is None
dist=collections.Counter(); work=0
for F in nc.chains():
    Fd=[nc.dualidx[k] for k in F]
    if cheapfail(F) or cheapfail(Fd): dist['cheap']+=1; continue
    dist['need3']+=1
    a=nc.cond3(F) is None; b=nc.cond3(Fd) is None
    dist[('III fails F',a,'F*',b)]+=1
    work+=sum(len(g)**2 for g in nc.gaps(F))
print(dist, work)
