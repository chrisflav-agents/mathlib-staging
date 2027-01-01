import sys, jeong, collections
n=int(sys.argv[1]); nc=jeong.NC(n)
need3=0; work=0; dist=collections.Counter(); tot=0
for F in nc.chains():
    tot+=1
    if not nc.cond1(F): dist['I']+=1; continue
    if not nc.cond2(F): dist['II']+=1; continue
    if nc.cond4(F) is None: dist['IV']+=1; continue
    dist['III']+=1
    gs=nc.gaps(F); work+=sum(len(g)**2 for g in gs)
print(tot, dist, "pair work", work)
comp=sum(sum(r) for r in nc.lt); print("comparable pairs", comp)
