import sys, jeong
n=int(sys.argv[1]); nc=jeong.NC(n)
c={'I':0,'I+II':0,'I+II+III':0,'all':0}
ex=[]
for F in nc.chains():
    if not nc.cond1(F): continue
    c['I']+=1
    if not nc.cond2(F): continue
    c['I+II']+=1
    if nc.cond3(F) is None: continue
    c['I+II+III']+=1
    if nc.cond4(F) is None: continue
    c['all']+=1; ex.append(F)
print(c)
for F in ex[:10]: print([sorted(sorted(x+1 for x in b) for b in nc.inner[k] if len(b)>1) for k in F])
