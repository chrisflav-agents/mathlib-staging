import sys, jeong, pickle
n=int(sys.argv[1]); nc=jeong.NC(n)
memo={}
def allc(G):
    key=frozenset(G)
    if key in memo: return memo[key]
    r = nc.cond1(G) and nc.cond2(G) and nc.cond3(G) is not None and nc.cond4(G) is not None
    memo[key]=r; return r
bad=[]; tot=0
for F in nc.chains():
    tot+=1
    if allc(F) and allc([nc.dualidx[k] for k in F]): bad.append(sorted(F,key=lambda k:nc.rk[k]))
print("chains",tot,"bad",len(bad))
def show(F): return [sorted(sorted(x+1 for x in b) for b in nc.inner[k] if len(b)>1) for k in F]
for F in bad[:40]: print(show(F), " dual:", show([nc.dualidx[k] for k in F]))
pickle.dump((bad,[nc.inner[k] for k in range(len(nc.inner))]),open(f'bad{n}.pkl','wb'))
