import sys, pickle, time, random
sys.path.insert(0, '.')
from common import *
import search as SE
reps, rks, rgs = pickle.load(open('reps.pkl','rb'))
T = pickle.load(open('table.pkl','rb'))
random.seed(int(sys.argv[2]))
L0 = int(sys.argv[1])
cands = [(i,t) for (i,t),e in T.items() if len(reps[i]) == L0]
for (i,t) in random.sample(cands, 6):
    s = reps[i] + (t,)
    t0 = time.time()
    tg = SE.targets_for(s)
    pth = bibfs(s, set(tg), int(sys.argv[3]))
    print(i, t, 'old', len(T[(i,t)][3]), 'pairs', len(T[(i,t)][2]), 'targets', len(tg), 'bfs', None if pth is None else len(pth), round(time.time()-t0,1), flush=True)
