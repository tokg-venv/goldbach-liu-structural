
import numpy as np, math, sys, os
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT, 'r', 'n'))
import ll_core as LC, ncore as NC
N=194; n=3_000_000
# sieve Lambda
Lam = np.zeros(n+1); pr = LC.primes_upto(n)
lp = np.log(pr.astype(float))
for i,p in enumerate(pr):
    for q in range(int(p), n+1, int(p)):
        Lam[q] += lp[i]
for sg,t in [(0.7,0.0),(0.7,2.0)]:
    s=complex(sg,t); u=0.5+s
    idx = np.arange(1,n+1)
    c = np.zeros(n+1); c[idx[(idx%N==1)]]=1; c[idx[(idx%N==N-1)]]=-1
    ok = (np.arange(n+1)%2==1)&(np.arange(n+1)%97!=0); ok[0]=False
    val = np.sum(Lam*ok*c*np.exp(-u*np.log(np.maximum(np.arange(1,n+1),1))))
    print('s=',s,' brute(phi/2)(A+-A-)=',48*val, ' E=', NC.g_paper_grid(N,np.array([s])).sum())
    ge = NC.g_euler_2p(97, np.array([s]))
    print('   euler g sum=', ge.sum(), ' max|g_paper-g_euler|=', np.abs(NC.g_paper_grid(N,np.array([s]))-ge).max())
