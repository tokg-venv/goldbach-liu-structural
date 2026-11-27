
import sys, os, math
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT); sys.path.insert(0, os.path.join(ROOT,'routeb'))
import numpy as np
import ll_core as lc, num_core as nc
np.set_printoptions(precision=10, suppress=False)
ws = [complex(0.08,0.0), complex(0.08,2.0), complex(0.16,0.0), complex(0.16,2.0), complex(0.225,0.0), complex(0.08,30.0), complex(0.16,30.0)]
Xs = [1e5, 3e5, 1e6, 3e6, 1e7]
PRs = {}
for X in Xs:
    PR = lc.primes_upto(int(X)); PR = PR[PR>2].astype(float)
    PRs[X] = (PR, np.log(PR))
print("log P_N(w) vs prime-cutoff X (exact-E1 PNT tail):")
for w in ws:
    vals=[]
    for X in Xs:
        p, lp = PRs[X]
        vals.append(nc.logPN_batch(np.array([w]),194,X=X,primes=p,LPR=lp)[0])
    print(f" w={w}")
    for X,v in zip(Xs,vals): print(f"    X={X:.0e}: {v.real:+.10f} {v.imag:+.10f}i")
    # differences to largest X
    ref = vals[-1]
    print("    diffs vs X=1e7:", ["%.1e"%(abs(v-ref)) for v in vals])
