
import sys, os, csv, math
import numpy as np
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
rows=[]
for r in csv.DictReader(open(os.path.join(ROOT,"s","c","data","results.csv"))):
    try: rows.append(dict(N=int(r["N"]), dt=float(r["dt"]), S=float(r["S"]), c=float(r["R_N"])))
    except Exception: pass
N=np.array([r["N"] for r in rows],float); c=np.array([r["c"] for r in rows]); S=np.array([r["S"] for r in rows])
print("129pt: n=%d  mean=%.4f std=%.4f range=[%.3f,%.3f]"%(len(c),c.mean(),c.std(),c.min(),c.max()))
for lo,hi in [(0,1e4),(1e4,2e4),(2e4,3e4),(3e4,4e4)]:
    m=(N>=lo)&(N<hi)
    if m.sum(): print("  N in [%5.0f,%5.0f): n=%3d mean=%.4f std=%.4f"%(lo,hi,m.sum(),c[m].mean(),c[m].std() if m.sum()>1 else 0))
m2=(np.abs(S-1.3204)<0.002)
print("2p subset: n=%d mean=%.4f std=%.4f range=[%.3f,%.3f]"%(m2.sum(),c[m2].mean(),c[m2].std(),c[m2].min(),c[m2].max()))
for lo,hi in [(0,1e4),(1e4,2e4),(2e4,3e4),(3e4,4e4)]:
    m=m2&(N>=lo)&(N<hi)
    if m.sum(): print("  2p N in [%5.0f,%5.0f): n=%3d mean=%.4f std=%.4f"%(lo,hi,m.sum(),c[m].mean(),c[m].std()))
# dt fraction
from collections import Counter
print("dt counts:",Counter([r["dt"] for r in rows]))
# correlation of c with dt
for dtv in sorted(set(r["dt"] for r in rows)):
    m=np.array([r["dt"]==dtv for r in rows]); print("  dt=%g n=%d mean c=%.4f"%(dtv,m.sum(),c[m].mean()))
