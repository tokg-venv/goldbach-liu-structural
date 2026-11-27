"""w2/bench2.py -- single-point cost benchmark for the extended N range (threads pinned)."""
import os
for v in ["OMP_NUM_THREADS","MKL_NUM_THREADS","OPENBLAS_NUM_THREADS","VECLIB_MAXIMUM_THREADS","NUMEXPR_NUM_THREADS"]:
    os.environ[v] = "1"
import sys, time, json, resource
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
for d in [ROOT, os.path.join(ROOT,"u1"), os.path.join(ROOT,"sprint","C")]:
    sys.path.insert(0,d)
import numpy as np
import genchar as GC

def peak_mb():
    v = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return v/1048576.0 if v > 1e8 else v/1024.0

for N in [40022, 53026, 60094, 69962]:
    t0 = time.time()
    r = GC.build_M(int(N), T=10.0, dt=0.1)
    el = time.time()-t0
    print("N=%d nch=%d c=%.5f secs=%.2f peakMB=%.0f herm=%.2e" % (
        N, r["nch"], r["norm"]/r["delta"], el, peak_mb(), r.get("herm", float("nan"))), flush=True)
